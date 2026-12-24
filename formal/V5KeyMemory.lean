import V5Validation

/-! Connect layer, row and pair offsets in the native decoder to
the nested codec. The input object may have an arbitrary suffix, e.g.
the public matrix seed. The suffix is returned without consuming it. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary


variable {A : Type}

theorem series_prefix (c : Codec A) (n : ℕ) (f : Fin n → A) (tail : Bytes) (i : Fin n) :
    ∃ rest, ((series c n).put f ++ tail).drop (i.val*c.width) = c.put (f i) ++ rest := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change ∃ rest, ((c.put (f 0) ++ (series c n).put (Fin.tail f)) ++ tail).drop _ = _
    rw [List.append_assoc]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm _ c.width,← List.drop_drop,
        ← c.size (f 0),List.drop_left,c.size]
      exact ih (Fin.tail f) i

theorem pair_position (t : Columns) (tail : Bytes) (l : Fin 84) (r : Fin 4) (i : Fin 128) :
    ∃ rest, (columns.put t ++ tail).drop (((l.val*4+r.val)*128+i.val)*3) =
      pair.put (joinPairs.symm (t l r) i) ++ rest := by
  have w : polynomial.width = 384 := by
    simp only [polynomial,via,buffered,series_width]
    rfl
  have v : (buffered polynomial 4).width = 1536 := by
    change (series polynomial 4).width = _
    rw [series_width,w]
  obtain ⟨a,ha⟩ := series_prefix (buffered polynomial 4) 84 t tail l
  obtain ⟨b,hb⟩ := series_prefix polynomial 4 (t l) a r
  obtain ⟨c,hc⟩ := series_prefix pair 128 (joinPairs.symm (t l r)) b i
  rw [v] at ha
  rw [w] at hb
  refine ⟨c,?_⟩
  rw [show ((l.val*4+r.val)*128+i.val)*3 = l.val*1536 + r.val*384 + i.val*3 by omega,
    ← List.drop_drop,← List.drop_drop]
  change (( (series (buffered polynomial 4) 84).put t ++ tail).drop _ |>.drop _ |>.drop _) = _
  rw [ha]
  change (((series polynomial 4).put (t l) ++ a).drop _).drop _ = _
  rw [hb]
  exact hc

theorem pair_values (v : R × R) (tail : Bytes) :
    ∃ p, fetch12 (atBytes (pair.put v ++ tail)) 0 = some p ∧
      (p.1.setWidth 16).toNat = v.1.val ∧ (p.2.setWidth 16).toNat = v.2.val := by
  let q := pkePack12 v.1 v.2
  let a := q.1.val.toUInt8
  let b := q.2.1.val.toUInt8
  let c := q.2.2.val.toUInt8
  have e : getPair (a::b::c::tail) = some (v,tail) := pair_consume v tail
  refine ⟨words12 a b c,?_,?_⟩
  · change fetch12 (atBytes (a::b::c::tail)) _ = _
    simp [fetch12,at_list]
  · rw [getPair] at e
    split at e
    · have f := (Prod.mk.inj (Option.some.inj e)).1
      have x : low12 a b = v.1.val := congrArg (fun u => u.1.val) f
      have y : high12 b c = v.2.val := congrArg (fun u => u.2.val) f
      rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,
        (words_exact ..).1,(words_exact ..).2,x,y]
      have := v.1.isLt
      have := v.2.isLt
      omega
    · contradiction

def offset12 (l : Fin 84) (r : Fin 4) (i : Fin 256) :=
  (l.val*4 + r.val)*384 + (i.val/2)*3

def unpackAt (m : Load) (l : Fin 84) (r : Fin 4) (i : Fin 256) : Option ℕ := do
  let v ← fetch12 m (offset12 l r i)
  return ((if i.val%2 = 0 then v.1 else v.2).setWidth 16).toNat

theorem unpack_value (t : Columns) (tail : Bytes) (l : Fin 84) (r : Fin 4) (i : Fin 256) :
    unpackAt (atBytes (columns.put t ++ tail)) l r i = some (t l r i).val := by
  let k : Fin 128 := ⟨i.val/2,by omega⟩
  let v := joinPairs.symm (t l r) k
  obtain ⟨rest,he⟩ := pair_position t tail l r k
  have off : offset12 l r i = ((l.val*4+r.val)*128+k.val)*3 := by
    unfold offset12 k
    simp only
    omega
  obtain ⟨p,ep,a,b⟩ := pair_values v rest
  rw [unpackAt,fetch_move _ _ _ _ (mem_drop _ _),off,he,ep]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq]
  have e : (if i.val%2 = 0 then v.1 else v.2) = t l r i :=
    congrFun (joinPairs.apply_symm_apply (t l r)) i
  split at e <;> rename_i h
  · rw [if_pos h,a,e]
  · rw [if_neg h,b,e]

/-- Total lookup for a validated table. The next theorem proves that neither
the fallback nor the modulus changes a coefficient after validation. -/
def loadTable (m : Load) : Columns := fun l r i =>
  ⟨((unpackAt m l r i).getD 0)%3329, Nat.mod_lt _ (by decide)⟩

theorem load_table (t : Columns) (tail : Bytes) :
    loadTable (atBytes (columns.put t ++ tail)) = t := by
  funext l r i
  apply Fin.ext
  simp only [loadTable,unpack_value,Option.getD_some,Nat.mod_eq_of_lt (t l r i).isLt]

def cRead (xs : Bytes) : Option (Columns × Bytes) := do
  let bytes := xs.toArray
  let mem : Load := fun i => bytes[i]?
  let bad ← validate mem 0 (336*128) 0
  if bad = 0 then some (loadTable mem,xs.drop 129024) else none

theorem native_read (xs : Bytes) : cRead xs = columns.get xs := by
  change (do
    let bad ← validate (atBytes xs) 0 43008 0
    if bad = 0 then some (loadTable (atBytes xs),xs.drop 129024) else none) = _
  have h := valid_columns xs
  cases e : columns.get xs with
  | none =>
    rw [e] at h
    have ne : validate (atBytes xs) 0 43008 0 ≠ some 0 := by
      intro eq
      exact Bool.false_ne_true (h.mp eq)
    cases v : validate (atBytes xs) 0 43008 0 with
    | none => rfl
    | some b =>
      rw [v] at ne
      simp only [Option.bind_eq_bind,Option.bind_some]
      exact if_neg (fun eq => ne (congrArg some eq))
  | some w =>
    obtain ⟨t,tail⟩ := w
    have good := h.mpr (by rw [e]; rfl)
    rw [good]
    have d := drop_read columns e
    rw [columns_width] at d
    have p := columns.exactBytes _ _ _ e
    simp only [Option.bind_eq_bind,Option.bind_some,ite_true,d]
    rw [p,load_table]

theorem validated_loads (xs : Bytes)
    (h : validate (atBytes xs) 0 43008 0 = some 0) :
    ∀ l r i, unpackAt (atBytes xs) l r i = some (loadTable (atBytes xs) l r i).val := by
  obtain ⟨⟨t,ys⟩,eq⟩ := Option.isSome_iff_exists.mp ((valid_columns xs).mp h)
  intro l r i
  rw [columns.exactBytes _ _ _ eq,load_table,unpack_value]

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.series_prefix
#print axioms VCB.QGame.Joint.V5.Loop.Binary.pair_position
#print axioms VCB.QGame.Joint.V5.Loop.Binary.pair_values
#print axioms VCB.QGame.Joint.V5.Loop.Binary.unpack_value
#print axioms VCB.QGame.Joint.V5.Loop.Binary.load_table
#print axioms VCB.QGame.Joint.V5.Loop.Binary.native_read
#print axioms VCB.QGame.Joint.V5.Loop.Binary.validated_loads
