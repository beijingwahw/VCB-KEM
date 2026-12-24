import V5KeyMemory

/-! Python's little-endian accumulator for width 12. Two reads
suffice to fill an empty register. The next coefficient uses its four
remaining bits and one input byte. Prove the phase invariant over the
whole vector before the independent range check. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

structure Feed where
  acc : ℕ
  bits : ℕ
  rest : Bytes

def start12 (xs : Bytes) : Feed := ⟨0,0,xs⟩

def fillByte (s : Feed) : Option Feed :=
  match s.rest with
  | [] => none
  | b::xs => some ⟨s.acc ||| (b.toNat <<< s.bits),s.bits+8,xs⟩

def fill12 : ℕ → Feed → Option Feed
  | 0,s => if s.bits < 12 then none else some s
  | n+1,s => if s.bits < 12 then (fillByte s).bind (fill12 n) else some s

def pop12 (s : Feed) : Option (ℕ × Feed) := do
  let t ← fill12 2 s
  return (t.acc &&& 4095, ⟨t.acc >>> 12, t.bits-12, t.rest⟩)

theorem register12 (a b : ℕ) (ha : a < 256) :
    a ||| (b <<< 8) = a + 256*b := by
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (show a < 2^8 from ha),Nat.shiftLeft_eq]
  omega

theorem pop_first (a b : UInt8) (tail : Bytes) :
    pop12 (start12 (a::b::tail)) = some (low12 a b,⟨b.toNat/16,4,tail⟩) := by
  change some (((0 ||| (a.toNat <<< 0)) ||| (b.toNat <<< 8)) &&& 4095,
    (⟨((0 ||| (a.toNat <<< 0)) ||| (b.toNat <<< 8)) >>> 12,4,tail⟩ : Feed)) = _
  rw [Nat.shiftLeft_zero,Nat.zero_or,register12 _ _ a.toNat_lt,
    show ∀ x : ℕ, x &&& 4095 = x % 4096 from fun x => Nat.and_two_pow_sub_one_eq_mod x 12,
    Nat.shiftRight_eq_div_pow,(split12 a b 0).1]
  have := a.toNat_lt
  congr 2 <;> first | omega | (congr 1; omega)

theorem pop_second (b c : UInt8) (tail : Bytes) :
    pop12 ⟨b.toNat/16,4,c::tail⟩ = some (high12 b c,start12 tail) := by
  change some (((b.toNat/16) ||| (c.toNat <<< 4)) &&& 4095,
    (⟨((b.toNat/16) ||| (c.toNat <<< 4)) >>> 12,0,tail⟩ : Feed)) = _
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have small : b.toNat/16 < 2^4 := by omega
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt small,Nat.shiftLeft_eq,
    show ∀ x : ℕ, x &&& 4095 = x % 4096 from fun x => Nat.and_two_pow_sub_one_eq_mod x 12,
    Nat.shiftRight_eq_div_pow,(split12 0 b c).2,start12]
  congr 2 <;> first | omega | (congr 1; omega)

def walk : ℕ → Feed → Option (List ℕ × Feed)
  | 0,s => some ([],s)
  | n+1,s => do
    let (v,t) ← pop12 s
    let (vs,u) ← walk n t
    return (v::vs,u)

theorem walk_step (a b c : UInt8) (xs : Bytes) (n : ℕ) :
    walk (2*(n+1)) (start12 (a::b::c::xs)) =
      (walk (2*n) (start12 xs)).map (fun w => (low12 a b :: high12 b c :: w.1, w.2)) := by
  rw [Nat.mul_succ,walk,pop_first]
  simp only [Option.bind_eq_bind,Option.bind_some,walk,pop_second]
  cases e : walk (2*n) (start12 xs) with
  | none => rfl
  | some w => rfl

theorem walk_short (xs : Bytes) (n : ℕ) (h : xs.length < 3) :
    walk (2*(n+1)) (start12 xs) = none := by
  rw [Nat.mul_succ,walk]
  match xs with
  | [] | [_] => rfl
  | [a,b] =>
    rw [pop_first]
    simp only [Option.bind_eq_bind,Option.bind_some,walk]
    rfl
  | _::_::_::_ => simp at h; omega

theorem walk_state (n : ℕ) (xs : Bytes) (vs : List ℕ) (s : Feed)
    (h : walk (2*n) (start12 xs) = some (vs,s)) :
    vs.length = 2*n ∧ s = start12 (xs.drop (3*n)) := by
  induction n generalizing xs vs with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] => rw [walk_short _ _ (by simp)] at h; contradiction
    | a::b::c::ys =>
      rw [walk_step] at h
      obtain ⟨⟨ws,u⟩,e,t⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      obtain ⟨len,endState⟩ := ih _ _ e
      rw [show 3*(n+1) = 3+3*n by omega,← List.drop_drop]
      change u = _ at endState
      simp [len,endState,Nat.mul_succ]

def canonical (vs : List ℕ) := vs.all fun v => decide (v < 3329)

def pyAccept (n : ℕ) (xs : Bytes) :=
  match walk (2*n) (start12 xs) with
  | none => false
  | some (vs,_) => canonical vs

theorem py_valid (n : ℕ) (xs : Bytes) :
    pyAccept n xs = true ↔ validate (atBytes xs) 0 n 0 = some 0 := by
  induction n generalizing xs with
  | zero => simp [pyAccept,walk,canonical,validate]
  | succ n ih =>
    rw [show n+1 = 1+n by omega,valid_add,Nat.one_add,pair_shape.2,← ih]
    match xs with
    | [] | [_] | [_,_] => unfold pyAccept; rw [walk_short _ _ (by simp)]; simp [pair,getPair]
    | a::b::c::ys =>
      simp only [pyAccept,walk_step,pair,getPair,show 3*1 = 3 by rfl,List.drop_succ_cons,
        List.drop_zero]
      cases e : walk (2*n) (start12 ys) with
      | none => simp
      | some w =>
        rcases w with ⟨vs,s⟩
        by_cases hv : low12 a b < 3329 ∧ high12 b c < 3329
        · simp [hv,canonical]
        · simp [hv,canonical]; tauto

theorem walk_entry (n k : ℕ) (xs : Bytes) (vs : List ℕ) (s : Feed)
    (h : walk (2*n) (start12 xs) = some (vs,s)) (hk : k < n) :
    ∃ p, fetch12 (atBytes xs) (k*3) = some p ∧
      vs[2*k]? = some (p.1.setWidth 16).toNat ∧
      vs[2*k+1]? = some (p.2.setWidth 16).toNat := by
  induction n generalizing k xs vs with
  | zero => omega
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] => rw [walk_short _ _ (by simp)] at h; contradiction
    | a::b::c::ys =>
      rw [walk_step] at h
      obtain ⟨⟨ws,u⟩,e,t⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      cases k with
      | zero =>
        refine ⟨words12 a b c,by simp [fetch12,at_list],?_⟩
        have ht := both_fit a b c
        rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (show (words12 a b c).1.toNat < 2^16 by omega),
          Nat.mod_eq_of_lt (show (words12 a b c).2.toNat < 2^16 by omega),
          (words_exact ..).1,(words_exact ..).2]
        exact ⟨rfl,rfl⟩
      | succ k =>
        obtain ⟨p,hp,lo,hi⟩ := ih k _ _ e (by omega)
        refine ⟨p,?_,?_,?_⟩
        · rw [show (k+1)*3 = 3+k*3 by omega]
          refine (fetch_move _ _ _ _ ?_).trans hp
          intro j
          rw [at_list,at_list,show 3 + k*3 + j = k*3+j+3 by omega]
          rfl
        · rw [show 2*(k+1) = 2*k+2 by omega]
          exact lo
        · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega]
          exact hi

/-- The interpreter executes a tail call for each coefficient. No stack
space proportional to the size of the key is required. -/
def collect12 : ℕ → Feed → List ℕ → Option (List ℕ × Feed)
  | 0,s,acc => some (acc.reverse,s)
  | n+1,s,acc =>
    match pop12 s with
    | none => none
    | some (v,t) => collect12 n t (v::acc)

theorem collect_eq (n : ℕ) (s : Feed) (acc : List ℕ) :
    collect12 n s acc = (walk n s).map (fun w => (acc.reverse ++ w.1,w.2)) := by
  induction n generalizing s acc with
  | zero => simp [collect12,walk]
  | succ n ih =>
    rw [collect12,walk]
    cases e : pop12 s with
    | none => rfl
    | some p =>
      rcases p with ⟨v,t⟩
      simp only [Option.bind_eq_bind,Option.bind_some,ih]
      cases h : walk n t with
      | none => rfl
      | some w => simp [List.reverse_cons]

theorem collect_start (n : ℕ) (s : Feed) : collect12 n s [] = walk n s := by
  rw [collect_eq]
  cases h : walk n s <;> simp

def arrayTable (values : Array ℕ) : Columns :=
  fun l r i => ⟨(values[(l.val * 4 + r.val)*256 + i.val]?.getD 0)%3329,
    Nat.mod_lt _ (by decide)⟩

def pyTable (vs : List ℕ) : Columns := arrayTable vs.toArray

theorem table_indices (xs : Bytes) (vs : List ℕ) (s : Feed)
    (h : walk (2*43008) (start12 xs) = some (vs,s)) :
    pyTable vs = loadTable (atBytes xs) := by
  funext l r i
  let k := (l.val*4+r.val)*128+i.val/2
  have hk : k < 43008 := by unfold k; omega
  obtain ⟨p,hp,lo,hi⟩ := walk_entry _ k _ _ _ h hk
  have off : offset12 l r i = k*3 := by unfold offset12 k; omega
  apply Fin.ext
  simp only [pyTable,arrayTable,loadTable,unpackAt,off,hp,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,List.getElem?_toArray]
  by_cases e : i.val%2 = 0
  · rw [if_pos e,show (l.val*4+r.val)*256+i.val = 2*k by unfold k; omega,lo]
  · rw [if_neg e,show (l.val*4+r.val)*256+i.val = 2*k+1 by unfold k; omega,hi]

def pyRead (xs : Bytes) : Option (Columns × Bytes) := do
  let (vs,s) ← collect12 (2*43008) (start12 xs) []
  let values := vs.toArray
  if canonical vs then some (arrayTable values,s.rest) else none

theorem c_decision (xs : Bytes) : cRead xs =
    if validate (atBytes xs) 0 43008 0 = some 0 then
        some (loadTable (atBytes xs),xs.drop 129024) else none := by
  unfold cRead
  change (do
    let bad ← validate (atBytes xs) 0 43008 0
    if bad = 0 then some (loadTable (atBytes xs),xs.drop 129024) else none) = _
  cases e : validate (atBytes xs) 0 43008 0 <;> simp

theorem independent_reads (xs : Bytes) : pyRead xs = cRead xs := by
  simp only [c_decision,← py_valid]
  unfold pyRead pyAccept
  rw [collect_start]
  cases e : walk (2*43008) (start12 xs) with
  | none => simp
  | some w =>
    rcases w with ⟨vs,s⟩
    have t := (walk_state _ _ _ _ e).2
    have same : arrayTable vs.toArray = loadTable (atBytes xs) := table_indices _ _ _ e
    simp only [Option.bind_eq_bind,Option.bind_some,same,t]
    rfl

theorem python_read (xs : Bytes) : pyRead xs = columns.get xs :=
  (independent_reads xs).trans (native_read xs)

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.register12
#print axioms VCB.QGame.Joint.V5.Loop.Binary.pop_first
#print axioms VCB.QGame.Joint.V5.Loop.Binary.pop_second
#print axioms VCB.QGame.Joint.V5.Loop.Binary.walk_step
#print axioms VCB.QGame.Joint.V5.Loop.Binary.walk_short
#print axioms VCB.QGame.Joint.V5.Loop.Binary.walk_state
#print axioms VCB.QGame.Joint.V5.Loop.Binary.py_valid
#print axioms VCB.QGame.Joint.V5.Loop.Binary.walk_entry
#print axioms VCB.QGame.Joint.V5.Loop.Binary.collect_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.collect_start
#print axioms VCB.QGame.Joint.V5.Loop.Binary.table_indices
#print axioms VCB.QGame.Joint.V5.Loop.Binary.c_decision
#print axioms VCB.QGame.Joint.V5.Loop.Binary.independent_reads
#print axioms VCB.QGame.Joint.V5.Loop.Binary.python_read
