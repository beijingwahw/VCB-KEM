import V5CBlock
import V5Fixed

/-! Sequential three-byte sampler in the two implementations. The C model
uses a bounded uint16_t array plus a count. The Python model keeps the
requested prefix size, offset, and growing list separately. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 16384
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

def push (xs : List ℕ) (v : ℕ) :=
  if v < 3329 ∧ xs.length < 256 then xs ++ [v] else xs

def extend (xs : List ℕ) (a b c : UInt8) := push (push xs (low12 a b)) (high12 b c)

theorem push_take (xs : List ℕ) (v : ℕ) :
    push (xs.take 256) v = (xs ++ [v].filter (· < 3329)).take 256 := by
  by_cases h : v < 3329
  · simp only [List.filter_cons,decide_eq_true h,if_true,List.filter_nil]
    by_cases h' : xs.length < 256
    · rw [List.take_of_length_le h'.le,push,if_pos ⟨h,h'⟩,
        List.take_of_length_le (by simp; omega)]
    · rw [List.take_append_of_le_length (not_lt.mp h'),push,if_neg (by rw [List.length_take]; omega)]
  · simp [push,h]

def expected (m : Bytes) (k : ℕ) := (good m k).take 256

theorem next_values (m : Bytes) (k : ℕ) :
    extend (expected m k) (emitted m (3*k)) (emitted m (3*k+1)) (emitted m (3*k+2)) =
      expected m (k+1) := by
  have bytestream (n : ℕ) : shake m n = (List.range n).map (emitted m) := output_eq 31 m n
  have e : shake m (3*(k+1)) = shake m (3*k) ++
      [emitted m (3*k),emitted m (3*k+1),emitted m (3*k+2)] := by
    rw [bytestream,bytestream,show 3*(k+1) = 3*k+3 by omega,
      List.range_succ,List.range_succ,List.range_succ]
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rfl
  have pair (a b c : UInt8) : candidates [a,b,c] = [low12 a b,high12 b c] := by
    rw [(split12 a b c).1,(split12 a b c).2]
    rfl
  unfold extend expected good
  rw [push_take,push_take,e,triples_append _ _ (by rw [coherent_shake.size]; omega),
    pair]
  simp only [List.filter_append,List.append_assoc]
  rw [show ∀ u v : ℕ, [u,v].filter (· < 3329) =
    [u].filter (· < 3329) ++ [v].filter (· < 3329) from fun u v => List.filter_append (l₁:=[u]) (l₂:=[v])]

def enough (m : Bytes) (k : ℕ) : Prop := 256 ≤ (good m k).length

theorem before (m : Bytes) (k : ℕ) : (expected m k).length < 256 ↔ ¬enough m k := by
  unfold expected enough
  rw [List.length_take]
  omega

theorem complete (m : Bytes) (k : ℕ) : (expected m k).length = 256 ↔ enough m k := by
  unfold expected enough
  rw [List.length_take]
  omega

structure Out where
  used : ℕ
  buf : Fin 256 → UInt16

def matchesList (o : Out) (xs : List ℕ) :=
  o.used = xs.length ∧ o.used ≤ 256 ∧
  ∀ i : Fin 256, ∀ v, xs[i.val]? = some v → (o.buf i).toNat = v

def store16 (o : Out) (v : ℕ) :=
  if h : v < 3329 ∧ o.used < 256 then
    ⟨o.used+1,Function.update o.buf ⟨o.used,h.2⟩ v.toUInt16⟩
  else o

theorem store16_eq {o : Out} {xs : List ℕ} (h : matchesList o xs) (v : ℕ) :
    matchesList (store16 o v) (push xs v) := by
  obtain ⟨sz,le,read⟩ := h
  unfold store16 push
  by_cases hv : v < 3329 ∧ o.used < 256
  · rw [dif_pos hv,if_pos (by rw [← sz]; exact hv)]
    refine ⟨by simp [sz],Nat.succ_le_of_lt hv.2,?_⟩
    intro i a ha
    by_cases lt : i.val < xs.length
    · rw [List.getElem?_append_left lt] at ha
      have ne : i ≠ (⟨o.used,hv.2⟩ : Fin 256) := by intro he; subst i; simp [sz] at lt
      simp only [Function.update_of_ne ne]
      exact read i a ha
    · rw [List.getElem?_append_right (not_lt.mp lt),List.getElem?_singleton] at ha
      split at ha
      · rename_i hk
        have eq : i = (⟨o.used,hv.2⟩ : Fin 256) := Fin.ext (by simp; omega)
        have va := Option.some.inj ha
        subst a
        change (Function.update o.buf ⟨o.used,hv.2⟩ v.toUInt16 i).toNat = v
        rw [eq,Function.update_self]
        change v % 65536 = v
        exact Nat.mod_eq_of_lt (by omega)
      · contradiction
  · rw [dif_neg hv,if_neg (by rw [← sz]; exact hv)]
    exact ⟨sz,le,read⟩

def origin (m : Bytes) :=
  Keccak.permute (grid (absorb (freeze Keccak.initial) 31 m))

def beginC (chunks : List Bytes) (buf : Fin 256 → UInt16) : Cursor × Out :=
  ((C.cFinal 31 (chunks.foldl C.cUpdate (freeze Keccak.initial,[])),0), ⟨0,buf⟩)

theorem begin_eq (xs : List Bytes) (b : Fin 256 → UInt16) :
    beginC xs b = ((origin xs.flatten,0),⟨0,b⟩) := by
  have upd : C.cUpdate = update := by funext q m; exact C.cDrain_eq _ _
  have init : (freeze Keccak.initial,([] : Bytes)) = drain (freeze Keccak.initial) [] := by rw [drain]; rfl
  unfold beginC origin
  rw [C.cFinal_eq,upd,init,updates,List.nil_append,finalized]

def cStep (s : Cursor × Out) : Cursor × Out :=
  if s.2.used < 256 then
    let r := C.cRead s.1 3
    match r.1 with
    | [a,b,c] => (r.2, store16 (store16 s.2 (low12 a b)) (high12 b c))
    | _ => s
  else s

def connected (m : Bytes) (k : ℕ) (s : Cursor × Out) :=
  ready (origin m) (3*k) s.1 ∧ matchesList s.2 (expected m k)

theorem c_step {m : Bytes} {k : ℕ} {s : Cursor × Out} (h : connected m k s) (lt : ¬enough m k) :
    connected m (k+1) (cStep s) := by
  have small : s.2.used < 256 := by rw [h.2.1]; exact (before m k).2 lt
  obtain ⟨a,b⟩ := read_correct h.1 3
  have triple : (readN s.1 3).1 = [emitted m (3*k),emitted m (3*k+1),emitted m (3*k+2)] := a
  simp only [cStep,if_pos small,C.cRead_eq,triple,connected]
  rw [show 3*(k+1) = 3*k+3 by omega,← next_values]
  exact ⟨b,store16_eq (store16_eq h.2 _) _⟩

theorem c_prefix (xs : List Bytes) (buf : Fin 256 → UInt16) (n : ℕ)
    (h : ∀ k < n, ¬enough xs.flatten k) :
    connected xs.flatten n (cStep^[n] (beginC xs buf)) := by
  induction n with
  | zero =>
    rw [begin_eq]
    refine ⟨⟨0,show 0 ≤ 136 by decide,rfl,rfl⟩,?_⟩
    have nil : expected xs.flatten 0 = [] := by
      simp [expected,good,shake,output_eq,candidates]
    rw [nil]
    exact ⟨rfl,by change 0 ≤ 256; decide,by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact c_step (ih (fun k hk => h k (by omega))) (h n (by omega))

end VCB.QGame.Joint.V5.Loop

#print axioms VCB.QGame.Joint.V5.Loop.push_take
#print axioms VCB.QGame.Joint.V5.Loop.next_values
#print axioms VCB.QGame.Joint.V5.Loop.before
#print axioms VCB.QGame.Joint.V5.Loop.complete
#print axioms VCB.QGame.Joint.V5.Loop.store16_eq
#print axioms VCB.QGame.Joint.V5.Loop.begin_eq
#print axioms VCB.QGame.Joint.V5.Loop.c_step
#print axioms VCB.QGame.Joint.V5.Loop.c_prefix
