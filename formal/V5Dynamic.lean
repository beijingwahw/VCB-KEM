import V5Concrete

/-! Matrix generation on a coherent byte stream. A finite prefix is a
certificate of success. Incomplete triples never create candidates. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

def low12 (a b : UInt8) := a.toNat ||| ((b.toNat &&& 15) <<< 8)
def high12 (b c : UInt8) := (b.toNat >>> 4) ||| (c.toNat <<< 4)

theorem split12 (a b c : UInt8) :
    low12 a b = a.toNat + 256*(b.toNat%16) ∧
    high12 b c = b.toNat/16 + 16*c.toNat := by
  have ha : a.toNat < 2^8 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have ht : b.toNat / 2^4 < 2^4 := by norm_num; omega
  unfold low12 high12
  rw [show b.toNat &&& 15 = b.toNat%16 from Nat.and_two_pow_sub_one_eq_mod _ 4,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ht]
  simp [Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm]

def offer (x : ℕ) (next : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if x < 3329 then x :: next k else next (k+1)

def scanC : Bytes → ℕ → List ℕ
  | a::b::c::rest => offer (low12 a b) (offer (high12 b c) (scanC rest))
  | _ => fun _ => []

theorem offer_take (x : ℕ) (next : ℕ → List ℕ) (xs : List ℕ)
    (h : ∀ k, next k = (xs.filter (· < 3329)).take k) (n : ℕ) :
    offer x next n = ((x::xs).filter (· < 3329)).take n := by
  cases n <;> by_cases hx : x < 3329 <;> simp [offer,h,hx]

theorem scan_eq (bs : Bytes) (n : ℕ) :
    scanC bs n = ((candidates bs).filter (· < 3329)).take n := by
  induction bs using candidates.induct generalizing n with
  | case1 a b c rest ih =>
    rw [scanC, candidates, (split12 a b c).1, (split12 a b c).2]
    exact offer_take _ _ _ (offer_take _ _ _ ih) _
  | case2 xs h => rw [scanC, candidates] <;> first | exact h | simp

theorem scan_cap (bs : Bytes) (n : ℕ) : (scanC bs n).length ≤ n := by
  rw [scan_eq, List.length_take]
  exact min_le_left _ _

theorem triples_append (xs ys : Bytes) (h : xs.length % 3 = 0) :
    candidates (xs ++ ys) = candidates xs ++ candidates ys := by
  induction xs using candidates.induct with
  | case1 a b c rest ih =>
    simp only [List.length_cons] at h
    simp only [List.cons_append,candidates,ih (by omega)]
  | case2 xs h' =>
    rcases xs with _|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩
    · rfl
    · simp at h
    · simp at h
    · exact False.elim (h' _ _ _ _ rfl)

structure Coherent (x : Stream) : Prop where
  size : ∀ label n, (x label n).length = n
  extend : ∀ label n m, n ≤ m → (x label m).take n = x label n

def matrixLabel (rho : Word) (i j : Fin 4) : Bytes :=
  [1,65] ++ bytes 32 rho.toNat ++ [i.val.toUInt8,j.val.toUInt8]

theorem accepted_extends {x : Stream} (hx : Coherent x) (rho : Word)
    (i j : Fin 4) {n m : ℕ} (hn : n % 3 = 0) (le : n ≤ m) :
    ∃ tail, accepted x rho m i j = accepted x rho n i j ++ tail := by
  let label := matrixLabel rho i j
  have hb : x label m = x label n ++ (x label m).drop n := by
    rw [← hx.extend label n m le, List.take_append_drop]
  change ∃ tail, (candidates (x label m)).filter _ = (candidates (x label n)).filter _ ++ tail
  rw [hb,triples_append _ _ (by rw [hx.size,hn]),List.filter_append]
  exact ⟨_,rfl⟩

theorem enough_iff (x : Stream) (rho : Word) (n : ℕ) :
    sufficient x rho n = true ↔ ∀ i j, 256 ≤ (accepted x rho n i j).length := by
  simp [sufficient,List.all_eq_true]

theorem matrix_at (n : ℕ) (x : Stream) (rho : Word) (i j : Fin 4) :
    fromPrefix n x rho i j = takePoly (accepted x rho n i j) := by
  unfold fromPrefix readTable matrixData
  simp only [readArray]

theorem stable_matrix {x : Stream} (hx : Coherent x) (rho : Word) {n m : ℕ}
    (hn : n%3 = 0) (le : n ≤ m) (ok : sufficient x rho n = true) :
    sufficient x rho m = true ∧ fromPrefix m x rho = fromPrefix n x rho := by
  have good := (enough_iff _ _ _).mp ok
  constructor
  · apply (enough_iff _ _ _).mpr
    intro i j
    obtain ⟨ys,h⟩ := accepted_extends hx rho i j hn le
    rw [h,List.length_append]
    exact (good i j).trans (Nat.le_add_right _ _)
  · funext i j
    obtain ⟨ys,h⟩ := accepted_extends hx rho i j hn le
    rw [matrix_at,matrix_at,h,stable_prefix _ _ (good i j)]

def blockSize (r : ℕ) := 768 * 2^r
theorem aligned (r : ℕ) : blockSize r % 3 = 0 := by
  unfold blockSize
  omega

def checkedMatrix (x : Stream) (rho : Word) (r : ℕ) : Option Mat :=
  if sufficient x rho (blockSize r) then some (fromPrefix (blockSize r) x rho) else none

def grow (x : Stream) (rho : Word) : ℕ → Option Mat
  | 0 => checkedMatrix x rho 0
  | r+1 => (grow x rho r).or (checkedMatrix x rho (r+1))

theorem grow_eq {x : Stream} (hx : Coherent x) (rho : Word) (r : ℕ) :
    grow x rho r = checkedMatrix x rho r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [grow, ih]
    by_cases h : sufficient x rho (blockSize r) = true
    · have le : blockSize r ≤ blockSize (r+1) := by unfold blockSize; rw [pow_succ]; omega
      obtain ⟨g,e⟩ := stable_matrix hx _ (aligned _) le h
      simp [checkedMatrix,h,g,e]
    · simp [checkedMatrix,h]

def Productive (x : Stream) (rho : Word) :=
  ∀ i j, ∃ k : ℕ, 256 ≤ (accepted x rho (3*k) i j).length

theorem grow_terminates {x : Stream} (hx : Coherent x) (rho : Word) :
    (∃ r a, grow x rho r = some a) ↔ Productive x rho := by
  constructor
  · rintro ⟨r,a,ha⟩ i j
    rw [grow_eq hx, checkedMatrix] at ha
    split at ha
    · rename_i good
      refine ⟨blockSize r / 3, ?_⟩
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (aligned _))]
      exact (enough_iff _ _ _).mp good i j
    · contradiction
  · intro hp
    choose k hk using hp
    let top := univ.sup fun i => univ.sup (k i)
    refine ⟨top,fromPrefix (blockSize top) x rho,?_⟩
    rw [grow_eq hx,checkedMatrix,if_pos]
    apply (enough_iff _ _ _).mpr
    intro i j
    have h : k i j ≤ top :=
      (le_sup (f:=k i) (mem_univ j)).trans (le_sup (f:=fun i => univ.sup (k i)) (mem_univ i))
    have le : 3*k i j ≤ blockSize top := by
      have ht : top < 2^top := Nat.lt_two_pow_self
      unfold blockSize
      omega
    obtain ⟨ys,e⟩ := accepted_extends hx rho i j (by omega) le
    rw [e,List.length_append]
    exact (hk i j).trans (Nat.le_add_right _ _)

theorem grow_c_output {x : Stream} (hx : Coherent x) (rho : Word) {r : ℕ} {a : Mat}
    (h : grow x rho r = some a) (i j : Fin 4) :
    let out := scanC (x (matrixLabel rho i j) (blockSize r)) 256
    out.length = 256 ∧ takePoly out = a i j := by
  rw [grow_eq hx,checkedMatrix] at h
  split at h
  · rename_i ok
    have hu := (enough_iff _ _ _).mp ok i j
    cases h
    simp only [scan_eq,matrix_at]
    change ((accepted x rho (blockSize r) i j).take 256).length = 256 ∧
      takePoly ((accepted x rho (blockSize r) i j).take 256) = _
    refine ⟨by rw [List.length_take,min_eq_left hu],?_⟩
    funext k
    simp [takePoly, k.isLt]
  · contradiction

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.split12
#print axioms VCB.QGame.Joint.V5.offer_take
#print axioms VCB.QGame.Joint.V5.scan_eq
#print axioms VCB.QGame.Joint.V5.scan_cap
#print axioms VCB.QGame.Joint.V5.triples_append
#print axioms VCB.QGame.Joint.V5.accepted_extends
#print axioms VCB.QGame.Joint.V5.enough_iff
#print axioms VCB.QGame.Joint.V5.matrix_at
#print axioms VCB.QGame.Joint.V5.stable_matrix
#print axioms VCB.QGame.Joint.V5.aligned
#print axioms VCB.QGame.Joint.V5.grow_eq
#print axioms VCB.QGame.Joint.V5.grow_terminates
#print axioms VCB.QGame.Joint.V5.grow_c_output
