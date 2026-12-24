import V5ScanLoop

/-! Relate each Python offset and refill to the first C stopping time.
Refills consume one Python loop iteration but no bytes. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 16384
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

structure Py where
  round : ℕ
  data : Bytes
  offset : ℕ
  values : List ℕ

def pythonStep (m : Bytes) (p : Py) : Py :=
  if p.values.length < 256 then
    if p.offset + 3 > p.data.length then
      {p with round := p.round+1, data := shake m (2*p.data.length)}
    else
      let a := p.data[p.offset]?.getD 0
      let b := p.data[p.offset+1]?.getD 0
      let c := p.data[p.offset+2]?.getD 0
      {p with offset := p.offset + 3, values := extend p.values a b c}
  else p

def pyStart (m : Bytes) : Py := ⟨0,shake m 768,0,[]⟩

def pyAt (m : Bytes) (k r : ℕ) : Py :=
  ⟨r,shake m (blockSize r),3*k,expected m k⟩

theorem byte_get (m : Bytes) (n i : ℕ) (lt : i < n) :
    (shake m n)[i]?.getD 0 = emitted m i := by
  have e : shake m n = (List.range n).map (emitted m) := output_eq 31 m n
  rw [e,List.getElem?_map,List.getElem?_range lt]
  rfl

theorem python_read (m : Bytes) (k r : ℕ) (h : ¬enough m k) (le : 3*k+3 ≤ blockSize r) :
    pythonStep m (pyAt m k r) = pyAt m (k+1) r := by
  simp only [pythonStep,pyAt,if_pos ((before m k).mpr h),coherent_shake.size,
    if_neg (not_lt.mpr le)]
  rw [byte_get _ _ _ (by omega),byte_get _ _ _ (by omega),byte_get _ _ _ (by omega),
    next_values,show 3*(k+1)=3*k+3 by omega]

theorem double_size (r : ℕ) : blockSize (r+1) = 2 * blockSize r := by
  unfold blockSize
  rw [pow_succ]; omega

theorem python_refill (m : Bytes) (k r : ℕ) (h : ¬enough m k)
    (lo : 3*k ≤ blockSize r) (hi : 3*k+3 > blockSize r) :
    3*k = blockSize r ∧
    pythonStep m (pyAt m k r) = pyAt m k (r+1) ∧
    3*k+3 ≤ blockSize (r+1) := by
  have a := aligned r
  have pos : 0 < blockSize r := by unfold blockSize; positivity
  refine ⟨by omega,?_,by rw [double_size]; omega⟩
  simp only [pythonStep,pyAt,if_pos ((before m k).mpr h),coherent_shake.size,if_pos hi,
    double_size]

theorem python_prefix (m : Bytes) (n : ℕ) (h : ∀ k < n, ¬enough m k) :
    ∃ r, 3*n ≤ blockSize r ∧ (r = 0 ∨ blockSize (r-1) < 3*n) ∧
      (pythonStep m)^[n+r] (pyStart m) = pyAt m n r := by
  induction n with
  | zero =>
    refine ⟨0,by decide,Or.inl rfl,?_⟩
    have nil : expected m 0 = [] := by simp [expected,good,shake,output_eq,candidates]
    simp [pyStart,pyAt,blockSize,nil]
  | succ n ih =>
    obtain ⟨r,le,minimal,exec⟩ := ih (fun k hk => h k (by omega))
    have short := h n (by omega)
    by_cases room : 3*n+3 ≤ blockSize r
    · refine ⟨r,by omega,by omega,?_⟩
      rw [show n+1+r=n+r+1 by omega,Function.iterate_succ_apply',exec,python_read m n r short room]
    · obtain ⟨same,step,space⟩ := python_refill m n r short le (by omega)
      refine ⟨r+1,by omega,Or.inr (by rw [Nat.add_sub_cancel]; omega),?_⟩
      rw [show n+1+(r+1)=n+r+1+1 by omega,Function.iterate_succ_apply',
        Function.iterate_succ_apply',exec,step,python_read m n (r+1) short space]

def first (m : Bytes) (k : ℕ) := enough m k ∧ ∀ j < k, ¬enough m j

theorem first_exists (m : Bytes) (hm : m.length < 64) : ∃ k, first m k := by
  classical
  have ok : ∃ k, enough m k := unbounded_accepted m hm 128
  exact ⟨Nat.find ok,Nat.find_spec ok,fun _ => Nat.find_min ok⟩

theorem stopped {xs : List Bytes} {k : ℕ} (h : first xs.flatten k)
    (buf : Fin 256 → UInt16) :
    let c := cStep^[k] (beginC xs buf)
    c.2.used = 256 ∧ cStep c = c ∧ ready (origin xs.flatten) (3*k) c.1 ∧
    ∃ r, 3*k ≤ blockSize r ∧ (r = 0 ∨ blockSize (r-1) < 3*k) ∧
      let p := (pythonStep xs.flatten)^[k+r] (pyStart xs.flatten)
      p.offset = 3*k ∧ p.values = expected xs.flatten k ∧ p.values.length = 256 ∧
      pythonStep xs.flatten p = p ∧ matchesList c.2 p.values := by
  obtain ⟨cursor,matchOut⟩ := c_prefix xs buf k h.2
  have done := (complete _ _).mpr h.1
  have full := matchOut.1.trans done
  refine ⟨full,?_,cursor,?_⟩
  · simp only [cStep,full,lt_self_iff_false,if_false]
  obtain ⟨r,le,prev,exec⟩ := python_prefix xs.flatten k h.2
  refine ⟨r,le,prev,?_⟩
  rw [exec]
  refine ⟨rfl,rfl,done,?_,matchOut⟩
  simp only [pythonStep,pyAt,done,lt_self_iff_false,if_false]

theorem earlier {xs : List Bytes} {k : ℕ} (h : first xs.flatten k)
    (buf : Fin 256 → UInt16) (i : ℕ) (lt : i < k) :
    (cStep^[i] (beginC xs buf)).2.used < 256 := by
  rw [(c_prefix xs buf i (fun j hj => h.2 j (by omega))).2.1]
  exact (before _ _).mpr (h.2 i lt)

end VCB.QGame.Joint.V5.Loop

#print axioms VCB.QGame.Joint.V5.Loop.byte_get
#print axioms VCB.QGame.Joint.V5.Loop.python_read
#print axioms VCB.QGame.Joint.V5.Loop.double_size
#print axioms VCB.QGame.Joint.V5.Loop.python_refill
#print axioms VCB.QGame.Joint.V5.Loop.python_prefix
#print axioms VCB.QGame.Joint.V5.Loop.first_exists
#print axioms VCB.QGame.Joint.V5.Loop.stopped
#print axioms VCB.QGame.Joint.V5.Loop.earlier
