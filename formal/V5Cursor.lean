import V5Termination

/-! Incremental update/final/read semantics. Buffer contents are represented
by the live prefix only. The read cursor deliberately permits 136, since
the C code permutes just before the next byte, not after the previous one. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
namespace VCB.Keccak
abbrev Buffer := Grid × List UInt8

def full (s : Grid) (m : List UInt8) :=
  constants.foldl step (inject s fun i => (m.take 136).toArray[i]?.getD 0)

def drain (s : Grid) (m : List UInt8) : Buffer :=
  if m.length < 136 then (s,m)
  else drain (full s m) (m.drop 136)
termination_by m.length
decreasing_by simp; omega

theorem drain_short (s : Grid) (m : List UInt8) : (drain s m).2.length < 136 := by
  rw [drain]
  split
  · assumption
  · exact drain_short _ _
termination_by m.length
decreasing_by simp; omega

theorem drain_append (s : Grid) (m n : List UInt8) :
    drain (drain s m).1 ((drain s m).2 ++ n) = drain s (m ++ n) := by
  rw [drain.eq_def s m]
  split
  · rfl
  · rename_i h
    have le : 136 ≤ m.length := by omega
    have e : full s (m ++ n) = full s m := by
      unfold full
      rw [List.take_append_of_le_length le]
    rw [drain.eq_def s (m++n),if_neg (by rw [List.length_append]; omega),e,
      List.drop_append_of_le_length le]
    exact drain_append _ _ _
termination_by m.length
decreasing_by simp; omega

def update (b : Buffer) (m : List UInt8) := drain b.1 (b.2 ++ m)

theorem updates (s : Grid) (m : List UInt8) (xs : List (List UInt8)) :
    xs.foldl update (drain s m) = drain s (m ++ xs.flatten) := by
  induction xs generalizing m with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons,update,drain_append,ih,List.flatten_cons,List.append_assoc]

def finish (d : UInt8) (b : Buffer) := inject b.1 (pad b.2.toArray d)

theorem finalized (d : UInt8) (s : Grid) (m : List UInt8) :
    finish d (drain s m) = absorb s d m := by
  rw [drain,absorb]
  split
  · rfl
  · exact finalized d (full s m) (m.drop 136)
termination_by m.length
decreasing_by simp; omega

abbrev Cursor := State × ℕ
def nextByte (c : Cursor) : UInt8 × Cursor :=
  if c.2 = 136 then (readByte (permute c.1) 0,permute c.1,1)
  else (readByte c.1 c.2,c.1,c.2+1)

def ready (s : State) (n : ℕ) (c : Cursor) :=
  ∃ t, c.2 ≤ 136 ∧ n = 136*t + c.2 ∧ c.1 = permute^[t] s

theorem next_correct {s : State} {n : ℕ} {c : Cursor} (h : ready s n c) :
    (nextByte c).1 = byteAt s n ∧ ready s (n+1) (nextByte c).2 := by
  obtain ⟨t,le,eq,state⟩ := h
  rw [nextByte]
  split
  · rename_i he
    constructor
    · simp only [byteAt,show n/136 = t+1 by omega,show n%136 = 0 by omega,
        Function.iterate_succ_apply',state]
    · exact ⟨t+1,show 1 ≤ 136 by decide,show n+1=136*(t+1)+1 by omega,
        by simp only [Function.iterate_succ_apply',state]⟩
  · constructor
    · simp only [byteAt,show n/136 = t by omega,show n%136 = c.2 by omega,state]
    · exact ⟨t,show c.2+1 ≤ 136 by omega,show n+1 = 136*t+(c.2+1) by omega,state⟩

def readN (c : Cursor) : ℕ → List UInt8 × Cursor
  | 0 => ([],c)
  | k+1 =>
    let v := nextByte c
    let r := readN v.2 k
    (v.1 :: r.1,r.2)

theorem read_correct {s : State} {n : ℕ} {c : Cursor} (h : ready s n c) (k : ℕ) :
    (readN c k).1 = (List.range' n k).map (byteAt s) ∧ ready s (n+k) (readN c k).2 := by
  induction k generalizing n c with
  | zero => exact ⟨rfl,h⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := next_correct h
    obtain ⟨v,w⟩ := ih b
    simp only [readN,List.range'_succ,List.map_cons,a,v]
    rw [show n+(k+1) = n+1+k by omega]
    exact ⟨trivial,w⟩

def requests (c : Cursor) : List ℕ → List UInt8
  | [] => []
  | k::ks => let r := readN c k; r.1 ++ requests r.2 ks

theorem requests_eq {s : State} {n : ℕ} {c : Cursor} (h : ready s n c) (ks : List ℕ) :
    requests c ks = (List.range' n ks.sum).map (byteAt s) := by
  induction ks generalizing n c with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨a,b⟩ := read_correct h k
    rw [requests,a,ih b,List.sum_cons,← List.map_append]
    simp only [← List.range'_append,one_mul]

def incremental (d : UInt8) (xs : List (List UInt8)) (ks : List ℕ) :=
  let b := xs.foldl update (freeze initial,[])
  requests (permute (grid (finish d b)),0) ks

theorem incremental_eq (d : UInt8) (xs : List (List UInt8)) (ks : List ℕ) :
    incremental d xs ks = output d xs.flatten ks.sum := by
  have init : (freeze initial,([] : List UInt8)) = drain (freeze initial) [] := by rw [drain]; rfl
  have start (s : State) : ready s 0 (s,0) := ⟨0,show 0 ≤ 136 by decide,rfl,rfl⟩
  simp only [incremental]
  rw [init,updates,List.nil_append,finalized,requests_eq (start _),output_eq,List.range_eq_range']

end VCB.Keccak

#print axioms VCB.Keccak.drain_short
#print axioms VCB.Keccak.drain_append
#print axioms VCB.Keccak.updates
#print axioms VCB.Keccak.finalized
#print axioms VCB.Keccak.next_correct
#print axioms VCB.Keccak.read_correct
#print axioms VCB.Keccak.requests_eq
#print axioms VCB.Keccak.incremental_eq

namespace VCB.QGame.Joint.V5
open VCB.Keccak

theorem matrix_chunks (rho : Word) :
    ∃ r a, grow (sample shake) rho r = some a ∧
      ∀ (i j : Fin 4) (xs : List Bytes) (ks : List ℕ),
        xs.flatten = XOF.tag XOF.samplingDomain ++ matrixLabel rho i j →
        ks.sum = blockSize r →
        let out := scanC (incremental 31 xs ks) 256
        out.length = 256 ∧ takePoly out = a i j := by
  obtain ⟨r,a,h,ok⟩ := matrix_total rho
  refine ⟨r,a,h,?_⟩
  intro i j xs ks hi ho
  rw [incremental_eq,hi,ho]
  exact ok i j

end VCB.QGame.Joint.V5
#print axioms VCB.QGame.Joint.V5.matrix_chunks
