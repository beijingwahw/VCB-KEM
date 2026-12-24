import V5CLanes
import V5Cursor

/-! The C absorption loop loads 136 bytes at offsets 0..135 and XORs
them into the first 17 lanes. All eight updates to a lane are ordered.
The other eight lanes remain unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace VCB.Keccak.C

theorem octet_sum (v : UInt8) (k : ℕ) :
    v.toNat + 256*k = v.toNat ^^^ (k <<< 8) := by
  have small : v.toNat < 2^8 := v.toBitVec.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm,show 256=2^8 by decide,Nat.testBit_two_pow_mul_add k small,
    Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases h : i < 8
  · simp [h,Nat.not_le_of_lt h]
  · have z := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))
    simp [h,z,not_lt.mp h]

theorem shifted (n k : ℕ) :
    BitVec.ofNat 64 (n <<< k) = (BitVec.ofNat 64 n) <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq,Nat.mod_mul_mod]

def mixByte (b : ℕ → UInt8) (base : ℕ) (w : Lane) (i : ℕ) :=
  w ^^^ (BitVec.ofNat 64 (b (base+i)).toNat <<< (8*i))

def little (b : ℕ → UInt8) (base : ℕ) (is : List ℕ) : Lane :=
  BitVec.ofNat 64 (is.foldr (fun i n => (b (base+i)).toNat + 256*n) 0)

theorem little_cons (b : ℕ → UInt8) (base i : ℕ) (is : List ℕ) :
    little b base (i::is) =
      BitVec.ofNat 64 (b (base+i)).toNat ^^^ (little b base is <<< 8) := by
  unfold little
  rw [List.foldr_cons,octet_sum,BitVec.ofNat_xor,shifted]

theorem mix_run (b : ℕ → UInt8) (base : ℕ) (n start : ℕ) (w : Lane) :
    (List.range' start n).foldl (mixByte b base) w =
    w ^^^ (little b base (List.range' start n) <<< (8*start)) := by
  induction n generalizing w start with
  | zero =>
    change w = w ^^^ (0#64 <<< (8*start))
    rw [BitVec.zero_shiftLeft,BitVec.xor_zero]
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons,ih,mixByte,little_cons,BitVec.shiftLeft_xor_distrib,
      BitVec.xor_assoc,show 8*(start+1)=8+8*start by omega,BitVec.shiftLeft_add]

theorem mix_lane (b : ℕ → UInt8) (base : ℕ) (w : Lane) :
    (List.range 8).foldl (mixByte b base) w = w ^^^ load b base := by
  rw [List.range_eq_range',mix_run,show 8*0=0 by decide,BitVec.shiftLeft_zero]
  simp only [little,load,List.range_eq_range']

def updateLane (b : ℕ → UInt8) (a : Addr → Lane) (j : ℕ) :=
  let i := Fin.ofNat 25 j
  put a i ((List.range 8).foldl (mixByte b (8*j)) (a i))

theorem addresses (j k : ℕ) (hj : j < 17) (hk : k < 8) :
    8*j+k < 136 ∧ (8*j+k)/8 = j ∧ (8*j+k)%8 = k ∧ 8*k < 64 ∧
    (Fin.ofNat 25 j).val = j := by
  simp only [Fin.ofNat]
  omega

theorem lane_prefix (b : ℕ → UInt8) (a : Addr → Lane) (n : ℕ) (hn : n ≤ 17) (i : Addr) :
    (List.range n).foldl (updateLane b) a i =
      if i.val < n then a i ^^^ load b (8*i.val) else a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,updateLane,mix_lane,put_eq]
    have v := (addresses n 0 hn (by decide)).2.2.2.2
    by_cases eq : Fin.ofNat 25 n = i
    · subst i
      rw [if_pos rfl,ih (by omega),v,if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _)]
    · have ne : i.val ≠ n := fun e => eq (Fin.ext (v.trans e.symm))
      rw [if_neg eq,ih (by omega)]
      simp only [show (i.val < n+1) ↔ (i.val < n) by omega]

def cInject (s : Grid) (b : ℕ → UInt8) : Grid :=
  let a := (List.range 17).foldl (updateLane b) (atLane (grid s))
  freeze (fun y x => a (slot y x))

theorem zero_load {b : ℕ → UInt8} (tail : ∀ i, 136 ≤ i → b i = 0)
    (offset : ℕ) (h : 136 ≤ offset) : load b offset = 0 := by
  have e (is : List ℕ) : is.foldr (fun i n => (b (offset+i)).toNat + 256*n) 0 = 0 := by
    induction is with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons,tail _ (by omega),ih]; rfl
  unfold load
  rw [e]
  rfl

theorem cInject_eq (s : Grid) (b : ℕ → UInt8) (tail : ∀ i, 136 ≤ i → b i = 0) :
    cInject s b = inject s b := by
  unfold cInject inject
  apply congrArg freeze
  funext y x
  rw [lane_prefix _ _ _ (by decide)]
  have read : atLane (grid s) (slot y x) = grid s y x := congrFun (congrFun (start_view (grid s)) y) x
  rw [read,show 8*(slot y x).val = 40*y.val+8*x.val by simp only [slot]; omega]
  split
  · rfl
  · rename_i h
    simp only [slot] at h
    rw [zero_load tail _ (by omega)]
    exact BitVec.xor_zero.symm

theorem freeze_grid (s : Grid) : freeze (grid s) = s := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [freeze,grid,Vector.getElem_ofFn]
  rfl

def permGrid (s : Grid) := freeze (machine (grid s))

theorem permGrid_eq (s : Grid) : permGrid s = constants.foldl step s := by
  rw [permGrid,machine_eq,permute,freeze_grid,freeze_grid]

def cFull (s : Grid) (m : List UInt8) :=
  permGrid (cInject s fun i => (m.take 136).toArray[i]?.getD 0)

theorem cFull_eq (s : Grid) (m : List UInt8) : cFull s m = full s m := by
  rw [cFull,permGrid_eq,cInject_eq,full]
  intro i hi
  rw [Array.getElem?_eq_none (by simp; omega)]
  rfl

def cDrain (s : Grid) (m : List UInt8) : Buffer :=
  if m.length < 136 then (s,m)
  else cDrain (cFull s m) (m.drop 136)
termination_by m.length
decreasing_by simp; omega

theorem cDrain_eq (s : Grid) (m : List UInt8) : cDrain s m = drain s m := by
  rw [cDrain,drain,cFull_eq]
  split
  · rfl
  · exact cDrain_eq _ _
termination_by m.length
decreasing_by simp; omega

def cUpdate (b : Buffer) (m : List UInt8) := cDrain b.1 (b.2 ++ m)
def cFinal (d : UInt8) (b : Buffer) :=
  machine (grid (cInject b.1 (pad b.2.toArray d)))

theorem cFinal_eq (d : UInt8) (b : Buffer) :
    cFinal d b = permute (grid (finish d b)) := by
  rw [cFinal,machine_eq,cInject_eq,finish]
  intro i hi
  simp [pad,hi]

def cByte (s : State) (i : ℕ) :=
  ((s (Fin.ofNat 5 (i/40)) (Fin.ofNat 5 (i/8)) >>> (8*(i%8))).toNat).toUInt8

theorem cByte_eq (s : State) (i : ℕ) : cByte s i = readByte s i := by
  simp only [cByte,BitVec.toNat_ushiftRight,readByte]

theorem read_bounds (i : ℕ) (hi : i < 136) :
    i/8 < 17 ∧ 8*(i%8) < 64 ∧ 5*(i/40) + (i/8)%5 = i/8 := by omega

def cNext (c : Cursor) : UInt8 × Cursor :=
  if c.2 = 136 then (cByte (machine c.1) 0,machine c.1,1)
  else (cByte c.1 c.2,c.1,c.2+1)

theorem cNext_eq (c : Cursor) : cNext c = nextByte c := by
  simp only [cNext,machine_eq,cByte_eq,nextByte]

def cRead (c : Cursor) : ℕ → List UInt8 × Cursor
  | 0 => ([],c)
  | k+1 =>
    let v := cNext c
    let r := cRead v.2 k
    (v.1 :: r.1,r.2)

theorem cRead_eq (c : Cursor) (n : ℕ) : cRead c n = readN c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [cRead,readN,cNext_eq,ih]

def cRequests (c : Cursor) : List ℕ → List UInt8
  | [] => []
  | k::ks => let r := cRead c k; r.1 ++ cRequests r.2 ks

theorem cRequests_eq (c : Cursor) (ks : List ℕ) : cRequests c ks = requests c ks := by
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih => simp only [cRequests,requests,cRead_eq,ih]

def cIncremental (d : UInt8) (xs : List (List UInt8)) (ks : List ℕ) :=
  let b := xs.foldl cUpdate (freeze initial,[])
  cRequests (cFinal d b,0) ks

theorem cIncremental_eq (d : UInt8) (xs : List (List UInt8)) (ks : List ℕ) :
    cIncremental d xs ks = output d xs.flatten ks.sum := by
  have upd : cUpdate = update := by funext b m; exact cDrain_eq _ _
  rw [← incremental_eq]
  simp only [cIncremental,incremental,upd,cRequests_eq,cFinal_eq]

def stream (d : UInt8) (m : List UInt8) (n : ℕ) := cIncremental d [m] [n]

theorem stream_eq (d : UInt8) : stream d = output d := by
  funext m n
  simp [stream,cIncremental_eq]

end VCB.Keccak.C

#print axioms VCB.Keccak.C.octet_sum
#print axioms VCB.Keccak.C.shifted
#print axioms VCB.Keccak.C.little_cons
#print axioms VCB.Keccak.C.mix_run
#print axioms VCB.Keccak.C.mix_lane
#print axioms VCB.Keccak.C.addresses
#print axioms VCB.Keccak.C.lane_prefix
#print axioms VCB.Keccak.C.zero_load
#print axioms VCB.Keccak.C.cInject_eq
#print axioms VCB.Keccak.C.freeze_grid
#print axioms VCB.Keccak.C.permGrid_eq
#print axioms VCB.Keccak.C.cFull_eq
#print axioms VCB.Keccak.C.cDrain_eq
#print axioms VCB.Keccak.C.cFinal_eq
#print axioms VCB.Keccak.C.cByte_eq
#print axioms VCB.Keccak.C.read_bounds
#print axioms VCB.Keccak.C.cNext_eq
#print axioms VCB.Keccak.C.cRead_eq
#print axioms VCB.Keccak.C.cRequests_eq
#print axioms VCB.Keccak.C.cIncremental_eq
#print axioms VCB.Keccak.C.stream_eq
