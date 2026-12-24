import V5Accumulator

/-! Live-register semantics for the GCC x86-64 ELF validator.  Only the
encodings below are supported. The data mapping is stable and read-only.
Addresses are natural numbers in a non-wrapping mapped region. An absent
byte gives none, without identifying a CPU exception. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384

namespace VCB.QGame.Joint.V5.Loop.Binary.AMD64
open VCB.Keccak VCB.V5Wire

inductive Op where
  | save | limit | clear | nop | middle | first | copy | shiftL | mask | joinL | third | cmpL | setL | shiftR | high | zx | joinR | cmpR | setR | advance | combine | stickyOr | compare | branch | invert | ret
  deriving DecidableEq, Repr

/-- The exact instruction stream in the recorded ELF symbol, in file order. -/
def image : List ℕ := [
  0x48, 0x89, 0xf9,
  0x4c, 0x8d, 0x87, 0x00, 0xf8, 0x01, 0x00,
  0x31, 0xc0,
  0x0f, 0x1f, 0x40, 0x00,
  0x0f, 0xb6, 0x51, 0x01,
  0x0f, 0xb6, 0x39,
  0x89, 0xd6,
  0xc1, 0xe6, 0x08,
  0x81, 0xe6, 0x00, 0x0f, 0x00, 0x00,
  0x09, 0xfe,
  0x0f, 0xb6, 0x79, 0x02,
  0x81, 0xfe, 0x00, 0x0d, 0x00, 0x00,
  0x40, 0x0f, 0x97, 0xc6,
  0xc0, 0xea, 0x04,
  0xc1, 0xe7, 0x04,
  0x0f, 0xb6, 0xd2,
  0x09, 0xfa,
  0x81, 0xfa, 0x00, 0x0d, 0x00, 0x00,
  0x0f, 0x97, 0xc2,
  0x48, 0x83, 0xc1, 0x03,
  0x09, 0xf2,
  0x0f, 0xb6, 0xd2,
  0x09, 0xd0,
  0x49, 0x39, 0xc8,
  0x75, 0xba,
  0x83, 0xf0, 0x01,
  0xc3]

/-- Match the actual prefixes, opcodes, ModR/M bytes and immediates.
Branch and return are interpreted only at basic block boundaries. -/
def decode : List ℕ → Option (Op × List ℕ)
  | 0x48 :: 0x89 :: 0xf9 :: t => some (.save,t)
  | 0x4c :: 0x8d :: 0x87 :: 0x00 :: 0xf8 :: 0x01 :: 0x00 :: t => some (.limit,t)
  | 0x31 :: 0xc0 :: t => some (.clear,t)
  | 0x0f :: 0x1f :: 0x40 :: 0x00 :: t => some (.nop,t)
  | 0x0f :: 0xb6 :: 0x51 :: 0x01 :: t => some (.middle,t)
  | 0x0f :: 0xb6 :: 0x39 :: t => some (.first,t)
  | 0x89 :: 0xd6 :: t => some (.copy,t)
  | 0xc1 :: 0xe6 :: 0x08 :: t => some (.shiftL,t)
  | 0x81 :: 0xe6 :: 0x00 :: 0x0f :: 0x00 :: 0x00 :: t => some (.mask,t)
  | 0x09 :: 0xfe :: t => some (.joinL,t)
  | 0x0f :: 0xb6 :: 0x79 :: 0x02 :: t => some (.third,t)
  | 0x81 :: 0xfe :: 0x00 :: 0x0d :: 0x00 :: 0x00 :: t => some (.cmpL,t)
  | 0x40 :: 0x0f :: 0x97 :: 0xc6 :: t => some (.setL,t)
  | 0xc0 :: 0xea :: 0x04 :: t => some (.shiftR,t)
  | 0xc1 :: 0xe7 :: 0x04 :: t => some (.high,t)
  | 0x0f :: 0xb6 :: 0xd2 :: t => some (.zx,t)
  | 0x09 :: 0xfa :: t => some (.joinR,t)
  | 0x81 :: 0xfa :: 0x00 :: 0x0d :: 0x00 :: 0x00 :: t => some (.cmpR,t)
  | 0x0f :: 0x97 :: 0xc2 :: t => some (.setR,t)
  | 0x48 :: 0x83 :: 0xc1 :: 0x03 :: t => some (.advance,t)
  | 0x09 :: 0xf2 :: t => some (.combine,t)
  | 0x09 :: 0xd0 :: t => some (.stickyOr,t)
  | 0x49 :: 0x39 :: 0xc8 :: t => some (.compare,t)
  | 0x75 :: 0xba :: t => some (.branch,t)
  | 0x83 :: 0xf0 :: 0x01 :: t => some (.invert,t)
  | 0xc3 :: t => some (.ret,t)
  | _ => none

def block : ℕ → List ℕ → Option (List Op × List ℕ)
  | 0,bs => some ([],bs)
  | n+1,bs => do
    let (i,tail) ← decode bs
    let (is,rest) ← block n tail
    return (i::is,rest)

structure Program where
  head : List Op
  body : List Op
  tail : List Op
  deriving DecidableEq

/-- JNE rel8 uses signed byte 0xba = -70, relative to the next instruction.
Check its destination and the fall-through, without trusting symbol labels. -/
def parse (bs : List ℕ) : Option Program := do
  let (h,s) ← block 4 bs
  let (b,t) ← block 20 s
  let (.branch,u) ← decode t | none
  guard (s.length = u.length + (256 - 0xba))
  let ([.invert],v) ← block 1 u | none
  let (.ret,[]) ← decode v | none
  return ⟨h,b,[.invert]⟩

def program : Program :=
  ⟨[.save, .limit, .clear, .nop],
   [.middle, .first, .copy, .shiftL, .mask, .joinL, .third, .cmpL, .setL, .shiftR,
    .high, .zx, .joinR, .cmpR, .setR, .advance, .combine, .zx, .stickyOr, .compare], [.invert]⟩

theorem decode_image : image.length = 90 ∧ parse image = some program := by decide

/-- Only the low dwords of scratch registers are live. Above and ne project
the two flag predicates consumed by SETA and JNE. No other flags are read. -/
structure Regs where
  ax : Flag
  dx : Flag
  si : Flag
  di : Flag
  cur : ℕ
  stop : ℕ
  above : Bool
  ne : Bool

def bit (b : Bool) : BitVec 8 := if b then 1 else 0
def writeLow (x : Flag) (v : BitVec 8) : Flag := (x &&& 0xffffff00#32) ||| v.setWidth 32
def zx8 (x : Flag) : Flag := (x.setWidth 8).setWidth 32

def exec (m : Load) (base : ℕ) (r : Regs) : Op → Option Regs
  | .save => some { r with cur := base }
  | .limit => some { r with stop := base + 0x1f800 }
  | .clear => some { r with ax := r.ax ^^^ r.ax }
  | .nop => some r
  | .middle => (m (r.cur + 1)).map fun x => { r with dx := widen x }
  | .first => (m (r.cur + 0)).map fun x => { r with di := widen x }
  | .copy => some { r with si := r.dx }
  | .shiftL => some { r with si := r.si <<< 8 }
  | .mask => some { r with si := r.si &&& 0xf00#32 }
  | .joinL => some { r with si := r.si ||| r.di }
  | .third => (m (r.cur + 2)).map fun x => { r with di := widen x }
  | .cmpL => some { r with above := decide (3328 < r.si.toNat) }
  | .setL => some { r with si := writeLow r.si (bit r.above) }
  | .shiftR => some { r with dx := writeLow r.dx (r.dx.setWidth 8 >>> 4) }
  | .high => some { r with di := r.di <<< 4 }
  | .zx => some { r with dx := zx8 r.dx }
  | .joinR => some { r with dx := r.dx ||| r.di }
  | .cmpR => some { r with above := decide (3328 < r.dx.toNat) }
  | .setR => some { r with dx := writeLow r.dx (bit r.above) }
  | .advance => some { r with cur := r.cur + 3 }
  | .combine => some { r with dx := r.dx ||| r.si }
  | .stickyOr => some { r with ax := r.ax ||| r.dx }
  | .compare => some { r with ne := decide (r.stop ≠ r.cur) }
  | .branch => none
  | .invert => some { r with ax := r.ax ^^^ 1#32 }
  | .ret => none

def straight (m : Load) (base : ℕ) : List Op → Regs → Option Regs
  | [],r => some r
  | o::tail,r => (exec m base r o).bind (straight m base tail)

theorem low_write (x : Flag) (v : BitVec 8) : zx8 (writeLow x v) = v.setWidth 32 := by
  have zero : (0xffffff00#32).setWidth 8 = 0 := by rfl
  simp [zx8,writeLow,zero]

theorem zx_or (x y : Flag) : zx8 (x ||| y) = zx8 x ||| zx8 y := by
  simp only [zx8,BitVec.setWidth_or]

theorem seta_eq (x : Flag) : (bit (decide (3328 < x.toNat))).setWidth 32 = flag12 x := by
  by_cases h : 3328 < x.toNat
  · have e : x.toNat ≥ 3329 := by omega
    simp [bit,flag12,h,e]
  · have e : ¬x.toNat ≥ 3329 := by omega
    simp [bit,flag12,h,e]

theorem shifted (b : UInt8) :
    zx8 (writeLow (widen b) ((widen b).setWidth 8 >>> 4)) = widen b >>> 4 := by
  rw [low_write,BitVec.setWidth_ushiftRight (by decide)]
  simp [widen]

theorem masked (a b : UInt8) :
    ((widen b <<< 8) &&& 0xf00#32) ||| widen a = (words12 a b 0).1 := by
  rw [BitVec.or_comm,show 0xf00#32 = (15#32 <<< 8) from rfl,
    ← BitVec.shiftLeft_and_distrib]
  rfl

def machineFlag (a b c : UInt8) : Flag :=
  let x := ((widen b <<< 8) &&& 0xf00#32) ||| widen a
  let y := zx8 (writeLow (widen b) ((widen b).setWidth 8 >>> 4)) ||| (widen c <<< 4)
  zx8 (writeLow y (bit (decide (3328 < y.toNat))) |||
       writeLow x (bit (decide (3328 < x.toNat))))

theorem flag_equiv (a b c : UInt8) :
    machineFlag a b c = flag12 (words12 a b c).1 ||| flag12 (words12 a b c).2 := by
  dsimp only [machineFlag]
  rw [shifted]
  simp only [zx_or,low_write,masked,seta_eq]
  rw [BitVec.or_comm]
  simp [words12,widen]

def observe (r : Regs) := (r.cur,r.stop,r.ax,r.ne)

/-- The three loads occur in the order 1, 0, 2. Their observable failure
and the bit carried around the back edge agree with the Lean validator. -/
theorem one_step (m : Load) (base : ℕ) (r : Regs) :
    (straight m base program.body r).map observe =
      (fetch12 m r.cur).map fun pair =>
        (r.cur+3,r.stop,mark12 r.ax pair,decide (r.stop ≠ r.cur+3)) := by
  cases ha : m r.cur <;> cases hb : m (r.cur+1) <;> cases hc : m (r.cur+2) <;>
    simp only [program,straight,exec,fetch12,Nat.add_zero,ha,hb,hc,Option.map_none,
      Option.map_some,Option.bind_none,Option.bind_some,Option.bind_eq_bind,Option.pure_def,
      observe]
  rename_i a b c
  exact congrArg (fun v => some (r.cur+3,r.stop,r.ax ||| v,decide (r.stop ≠ r.cur+3)))
    (flag_equiv a b c)

def runLoop (p : Program) (m : Load) (base : ℕ) : ℕ → Regs → Option Flag
  | 0,_ => none
  | fuel+1,r => do
    let t ← straight m base p.body r
    if t.ne then runLoop p m base fuel t
    else return (← straight m base p.tail t).ax

theorem finish (m : Load) (base : ℕ) (t : Regs) :
    (straight m base program.tail t).map Regs.ax = some (t.ax ^^^ 1#32) := rfl

theorem loop_all (m : Load) (base n : ℕ) (r : Regs)
    (pos : n ≠ 0) (endptr : r.stop = r.cur + 3*n) :
    runLoop program m base n r =
      (validate m r.cur n r.ax).map (fun b => b ^^^ 1#32) := by
  induction n generalizing r with
  | zero => contradiction
  | succ n ih =>
    have step := one_step m base r
    rw [runLoop,validate]
    cases h : straight m base program.body r <;> cases e : fetch12 m r.cur <;>
      simp only [h,e,Option.map_none,Option.map_some,Option.bind_eq_bind,Option.bind_none,
        Option.bind_some,Option.pure_def,reduceCtorEq,Option.some.injEq] at step ⊢
    rename_i t v
    simp only [observe,Prod.mk.injEq] at step
    obtain ⟨cur,stop,ax,ne⟩ := step
    by_cases z : n = 0
    · subst n
      have no : t.ne = false := by rw [ne,decide_eq_false_iff_not]; omega
      rw [if_neg (by simp [no]),validate,Option.map_some]
      change some (t.ax ^^^ 1#32) = _
      rw [ax]
    · have yes : t.ne = true := by rw [ne,decide_eq_true_eq]; omega
      rw [if_pos yes,ih t z (by omega),cur,ax]

/-- Read-only execution from the symbol entry through the final XOR.
The scratch input need not be zero, nor need any error have been seen. -/
def execute (bs : List ℕ) (m : Load) (base : ℕ) (r : Regs) : Option Flag := do
  let p ← parse bs
  let s ← straight m base p.head r
  runLoop p m base 43008 s

theorem full_scan (m : Load) (base : ℕ) (r : Regs) :
    execute image m base r =
      (validate m base 43008 0).map (fun b => b ^^^ 1#32) := by
  unfold execute
  rw [decode_image.2]
  have init : straight m base program.head r =
      some {r with cur := base, stop := base + 129024, ax := 0} := by
    simp only [program,straight,exec,Option.bind_some,BitVec.xor_self]
    rfl
  simp only [Option.bind_eq_bind,Option.bind_some,init]
  exact loop_all m base 43008 {r with cur := base, stop := base + 129024, ax := 0}
    (by decide) rfl

theorem access_exact (m : Load) (base : ℕ) (r : Regs) :
    (execute image m base r).isSome = true ↔
      ∀ j < 129024, (m (base+j)).isSome = true := by
  rw [full_scan,Option.isSome_map]
  exact loads_iff m base 43008 0

theorem addresses (base i : ℕ) (safe : base + 129024 < 2^64) (h : i < 43008) :
    let ptr := base + 3*i
    ptr + 2 < base + 129024 ∧ (BitVec.ofNat 64 (ptr+3)).toNat = ptr+3 ∧
    (base + 129024 ≠ ptr+3 ↔ i+1 < 43008) := by
  simp only [BitVec.toNat_ofNat]
  omega

/-- Only bytes in the precise footprint must agree. Stack and trailing data
need not be in the logical input. -/
theorem window (m t : Load) (a b n : ℕ) (bad : Flag)
    (same : ∀ i < 3*n, m (a+i) = t (b+i)) :
    validate m a n bad = validate t b n bad := by
  induction n generalizing a b bad with
  | zero => rfl
  | succ n ih =>
    have h := same 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero] at h
    have step : fetch12 m a = fetch12 t b := by
      rw [fetch12,fetch12,h,same 1 (by omega),same 2 (by omega)]
    rw [validate,validate,step]
    cases e : fetch12 t b with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      apply ih
      intro i hi
      rw [Nat.add_assoc,Nat.add_assoc]
      exact same (3+i) (by omega)

theorem region (m : Load) (base : ℕ) (r : Regs) (xs : Bytes)
    (same : ∀ i < 129024, m (base+i) = xs[i]?) :
    execute image m base r =
      (validate (atBytes xs) 0 43008 0).map (fun b => b ^^^ 1#32) := by
  rw [full_scan,window m (atBytes xs) base 0 43008 0 (by
    intro i hi
    rw [at_list,Nat.zero_add]
    exact same i hi)]

theorem binary_flag (m : Load) (a n : ℕ) (bad : Flag) (ok : bad = 0 ∨ bad = 1)
    (v : Flag) (h : validate m a n bad = some v) : v = 0 ∨ v = 1 := by
  induction n generalizing a bad with
  | zero => exact (Option.some.inj h) ▸ ok
  | succ n ih =>
    rw [validate] at h
    obtain ⟨pair,_,rest⟩ := Option.bind_eq_some_iff.mp h
    apply ih _ _ _ rest
    unfold mark12 flag12
    rcases ok with e | e <;> rw [e] <;> split <;> split <;> decide

/-- The normal near RET reads a little-endian return address from the
same immutable memory. No interrupt, protection fault or CET is modeled. -/
def little (m : Load) (p : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | n+1 => do
    let hi ← m (p+n)
    let lo ← little m p n
    return lo + hi.toNat * 256^n

structure Exit where
  eax : Flag
  rip : ℕ
  rsp : ℕ
  deriving DecidableEq

def call (bs : List ℕ) (m : Load) (base sp : ℕ) (r : Regs) : Option Exit := do
  guard (base + 129024 < 2^64 ∧ sp+8 < 2^64)
  let value ← execute bs m base r
  let pc ← little m sp 8
  return ⟨value,pc,sp+8⟩

theorem returned (m : Load) (base sp pc : ℕ) (r : Regs) (xs : Bytes)
    (bounds : base + 129024 < 2^64 ∧ sp+8 < 2^64)
    (stack : little m sp 8 = some pc)
    (same : ∀ i < 129024, m (base+i) = xs[i]?) :
    call image m base sp r =
      if 129024 ≤ xs.length then
        some ⟨if pyAccept 43008 xs then 1 else 0,pc,sp+8⟩ else none := by
  unfold call
  rw [region m base r xs same]
  simp only [bounds,guard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    stack,py_valid]
  have h := checked_extent xs
  cases v : validate (atBytes xs) 0 43008 0 with
  | none =>
    have short : ¬129024 ≤ xs.length := by rw [← h,v]; decide
    rw [if_neg short]
    rfl
  | some z =>
    have good : 129024 ≤ xs.length := by rw [← h,v]; rfl
    rw [if_pos good]
    rcases binary_flag _ _ _ _ (Or.inl rfl) _ v with e | e <;> subst z <;>
      simp only [Option.map_some,Option.bind_some,Option.some.injEq,if_true,
        show (1:Flag) ≠ 0 by decide,if_false] <;> rfl

/-- Replace the validator in the existing C reader with the function
entry's observable EAX. The actual table loads are still the C model. -/
def checkedRead (r : Regs) (xs : Bytes) : Option (Columns × Bytes) :=
  if execute image (atBytes xs) 0 r = some 1 then
    some (loadTable (atBytes xs),xs.drop 129024)
  else none

theorem reader_equivalence (r : Regs) (xs : Bytes) :
    checkedRead r xs = cRead xs ∧ checkedRead r xs = pyRead xs ∧
      checkedRead r xs = columns.get xs := by
  have same : checkedRead r xs = cRead xs := by
    rw [checkedRead,c_decision,full_scan]
    cases v : validate (atBytes xs) 0 43008 0 with
    | none => simp
    | some z =>
      rcases binary_flag _ _ _ _ (Or.inl rfl) _ v with e | e <;> subst z
      · rw [if_pos (by rfl),if_pos rfl]
      · rw [if_neg (by decide),if_neg (by decide)]
  exact ⟨same,same.trans (independent_reads xs).symm,same.trans (native_read xs)⟩

end VCB.QGame.Joint.V5.Loop.Binary.AMD64

#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.decode_image
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.low_write
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.zx_or
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.seta_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.shifted
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.masked
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.flag_equiv
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.one_step
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.finish
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.loop_all
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.full_scan
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.access_exact
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.addresses
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.window
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.region
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.binary_flag
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.returned
#print axioms VCB.QGame.Joint.V5.Loop.Binary.AMD64.reader_equivalence
