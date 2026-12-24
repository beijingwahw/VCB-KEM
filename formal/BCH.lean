import Std

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
namespace VCB.BCH
abbrev B := BitVec 8
abbrev W := BitVec 32

def mask (b : Bool) : W := 0#32 - (if b then 1#32 else 0#32)
def select (b : Bool) (x y : W) : W :=
  (x &&& mask b) ||| (y &&& ~~~mask b)

theorem select_eq (b : Bool) (x y : W) : select b x y = if b then x else y := by
  cases b <;> simp [select, mask]
  all_goals exact BitVec.and_allOnes

def xt (x : B) : B := (x <<< 1) ^^^ (if x.getLsbD 7 then 0x1d#8 else 0#8)

theorem xcomm (x y z : B) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]

theorem xt_xor (x y : B) : xt (x ^^^ y) = xt x ^^^ xt y := by
  unfold xt
  rw [BitVec.shiftLeft_xor_distrib, BitVec.getLsbD_xor]
  cases hx : x.getLsbD 7 <;> cases hy : y.getLsbD 7 <;> simp [BitVec.xor_assoc, xcomm]
  exact BitVec.xor_comm _ _

def gf (a b : B) : Nat → B
  | 0 => 0
  | n+1 => (if b.getLsbD 0 then a else 0) ^^^ gf (xt a) (b >>> 1) n

def mul (x y : B) := gf x y 8

theorem gf_xor (x y b : B) (n : Nat) :
    gf (x ^^^ y) b n = gf x b n ^^^ gf y b n := by
  induction n generalizing x y b with
  | zero => simp [gf]
  | succ n ih =>
    simp only [gf, xt_xor, ih]
    split <;> simp [BitVec.xor_assoc, xcomm]

theorem gf_xt (x b : B) (n : Nat) : gf (xt x) b n = xt (gf x b n) := by
  induction n generalizing x b with
  | zero => simp [gf,xt]
  | succ n ih =>
    rw [gf,gf,xt_xor,ih]
    split <;> rfl

def alpha : Nat → B
  | 0 => 1
  | n+1 => xt (alpha n)

theorem cycle : alpha 255 = 1 := by decide +kernel
theorem mul_one : ∀ b : B, mul 1 b = b := by decide +kernel

theorem alpha_mul (a b : Nat) : mul (alpha a) (alpha b) = alpha (a+b) := by
  induction a with
  | zero => rw [alpha, mul_one, Nat.zero_add]
  | succ n ih =>
    unfold mul at *
    rw [alpha, gf_xt, ih, Nat.succ_add, alpha]

theorem period (a : Nat) : alpha (a+255) = alpha a := by
  induction a with
  | zero => exact cycle
  | succ a ih => rw [Nat.succ_add, alpha, ih, alpha]

theorem lookup (a : Nat) : alpha (a%255) = alpha a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
  by_cases h : a < 255
  · rw [Nat.mod_eq_of_lt h]
  have ha : 255 ≤ a := by omega
  rw [Nat.mod_eq_sub_mod ha, ih (a-255) (by omega)]
  exact (period (a-255)).symm.trans (by rw [Nat.sub_add_cancel ha])



theorem zero_mul (x : B) : mul 0 x = 0 := by
  have h := gf_xor 0 0 x 8
  simpa [mul] using h

def bit (x : Bool) : B := if x then 1 else 0
def horner (k : Nat) (acc : B) (xs : List Bool) :=
  xs.foldl (fun a x => mul a (alpha k) ^^^ bit x) acc

def weighted (k : Nat) : List Bool → B
  | [] => 0
  | x :: xs => (if x then alpha ((xs.length * k) % 255) else 0) ^^^ weighted k xs

def advance (k : Nat) (a : B) : Nat → B
  | 0 => a
  | n+1 => advance k (mul a (alpha k)) n

theorem advance_xor (k n : Nat) (a b : B) :
    advance k (a ^^^ b) n = advance k a n ^^^ advance k b n := by
  induction n generalizing a b with
  | zero => simp [advance]
  | succ n ih => simp only [advance, mul, gf_xor, ih]

theorem advance_zero (k n : Nat) : advance k 0 n = 0 := by
  induction n with
  | zero => simp [advance]
  | succ n ih => rw [advance, zero_mul, ih]

theorem advance_pow (k n i : Nat) : advance k (alpha i) n = alpha (i+n*k) := by
  induction n generalizing i with
  | zero => simp [advance]
  | succ n ih => rw [advance, alpha_mul, ih, Nat.succ_mul]; congr 1; omega

theorem horner_acc (k : Nat) (xs : List Bool) (acc : B) :
    horner k acc xs = advance k acc xs.length ^^^ weighted k xs := by
  induction xs generalizing acc with
  | nil => simp [horner, advance, weighted]
  | cons x xs ih =>
    change horner k (mul acc (alpha k) ^^^ bit x) xs = _
    rw [ih, List.length_cons, advance, advance_xor, weighted, lookup, BitVec.xor_assoc]
    cases x
    · simp only [bit, Bool.false_eq_true, if_false, advance_zero]
    · have h : advance k 1 xs.length = alpha (xs.length*k) := by
        simpa [alpha] using advance_pow k xs.length 0
      simp only [bit,if_true,h]

theorem syndrome_eq (k : Nat) (xs : List Bool) :
    horner k 0 xs = weighted k xs := by rw [horner_acc, advance_zero]; simp

def cXT (a : W) : W :=
  let t := a <<< 1
  select (t.getLsbD 8) (t ^^^ 0x11d#32) t

theorem xt_width : ∀ a : B, cXT (a.setWidth 32) = (xt a).setWidth 32 := by decide +kernel

def cRounds (x y acc : W) : Nat → W
  | 0 => acc
  | n+1 => cRounds (cXT x) (y >>> 1) (select (y.getLsbD 0) (acc ^^^ x) acc) n

theorem gf_prefix (x y a : B) (n : Nat) :
    cRounds (x.setWidth 32) (y.setWidth 32) (a.setWidth 32) n =
      (a ^^^ gf x y n).setWidth 32 := by
  induction n generalizing x y a with
  | zero => simp [gf,cRounds]
  | succ n ih =>
    have shr : ∀ b : B, (b.setWidth 32 >>> 1) = (b >>> 1).setWidth 32 := by decide +kernel
    have low : ∀ b : B, (b.setWidth 32).getLsbD 0 = b.getLsbD 0 := by decide +kernel
    rw [cRounds, select_eq, low, xt_width, shr, gf]
    split
    · rw [← BitVec.setWidth_xor, ih, BitVec.xor_assoc]
    · rw [ih]; simp

theorem gf_eight (x y : B) :
    (cRounds (x.setWidth 32) (y.setWidth 32) 0 8).setWidth 8 = mul x y := by
  simpa [mul] using congrArg (BitVec.setWidth 8) (gf_prefix x y 0 8)
-- Begin loop extraction
def cRound (x y a : W) : W × W × W :=
  let r := select ((y &&& 1#32) == 1#32) (a ^^^ x) a
  let t := x <<< 1
  (select (((t >>> 8) &&& 1#32) == 1#32) (t ^^^ 285#32) t, y >>> 1, r)

def pyRound (x y a : W) : W × W × W :=
  let r := a ^^^ (x &&& (0#32 - (y &&& 1#32)))
  let t := x <<< 1
  (t ^^^ (285#32 &&& (0#32 - ((t >>> 8) &&& 1#32))), y >>> 1, r)
-- End loop extraction
theorem source_round (x y a : B) :
    cRound (x.setWidth 32) (y.setWidth 32) (a.setWidth 32) =
    pyRound (x.setWidth 32) (y.setWidth 32) (a.setWidth 32) ∧
    cRound (x.setWidth 32) (y.setWidth 32) (a.setWidth 32) =
      (cXT (x.setWidth 32), (y.setWidth 32) >>> 1,
        select (y.getLsbD 0) ((a.setWidth 32) ^^^ (x.setWidth 32)) (a.setWidth 32)) := by
  have h : ∀ v : B, (v.setWidth 32 &&& 1#32) =
      if v.getLsbD 0 then 1#32 else 0#32 := by decide +kernel
  have g : ∀ v : B, (((v.setWidth 32 <<< 1) >>> 8) &&& 1#32) =
      if (v.setWidth 32 <<< 1).getLsbD 8 then 1#32 else 0#32 := by decide +kernel
  unfold cRound pyRound cXT
  dsimp only
  rw [h,g]
  have ones (v : W) : v &&& 4294967295#32 = v := BitVec.and_allOnes
  cases y.getLsbD 0 <;> cases (x.setWidth 32 <<< 1).getLsbD 8 <;> simp [select_eq,ones]


/-- The exponent 254 is public. Only the locator invariant below is needed
to rule out the Python decoder's division-by-zero exception. -/
def powerSteps (inv base : B) (exponent : Nat) : Nat → B
  | 0 => inv
  | n+1 => powerSteps (if exponent%2 = 1 then mul inv base else inv)
      (mul base base) (exponent/2) n

def divide (x y : B) : B := mul x (powerSteps 1 y 254 8)

def atB (xs : Array B) (i : Nat) : B := xs[i]?.getD 0

def prevAt (native : Bool) (values : Array B) (s i : Nat) : B :=
  if i ≤ s then
    atB values (if native then ((2^32+s-i)%2^32)%32 else s-i)
  else 0

theorem prev_index (values : Array B) (s i : Nat) (hs : s < 32) :
    prevAt true values s i = prevAt false values s i := by
  unfold prevAt
  split
  · simp only [if_true, Bool.false_eq_true, if_false]
    rw [show ((2^32+s-i)%2^32)%32 = s-i by omega]
  · rfl

def scatter (shift dest : Nat) (term : Nat → B) : Nat → B
  | 0 => 0
  | n+1 => let v := scatter shift dest term n
           if dest = n+shift then v ^^^ term n else v

def gathered (shift dest : Nat) (term : Nat → B) (n : Nat) : B :=
  if shift ≤ dest ∧ dest < n+shift then term (dest-shift) else 0

theorem scatter_prefix (shift dest : Nat) (term : Nat → B) (n : Nat) :
    scatter shift dest term n = gathered shift dest term n := by
  induction n with
  | zero => simp [scatter, gathered]; omega
  | succ n ih =>
    rw [scatter, ih, gathered, gathered]
    by_cases h : dest = n+shift
    · subst dest; simp
    · rw [if_neg h]
      simp only [show (shift ≤ dest ∧ dest < n + 1 + shift) ↔
        (shift ≤ dest ∧ dest < n + shift) by omega]

structure Locator where
  loc : Array B
  old : Array B
  degree : Nat
  shift : Nat
  prev : B

def initial : Locator :=
  let v : Array B := #[1] ++ Array.replicate 32 0
  ⟨v, v, 0, 1, 1⟩

def discrepancy (native : Bool) (values : Array B) (s : Nat) (u : Locator) : B :=
  (List.range 32).foldl (fun d j =>
    let i := j+1
    if i ≤ u.degree then d ^^^ mul (atB u.loc i) (prevAt native values s i) else d)
    (atB values s)

theorem discrepancy_eq (values : Array B) (s : Nat) (u : Locator) (hs : s < 32) :
    discrepancy true values s u = discrepancy false values s u := by
  simp only [discrepancy, fun i => prev_index values s i hs]

def step (native : Bool) (values : Array B) (s : Nat) (u : Locator) : Locator :=
  let d := discrepancy native values s u
  let factor := divide d u.prev
  let term := fun i => mul factor (atB u.old i)
  let next := Array.ofFn fun i : Fin 33 =>
    let delta := if native then scatter u.shift i.val term 33 else gathered u.shift i.val term 33
    if d ≠ 0 then atB u.loc i.val ^^^ delta else atB u.loc i.val
  if d ≠ 0 ∧ 2*u.degree ≤ s then ⟨next,u.loc,s+1-u.degree,1,d⟩
  else ⟨next,u.old,u.degree,u.shift+1,u.prev⟩

theorem step_eq (values : Array B) (s : Nat) (u : Locator) (hs : s < 32) :
    step true values s u = step false values s u := by
  simp only [step, discrepancy_eq values s u hs, scatter_prefix, if_true, Bool.false_eq_true, if_false]

def Safe (s : Nat) (u : Locator) : Prop :=
  u.degree ≤ s ∧ 1 ≤ u.shift ∧ u.shift ≤ s+1 ∧ u.prev ≠ 0 ∧ u.loc.size = 33 ∧ u.old.size = 33

theorem step_safe (d : Bool) (values : Array B) (s : Nat) (u : Locator) (h : Safe s u) :
    Safe (s+1) (step d values s u) := by
  unfold Safe at *
  unfold step
  dsimp only
  split <;> simp only [Array.size_ofFn] <;> grind

def locator (native : Bool) (values : Array B) : Nat → Locator
  | 0 => initial
  | s+1 => step native values s (locator native values s)

theorem locator_safe (d : Bool) (values : Array B) (n : Nat) :
    Safe n (locator d values n) := by
  induction n with
  | zero => simp [locator, initial, Safe]
  | succ n ih => rw [locator]; exact step_safe _ _ _ _ ih

theorem locator_prefix (values : Array B) (n : Nat) (hn : n ≤ 32) :
    locator true values n = locator false values n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [locator, locator, step_eq _ _ _ (by omega), ih (by omega)]


set_option maxHeartbeats 140000

def powers : Array B := Array.ofFn fun i : Fin 255 => alpha i.val
def table (k : Nat) : B := powers[k%255]'(by simp [powers, Nat.mod_lt _ (by decide : 0 < 255)])

theorem table_eq (k : Nat) : table k = alpha k := by
  simp only [table, powers, Array.getElem_ofFn, lookup]

def byTable (k : Nat) : List Bool → B
  | [] => 0
  | x :: xs => (if x then table (xs.length*k) else 0) ^^^ byTable k xs

theorem table_horner (xs : List Bool) (k : Nat) : byTable k xs = horner k 0 xs := by
  rw [syndrome_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [byTable,weighted,lookup,table_eq,ih]

def syndromes (native : Bool) (bits : Array Bool) : Array B :=
  Array.ofFn fun i : Fin 32 =>
    if native then byTable (i.val+1) bits.toList else horner (i.val+1) 0 bits.toList

theorem syndromes_eq (bits : Array Bool) : syndromes true bits = syndromes false bits := by
  simp only [syndromes, table_horner, if_true, Bool.false_eq_true, if_false]

def point (native : Bool) (i : Nat) : B :=
  if native then table (if i=0 then 0 else 255-i) else table ((255-i)%255)

theorem point_eq (i : Nat) : point true i = point false i := by
  simp only [point, if_true, Bool.false_eq_true, if_false, table_eq, lookup]
  split
  · subst i; exact cycle.symm
  · rfl

def rootValue (native : Bool) (u : Locator) (i n : Nat) : B :=
  ((List.range 33).reverse.take n).foldl (fun v j =>
    mul v (point native i) ^^^ (if j ≤ u.degree then atB u.loc j else 0)) 0

theorem root_prefix (u : Locator) (i n : Nat) :
    rootValue true u i n = rootValue false u i n := by simp only [rootValue,point_eq]

def roots (native : Bool) (u : Locator) : Array Bool :=
  Array.ofFn fun i : Fin 255 => rootValue native u i.val 33 == 0

theorem roots_eq (u : Locator) : roots true u = roots false u := by
  simp only [roots, root_prefix]

def rootCount (flags : Array Bool) : Nat :=
  flags.foldl (fun n b => if b then n+1 else n) 0

def flipAt (flags : Array Bool) (enable : Bool) (w : Array Bool) (i : Nat) :=
  let k := 254-i
  w.setIfInBounds k ((w[k]?.getD false) ^^ (enable && flags[i]?.getD false))

def correction (flags : Array Bool) (enable : Bool) (w : Array Bool) (n : Nat) :=
  (List.range n).foldl (flipAt flags enable) w

theorem correction_index (i : Fin 255) :
    254-i.val < 255 ∧ 254-(254-i.val)=i.val := by omega

def generator (i : Nat) : Bool :=
  (0x11BCB6CCE6906958AA17F2231050EB39 : Nat).testBit (124-i)

def row (w : Array Bool) (p n : Nat) :=
  let m := w[p]?.getD false
  (List.range n).foldl (fun v j =>
    v.setIfInBounds (p+j) (v[p+j]?.getD false ^^ (m && generator j))) w

def encodeStep (work : Array Bool) (pos : Nat) : Array Bool := row work pos 125

theorem encode_index (pos : Fin 131) (j : Fin 125) : pos.val + j.val < 255 := by omega

def encode (msg : Array Bool) : Array Bool :=
  let v := (List.range 131).foldl encodeStep (msg ++ Array.replicate 124 false)
  msg ++ v.extract 131 255

def pack (bits : Array Bool) (byte : Nat) : B :=
  (List.range 8).foldl (fun a i =>
    a ||| (bit (bits[3+8*byte+i]?.getD false) <<< (7-i))) 0

def nonzero (xs : Array B) : Bool := xs.any (· != 0)

def accept (err : Bool) (degree count : Nat) (residual mismatch : Bool) : Bool :=
  (!err || (decide (1 ≤ degree ∧ degree ≤ 16) && count == degree)) &&
    !residual && !mismatch

def output (bits : Array Bool) (valid : Bool) : Array B :=
  Array.ofFn fun i : Fin 16 => if valid then pack bits i.val else 0

def finish (w : Array Bool) (err : Bool) (u : Locator) (flags : Array Bool)
    (residual : Array B) : Array B × Bool :=
  let msg := Array.replicate 3 false ++ w.extract 3 131
  let valid := accept err u.degree (rootCount flags) (nonzero residual) (encode msg != w)
  (output w valid, valid)

def decode (native : Bool) (received : Array Bool) : Array B × Bool :=
  let full := Array.replicate 3 false ++ received
  let values := syndromes native full
  let u := locator native values 32
  let flags := roots native u
  let w := correction flags (nonzero values) full 255
  finish w (nonzero values) u flags (syndromes native w)

theorem decode_eq (received : Array Bool) :
    decode true received = decode false received := by
  simp only [decode, syndromes_eq, locator_prefix _ 32 (by decide), roots_eq]

theorem rejected_zero (d : Bool) (received : Array Bool)
    (h : (decode d received).2 = false) :
    (decode d received).1 = Array.replicate 16 (0 : B) := by
  have aux (w : Array Bool) (v : Bool) (hv : v = false) :
      output w v = Array.replicate 16 (0 : B) := by
    subst v
    apply Array.ext <;> simp [output]
  simp only [decode,finish] at h ⊢
  apply aux
  exact h

theorem correction_size (flags : Array Bool) (err : Bool) (w : Array Bool) (n : Nat) :
    (correction flags err w n).size = w.size := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold correction at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,flipAt, Array.size_setIfInBounds,ih]

theorem correction_prefix (flags : Array Bool) (err : Bool) (w : Array Bool) (hw : w.size = 255)
    (n : Nat) (hn : n ≤ 255) (i : Fin 255) :
    (correction flags err w n)[i.val]?.getD false =
      (w[i.val]?.getD false ^^ (decide (254-i.val < n) && err && flags[254-i.val]?.getD false)) := by
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    have hh : correction flags err w (n+1) = flipAt flags err (correction flags err w n) n := by
      simp [correction, List.range_succ]
    rw [hh, flipAt]
    by_cases h : 254-n=i.val
    · rw [h, Array.getElem?_setIfInBounds_self_of_lt (by rw [correction_size,hw]; exact i.isLt)]
      rw [ih (by omega), show 254-i.val=n by omega]
      simp
    · rw [Array.getElem?_setIfInBounds_ne h, ih (by omega)]
      rw [show decide (254-i.val < n) = decide (254-i.val < n+1) by
        apply Bool.eq_iff_iff.mpr; simp; omega]

theorem encode_prefix_size (w : Array Bool) (n : Nat) :
    ((List.range n).foldl encodeStep w).size = w.size := by
  have single (a : Array Bool) (i : Nat) : (encodeStep a i).size = a.size := by
    have same (xs : List Nat) (v : Array Bool) (m : Bool) :
        (xs.foldl (fun v j => v.setIfInBounds (i+j)
          (v[i+j]?.getD false ^^ (m && generator j))) v).size = v.size := by
      induction xs generalizing v with
      | nil => rfl
      | cons j js ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]
    unfold encodeStep row
    exact same _ _ _
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,single,ih]

def registerLoop (native : Bool) (x y a : W) : Nat → W
  | 0 => a
  | n+1 =>
    let v := if native then cRound x y a else pyRound x y a
    registerLoop native v.1 v.2.1 v.2.2 n

theorem source_prefix (native : Bool) (x y a : B) (n : Nat) :
    registerLoop native (x.setWidth 32) (y.setWidth 32) (a.setWidth 32) n =
    cRounds (x.setWidth 32) (y.setWidth 32) (a.setWidth 32) n := by
  induction n generalizing x y a with
  | zero => rw [registerLoop,cRounds]
  | succ n ih =>
    have shr : ∀ b : B, (b.setWidth 32 >>> 1) = (b >>> 1).setWidth 32 := by decide +kernel
    have low : ∀ b : B, (b.setWidth 32).getLsbD 0 = b.getLsbD 0 := by decide +kernel
    obtain ⟨eq,refineStep⟩ := source_round x y a
    rw [registerLoop, cRounds, ← eq, ite_self, refineStep, low, shr, xt_width, select_eq]
    dsimp only
    split
    · rw [← BitVec.setWidth_xor, ih]
    · exact ih _ _ _

theorem source_product (native : Bool) (x y : B) :
    (registerLoop native (x.setWidth 32) (y.setWidth 32) 0 8).setWidth 8 = mul x y := by
  change (registerLoop native _ _ ((0 : B).setWidth 32) 8).setWidth 8 = _
  rw [source_prefix]
  exact gf_eight x y

theorem row_size (w : Array Bool) (p n : Nat) : (row w p n).size = w.size := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [row,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Array.size_setIfInBounds] at *
    exact ih

theorem encoder_row (w : Array Bool) (hw : w.size = 255) (p : Fin 131)
    (i : Fin 255) (n : Nat) (hn : n ≤ 125) :
    (row w p.val n)[i.val]?.getD false =
    (w[i.val]?.getD false ^^ (decide (p.val ≤ i.val ∧ i.val < p.val+n) &&
      w[p.val]?.getD false && generator (i.val-p.val))) := by
  induction n with
  | zero =>
    rw [decide_eq_false (by omega : ¬(p.val ≤ i.val ∧ i.val < p.val+0))]
    simp [row]
  | succ n ih =>
    let k := p.val+n
    let v := row w p.val n
    have step' : row w p.val (n+1) = v.setIfInBounds k
        (v[k]?.getD false ^^ (w[p.val]?.getD false && generator n)) := by
      simp [v,k,row,List.range_succ]
    rw [step']
    by_cases h : k = i.val
    · rw [h, Array.getElem?_setIfInBounds_self_of_lt (by unfold v; rw [row_size,hw]; exact i.isLt)]
      unfold v
      rw [ih (by omega), show i.val-p.val=n by omega]
      simp only [decide_eq_false (by omega : ¬(p.val ≤ i.val ∧ i.val < p.val+n)),
        decide_eq_true (by omega : p.val ≤ i.val ∧ i.val < p.val+(n+1))]
      simp
    · rw [Array.getElem?_setIfInBounds_ne h]
      unfold v
      rw [ih (by omega)]
      simp only [show (p.val ≤ i.val ∧ i.val < p.val+(n+1)) ↔
              (p.val ≤ i.val ∧ i.val < p.val+n) by omega]

theorem accepted_checks (w : Array Bool) (err : Bool) (u : Locator) (flags : Array Bool)
    (residual : Array B) (h : (finish w err u flags residual).2 = true) :
    nonzero residual = false ∧ encode (Array.replicate 3 false ++ w.extract 3 131) = w ∧
    (err = true → 1 ≤ u.degree ∧ u.degree ≤ 16 ∧ rootCount flags = u.degree) := by
  simp [finish,accept] at h
  grind

/- Public replay. Record new register values at the same loop boundaries
as the diagnostic C and Python builds. -/
def digits (a : Array B) := String.intercalate " " (a.toList.map (fun v => toString v.toNat))
def binary (a : Array Bool) := String.mk (a.toList.map fun b => if b then '1' else '0')
def traceS (xs : Array B) : IO Unit := do
  for k in [:32] do IO.println s!"S {k+1} {(atB xs k).toNat}"

def replay (received : Array Bool) : IO Unit := do
  let full := Array.replicate 3 false ++ received
  let values := syndromes true full
  traceS values
  let mut u := initial
  for s in [:32] do
    let mut d := atB values s
    for i in [1:33] do
      if i ≤ u.degree then d := d ^^^ mul (atB u.loc i) (prevAt true values s i)
      IO.println s!"D {s} {i} {d.toNat}"
    let factor := divide d u.prev
    let mut updates := Array.replicate 33 (0 : B)
    for i in [:33] do
      let prod := mul factor (atB u.old i)
      for j in [:33] do
        if j = i + u.shift then updates := updates.setIfInBounds j (atB updates j ^^^ prod)
      IO.println s!"T {s} {i} {prod.toNat} {digits updates}"
    u := step true values s u
    IO.println s!"L {s} {d.toNat} {factor.toNat} {u.degree} {u.shift} {u.prev.toNat} {digits u.loc} {digits u.old}"
  let flags := roots true u
  let mut count := 0
  for i in [:255] do
    let mut v : B := 0
    for j in (List.range 33).reverse do
      v := mul v (point true i) ^^^ (if j ≤ u.degree then atB u.loc j else 0)
      IO.println s!"R {i} {j} {v.toNat}"
    let f := flags[i]?.getD false
    if f then count := count+1
    IO.println s!"H {i} {(bit f).toNat} {count}"
  let w := correction flags (nonzero values) full 255
  for i in [:255] do IO.println s!"C {i} {(bit (w[254-i]?.getD false)).toNat}"
  let check := syndromes true w
  traceS check
  let msg := Array.replicate 3 false ++ w.extract 3 131
  let mut work := msg ++ Array.replicate 124 false
  for i in [:131] do
    work := encodeStep work i
    IO.println s!"E {i} {binary work}"
  let coded := encode msg
  let mut diff := false
  for i in [:255] do
    diff := diff || (coded[i]? != w[i]?)
    IO.println s!"F {i} {(bit diff).toNat}"
  let out := finish w (nonzero values) u flags check
  unless out == decode true received && out == decode false received do
    throw (IO.userError "inconsistent decoder replay")
  for i in [:16] do IO.println s!"O {i} {(atB out.1 i).toNat}"
  IO.println s!"V {(bit out.2).toNat}"

end VCB.BCH

#print axioms VCB.BCH.source_round
#print axioms VCB.BCH.select_eq
#print axioms VCB.BCH.gf_prefix
#print axioms VCB.BCH.gf_eight
#print axioms VCB.BCH.alpha_mul
#print axioms VCB.BCH.cycle
#print axioms VCB.BCH.table_horner
#print axioms VCB.BCH.syndromes_eq
#print axioms VCB.BCH.prev_index
#print axioms VCB.BCH.scatter_prefix
#print axioms VCB.BCH.discrepancy_eq
#print axioms VCB.BCH.step_eq
#print axioms VCB.BCH.step_safe
#print axioms VCB.BCH.locator_safe
#print axioms VCB.BCH.locator_prefix
#print axioms VCB.BCH.root_prefix
#print axioms VCB.BCH.roots_eq
#print axioms VCB.BCH.correction_prefix
#print axioms VCB.BCH.encode_prefix_size
#print axioms VCB.BCH.decode_eq
#print axioms VCB.BCH.rejected_zero
#print axioms VCB.BCH.source_prefix
#print axioms VCB.BCH.source_product
#print axioms VCB.BCH.encoder_row
#print axioms VCB.BCH.accepted_checks

open VCB.BCH in
def vcbBCHTraceMain : IO Unit := do
  for a in [:256] do
    let row := Array.ofFn fun b : Fin 256 =>
      (registerLoop true (BitVec.ofNat 32 a) (BitVec.ofNat 32 b.val) 0 8).setWidth 8
    IO.println s!"G {a} {digits row}"
  let stream ← IO.getStdin
  let some n := (← stream.getLine).trim.toNat? | throw (IO.userError "case count")
  for _ in [:n] do
    let xs := (← stream.getLine).trim.toList
    unless xs.length == 252 && xs.all (fun c => c == '1' || c == '0') do
      throw (IO.userError "expected 252 bits")
    replay (xs.map (· == '1')).toArray
