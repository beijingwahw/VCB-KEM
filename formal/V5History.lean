import V5Concrete

/-! An adaptive classical decapsulation prefix, followed by the existing
quantum strategy. Both executions use the same secret and challenge draw. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

abbrev Requests := List Word → Wire

def record (ask : Requests) (reply : Wire → Word) : ℕ → List Word × Finset Wire
  | 0 => ([],∅)
  | n+1 =>
    let v := record ask reply n
    let c := ask v.1
    (reply c :: v.1, insert c v.2)

theorem record_size (ask : Requests) (reply : Wire → Word) (n : ℕ) :
    (record ask reply n).2.card ≤ n := by
  induction n with
  | zero => simp [record]
  | succ n ih =>
    rw [record]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

def hide (reply : Wire → Word) (star c : Wire) := if c = star then 0 else reply c

theorem record_same (ask : Requests) (r : Wire → Word) (c : Wire) (n : ℕ)
    (h : c ∉ (record ask r n).2) :
    record ask (hide r c) n = record ask r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [record, mem_insert,not_or] at h
    simp only [record, ih h.2, hide, if_neg (Ne.symm h.1)]

theorem mean_gap {I : Type} [Fintype I] [Nonempty I] {f g : I → ℝ} {r : ℝ}
    (h : ∀ i, |f i - g i| ≤ r) : |avg f - avg g| ≤ r := by
  rw [← avg_sub]
  exact (avg_abs _).trans (avg_bound h)

def faultRate (g : Word → Wire) (d : Wire → Word) : ℝ :=
  ((univ.filter fun m => d (g m) ≠ m).card : ℝ) / (Fintype.card Word : ℝ)

theorem hit_rate (g : Word → Wire) (d : Wire → Word) (xs : Finset Wire) (n : ℕ)
    (h : xs.card ≤ n) : avg (fun m => if g m ∈ xs then (1:ℝ) else 0) ≤
      n * mu + faultRate g d := by
  have e := (early_count g d xs).trans (Nat.add_le_add_right h _)
  rw [avg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by positivity)).trans_eq ?_
  rw [Nat.cast_add,add_div,faultRate,word_count,Nat.cast_pow,Nat.cast_ofNat]
  unfold mu
  ring

variable {Z K : Type} [Fintype Z]

structure Policy (Z : Type) [Fintype Z] where
  ask : Public → Requests
  finish : Public → List Word → Adversary Word Wire Z

def onView (f : View Wire → Adversary Word Wire Z) : Adversary Word Wire Z where
  start t := (f t).start t
  unit t := (f t).unit t
  next t := (f t).next t
  yes t := (f t).yes t

def delayed (p : Policy Z) (n : ℕ) : Player Z := fun pk =>
  onView fun t => p.finish pk (record (p.ask pk) (fun c => (t.2.2 c).getD 0) n).1

theorem win_range (a : Adversary Word Wire Z) (e : Encrypt Wire) (d : Wire → Word)
    (q : ℕ) (s : Draw Word Wire) :
    0 ≤ realWin a e d q s ∧ realWin a e d q s ≤ 1 := by
  let t := observed e d s
  let v := path a t (publicOracle s) q
  have u : ‖v‖ = 1 := unit_walk _ (a.unit _) _ _ _
  have l := pos (project (a.yes t) v)
  have r := split_norm (a.yes t) v
  rw [u,one_pow,norm_mass] at r
  have b : mass (project (a.yes t) v) ≤ 1 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) r.le
  change 0 ≤ score s.bit (mass (project (a.yes t) v)) ∧ score s.bit (mass (project (a.yes t) v)) ≤ 1
  cases s.bit <;> simp only [score, Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith

def realReply (e : Encrypt Wire) (d : Wire → Word) (s : Draw Word Wire) :=
  v5Decaps (bindTables e d s.r (actual s)) () () ()

def preWin (p : Policy Z) (pk : Public) (e : Encrypt Wire) (d : Wire → Word)
    (n q : ℕ) (s : Draw Word Wire) :=
  realWin (p.finish pk (record (p.ask pk) (realReply e d s) n).1) e d q s

theorem until_hit (p : Policy Z) (pk : Public) (e : Encrypt Wire) (d : Wire → Word)
    (n q : ℕ) (s : Draw Word Wire) :
    |preWin p pk e d n q s - realWin (delayed p n pk) e d q s| ≤
      if e s.m (s.r s.m) ∈ (record (p.ask pk) (realReply e d s) n).2 then 1 else 0 := by
  split
  · have x := win_range (p.finish pk (record (p.ask pk) (realReply e d s) n).1) e d q s
    have y := win_range (delayed p n pk) e d q s
    unfold preWin
    exact abs_le.mpr (by constructor <;> linarith)
  · rename_i h
    have hsame := record_same (p.ask pk) (realReply e d s) _ n h
    have he : (fun c => ((observed e d s).2.2 c).getD 0) =
        hide (realReply e d s) (e s.m (s.r s.m)) := by
      funext c
      change (if c = e s.m (s.r s.m) then none else some (realReply e d s c)).getD 0 = _
      unfold hide
      split <;> rfl
    change |preWin p pk e d n q s - realWin (p.finish pk
      (record (p.ask pk) (fun c => ((observed e d s).2.2 c).getD 0) n).1) e d q s| ≤ 0
    rw [he,hsame,preWin,sub_self,abs_zero]

theorem coupled_prefix (p : Policy Z) (pk : Public) (x : Stream) (h : Hash)
    (e : Encrypt Wire) (d : Wire → Word) (n q : ℕ) :
    |avg (fun s => preWin p pk e d n q (install x h pk s)) -
      avg (fun s => realWin (delayed p n pk) e d q (install x h pk s))| ≤
      n * mu + faultRate (fun m => e m (coinsFor h (keyHash h pk) m)) d := by
  rw [← avg_sub, refresh exchange (fun _ => rfl)]
  refine (avg_abs _).trans (avg_bound fun s => ?_)
  refine (avg_abs _).trans ((avg_mono (fun m =>
    until_hit p pk e d n q (install x h pk (exchange (s,m)).1))).trans ?_)
  exact hit_rate (fun m => e m (coinsFor h (keyHash h pk) m)) d
    (record (p.ask pk) (realReply e d (install x h pk s)) n).2 n (record_size _ _ _)

variable [Fintype K] [Nonempty K]

def preGame (b : System K) (p : Policy Z) (n q : ℕ) (h : Hash) :=
  avg fun k =>
    let pk := publicKey b k b.fixed
    avg fun s => preWin p pk (enc b (fun _ => b.fixed) k) (dec b (fun _ => b.fixed) k)
      n q (install b.fixed h pk s)

def fixedError (b : System K) (h : Hash) :=
  avg fun k => faultRate (fun m => enc b (fun _ => b.fixed) k m
    (coinsFor h (keyHash h (publicKey b k b.fixed)) m)) (dec b (fun _ => b.fixed) k)

theorem pre_coupling (b : System K) (p : Policy Z) (n q : ℕ) (h : Hash) :
    |preGame b p n q h - concrete b (delayed p n) q h| ≤ n * mu + fixedError b h := by
  unfold preGame concrete fixedError
  rw [← avg_sub, ← avg_const (Ω:=K) (n * mu), ← avg_add]
  exact (avg_abs _).trans (avg_mono fun k => coupled_prefix p _ _ _ _ _ n q)

theorem pre_bound (b : System K) (p : Policy Z) (n q : ℕ) (h : Hash) :
    |preGame b p n q h - 1/2| ≤ n * mu + fixedError b h +
      (coinCost b (delayed p n) q h + gameBound b (delayed p n) q) :=
  (abs_sub_le _ (concrete b (delayed p n) q h) _).trans
    (add_le_add (pre_coupling b p n q h) (concrete_bound _ _ _ _))

end VCB.QGame.Joint.V5
end

#print axioms VCB.QGame.Joint.V5.record_size
#print axioms VCB.QGame.Joint.V5.record_same
#print axioms VCB.QGame.Joint.V5.mean_gap
#print axioms VCB.QGame.Joint.V5.hit_rate
#print axioms VCB.QGame.Joint.V5.win_range
#print axioms VCB.QGame.Joint.V5.until_hit
#print axioms VCB.QGame.Joint.V5.coupled_prefix
#print axioms VCB.QGame.Joint.V5.pre_coupling
#print axioms VCB.QGame.Joint.V5.pre_bound
