import V5LoopGame
import Mathlib.Data.Fintype.BigOperators

/-! A single explicit prefix for the fixed sampler and game.
This is a finite-state bound, far beyond any physical allocation.
Nothing in the implementation allocates this prefix or uses a cutoff. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

theorem period_bound (s : State) :
    ∃ p : ℕ, 0 < p ∧ p ≤ 2^1600 ∧ Keccak.permute^[p] s = s := by
  let e : Fin (2^64) ≃ Lane :=
    ⟨fun x => ⟨x⟩, fun b => b.toFin, fun _ => rfl, fun _ => rfl⟩
  letI : Fintype Lane := Fintype.ofEquiv _ e
  have size : Fintype.card State = 2^1600 := by
    have cw : Fintype.card Lane = 2^64 := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
    rw [Fintype.card_pi_const, Fintype.card_pi_const, cw]
    rfl
  obtain ⟨a,b,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (2^1600+1) => Keccak.permute^[n.val] s)
    (by rw [Fintype.card_fin,size]; exact Nat.lt_succ_self _)
  have step (i j : Fin (2^1600+1)) (lt : i < j)
      (h : Keccak.permute^[j.val] s = Keccak.permute^[i.val] s) :
      ∃ p : ℕ, 0 < p ∧ p ≤ 2^1600 ∧ Keccak.permute^[p] s = s := by
    refine ⟨j.val-i.val,Nat.sub_pos_of_lt lt,(Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.isLt),
      permute_injective.iterate i.val ?_⟩
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp lt.le),h]
  rcases ne.lt_or_gt with lt|gt
  · exact step a b lt he.symm
  · exact step b a gt he

def padded (m : Bytes) := grid (absorb (freeze Keccak.initial) 31 m)

theorem aligned_triple (m : Bytes) (hm : m.length < 64) {p : ℕ} (hp : 0 < p)
    (ret : Keccak.permute^[p] (padded m) = padded m) (n u : ℕ) (hu : u ≤ 2) :
    emitted m (3*(136*(p*(n+1))-24)+u) = 0 := by
  let t := p * (n+1)
  have big : n+1 ≤ t := Nat.le_mul_of_pos_left _ hp
  have back : Keccak.permute^[3*t] (padded m) = padded m := by
    rw [show 3*t = p * (3*(n+1)) by unfold t; ac_rfl,Function.iterate_mul]
    exact Function.iterate_fixed ret _
  have z := zero_bytes (padded m) (padding_zero m hm)
  let k := 136*t - 24
  change readByte (Keccak.permute^[(3*k+u)/136] (Keccak.permute (padded m))) ((3*k+u)%136) = 0
  rw [← Function.iterate_succ_apply,show ((3*k+u)/136).succ = 3*t by unfold k; omega,
    show (3*k+u)%136 = 64+u by unfold k; omega,back]
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl
  · exact z.1
  · exact z.2.1
  · exact z.2.2

theorem accepted_by_period (m : Bytes) (hm : m.length < 64) {p : ℕ} (hp : 0 < p)
    (ret : Keccak.permute^[p] (padded m) = padded m) (n : ℕ) :
    2*n ≤ (good m (136*(p*n))).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let k := 136*(p*(n+1)) - 24
    have z := aligned_triple m hm hp ret n
    have pair := pair_growth m k (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide))
    have prev := good_mono m (show 136*(p*n) ≤ k by unfold k; rw [Nat.mul_succ]; omega)
    have next := good_mono m (show k+1 ≤ 136*(p*(n+1)) by unfold k; rw [Nat.mul_succ]; omega)
    omega

def limit : ℕ := 1607

theorem sufficient_limit (rho : Word) :
    sufficient (sample shake) rho (blockSize limit) = true := by
  apply (enough_iff _ _ _).mpr
  intro i j
  let m := (parts rho i j).flatten
  obtain ⟨p,hp,le,ret⟩ := period_bound (padded m)
  have h := accepted_by_period m (frame_short rho i j) hp ret 128
  let k := 136*(p*128)
  have sz : 3*k ≤ blockSize limit := by
    unfold k blockSize limit
    omega
  obtain ⟨ys,he⟩ := accepted_extends (sample_coherent coherent_shake) rho i j (by omega) sz
  have same : good m k = accepted (sample shake) rho (3*k) i j := by
    unfold m good
    rw [frame]
    rfl
  rw [he,← same,List.length_append]
  exact h.trans (Nat.le_add_right _ _)

theorem key_limit (d : Word) :
    generated shake fixedHash d limit = some (fixedKey d) := by
  have h : generated shake fixedHash d limit = some (build shake fixedHash (blockSize limit) d) := by
    unfold generated
    rw [grow_eq (sample_coherent coherent_shake),checkedMatrix,if_pos (sufficient_limit _)]
    rfl
  exact h.trans (congrArg some (same_key d h))

theorem firstRound_le (d : Word) : firstRound d ≤ limit := by
  by_contra! bad
  have h := least_success d limit bad
  rw [key_limit] at h
  contradiction

theorem count_le (rho : Word) (i j : Fin 4) :
    3 * count rho i j ≤ blockSize limit :=
  enough_prefix rho i j (sufficient_limit rho)

theorem refills_le (rho : Word) (i j : Fin 4) :
    refills rho i j ≤ limit := by
  have h : refills rho i j = 0 ∨ blockSize (refills rho i j - 1) < 3 * count rho i j :=
    (Classical.choose_spec (refill_exists rho i j)).2.1
  by_contra! bad
  have le : blockSize limit ≤ blockSize (refills rho i j - 1) := by
    unfold blockSize
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rcases h with h|h
  · omega
  · exact (not_lt_of_ge ((count_le rho i j).trans le)) h

theorem uniform_bound {Z : Type} [Fintype Z] (b : Buffers) (p : Policy Z) (pre q : ℕ) :
    adaptiveAPI (C.stream 31) cHash (cKey b) p pre q =
      adaptiveAPI shake fixedHash pyKey p pre q ∧
    (∀ d, generated shake fixedHash d 1607 = some (cKey b d)) ∧
    |adaptiveAPI (C.stream 31) cHash (cKey b) p pre q - 1/2| ≤
      total5 shake fixedHash (blockSize 1607) p pre q := by
  have eq : cKey b = fixedKey := funext fun d => (keys_eq b d).1
  have pub : fixedKey = build shake fixedHash (blockSize limit) :=
    funext fun d => generated_prefix coherent_shake fixedHash d (key_limit d)
  refine ⟨(loop_bound b p pre q).1,?_,?_⟩
  · rw [eq]
    exact key_limit
  · rw [xof_eq,cHash_eq,eq,pub,api_game]
    exact seeded_bound _ _ _ _ _ _

end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.period_bound
#print axioms VCB.QGame.Joint.V5.Loop.aligned_triple
#print axioms VCB.QGame.Joint.V5.Loop.accepted_by_period
#print axioms VCB.QGame.Joint.V5.Loop.sufficient_limit
#print axioms VCB.QGame.Joint.V5.Loop.key_limit
#print axioms VCB.QGame.Joint.V5.Loop.firstRound_le
#print axioms VCB.QGame.Joint.V5.Loop.count_le
#print axioms VCB.QGame.Joint.V5.Loop.refills_le
#print axioms VCB.QGame.Joint.V5.Loop.uniform_bound
