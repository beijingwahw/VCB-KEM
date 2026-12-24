import V5ByteGame

/-! The ideal failure charge factors conditionally on one fixed key and
its complete coin-indexed sampling table. No independence between keys,
messages' failure rates, or fixed SHAKE outputs is postulated. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
noncomputable section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

open Finset

def rowProd (f : Word → Word → ℝ) (t : Finset Word) (s : Draw5) :=
  ∏ m ∈ t, f m (s.r m)

theorem fresh_row (f : Word → Word → ℝ) (t : Finset Word) (m : Word)
    (fresh : m ∉ t) (s : Draw5) (v : Word) :
    rowProd f (insert m t) (Joint.exchange m (s,v)).1 = rowProd f t s * f m v := by
  unfold rowProd
  rw [prod_insert fresh,mul_comm]
  simp only [Joint.exchange,Function.update_self]
  refine congrArg (· * f m v) (prod_congr rfl ?_)
  intro j hj
  rw [Function.update_of_ne (show j ≠ m by rintro rfl; exact fresh hj)]

theorem average_rows (f : Word → Word → ℝ) (t : Finset Word) :
    avg (rowProd f t) = ∏ m ∈ t, avg (f m) := by
  induction t using Finset.induction_on with
  | empty => unfold rowProd; simp [avg_const]
  | @insert m t fresh ih =>
    rw [refresh (Joint.exchange m) (exchange_twice m)]
    simp_rw [fresh_row f t m fresh,avg_scale]
    rw [prod_insert fresh, ← ih, ← avg_scale]
    exact congrArg avg (funext fun s => mul_comm _ _)

def goodCoin (e : Encrypt Wire) (d : Wire → Word) (m v : Word) : ℝ :=
  1 - bad e d m v

theorem cap_product (e : Encrypt Wire) (d : Wire → Word) (s : Draw5) :
    capped e d s = 1 - rowProd (goodCoin e d) univ s := by
  by_cases ok : ∀ m, d (e m (s.r m)) = m
  · simp [capped,charge,rowProd,goodCoin,bad,ok]
  push Not at ok
  obtain ⟨m,ne⟩ := ok
  have high : 1 ≤ charge e d s := le_of_not_gt fun low => ne (decoded e d s low m)
  have zero : rowProd (goodCoin e d) univ s = 0 := by
    exact prod_eq_zero (mem_univ m) (by simp [goodCoin,bad,ne])
  rw [capped,min_eq_left high,zero,sub_zero]

def rowFailure (e : Encrypt Wire) (d : Wire → Word) :=
  1 - ∏ m, (1 - avg (bad e d m))

theorem average_cap (e : Encrypt Wire) (d : Wire → Word) :
    avg (capped e d) = rowFailure e d := by
  have row (m : Word) : avg (goodCoin e d m) = 1 - avg (bad e d m) := by
    unfold goodCoin
    rw [avg_sub,avg_const]
  rw [show capped e d = (fun s => 1 - rowProd (goodCoin e d) univ s) from
    funext (cap_product e d),avg_sub,avg_const,average_rows]
  simp only [row,rowFailure]

theorem table_exact :
    tableCost = avg (fun k => rowFailure (enc5 fixedHash k) (dec5 k)) := by
  exact congrArg avg (funext fun k => average_cap _ _)

theorem row_bound {Z : Type} [Fintype Z] (b : Buffers) (p : Policy Z) (n q : ℕ) :
    |byteGame b p n q - 1/2| ≤ jointGap p n q +
      (n * mu + avg (fun k => rowFailure (enc5 fixedHash k) (dec5 k)) +
        2 * q * √(2 * (mu + excess (delayed p n) q) + rowLoss q + mu512)) := by
  rw [← table_exact]
  exact (byte_bound b p n q).2.trans (min_le_right _ _)

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.fresh_row
#print axioms VCB.QGame.Joint.V5.Loop.Binary.average_rows
#print axioms VCB.QGame.Joint.V5.Loop.Binary.cap_product
#print axioms VCB.QGame.Joint.V5.Loop.Binary.average_cap
#print axioms VCB.QGame.Joint.V5.Loop.Binary.table_exact
#print axioms VCB.QGame.Joint.V5.Loop.Binary.row_bound
