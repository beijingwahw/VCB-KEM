import BCH
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Binary BCH arithmetic, built from the executable byte multiplication.
All checks of the primitive element use kernel reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace VCB.BCH.Radius
open Finset

theorem primitive : ∀ i : Fin 254, alpha (i.val+1) ≠ 1 := by decide +kernel

theorem alpha_ne (n : Nat) : alpha n ≠ 0 := by
  rw [← lookup]
  intro h
  have t := alpha_mul (n%255) (255-n%255)
  rw [h, BCH.zero_mul, show n%255+(255-n%255)=255 by omega, cycle] at t
  exact (by decide : (0 : B) ≠ 1) t

theorem injective_exp {i j : Nat} (hi : i < 255) (hj : j < 255)
    (h : alpha i = alpha j) : i = j := by
  have lt (a b : Nat) (hab : a < b) (hb : b < 255) (he : alpha a = alpha b) : False := by
    have e := congrArg (fun x => mul x (alpha (255-a))) he
    dsimp only at e
    rw [alpha_mul,alpha_mul,show a+(255-a)=255 by omega,cycle,
      show b+(255-a)=(b-a-1+1)+255 by omega,period] at e
    exact primitive ⟨b-a-1,by omega⟩ e.symm
  rcases Nat.lt_trichotomy i j with t|t|t
  · exact (lt _ _ t hj h).elim
  · exact t
  · exact (lt _ _ t hi h.symm).elim

def bytes : Fin 256 ≃ B := ⟨fun x => ⟨x⟩, fun b => b.toFin, fun _ => rfl, fun _ => rfl⟩
local instance : Fintype B := Fintype.ofEquiv _ bytes

def enum (i : Fin 256) : B := if i.val=255 then 0 else alpha i.val

theorem reps (x : B) : x = 0 ∨ ∃ i, x = alpha i := by
  have hi : Function.Injective enum := by
    intro i j e
    unfold enum at e
    split at e <;> split at e
    · exact Fin.ext (by omega)
    · exact (alpha_ne _ e.symm).elim
    · exact (alpha_ne _ e).elim
    · exact Fin.ext (injective_exp (by omega) (by omega) e)
  obtain ⟨i,rfl⟩ := ((Fintype.bijective_iff_injective_and_card enum).mpr
    ⟨hi,Fintype.card_congr bytes⟩).2 x
  unfold enum
  split
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

theorem times_comm (x y : B) : mul x y = mul y x := by
  have mz : ∀ b : B, mul b 0 = 0 := by decide +kernel
  rcases reps x with rfl|⟨i,rfl⟩ <;> rcases reps y with rfl|⟨j,rfl⟩ <;>
    simp only [BCH.zero_mul,mz,alpha_mul,Nat.add_comm]

theorem times_assoc (x y z : B) : mul (mul x y) z = mul x (mul y z) := by
  have mz (b : B) : mul b 0 = 0 := by rw [times_comm,BCH.zero_mul]
  rcases reps x with rfl|⟨i,rfl⟩ <;> rcases reps y with rfl|⟨j,rfl⟩ <;>
    rcases reps z with rfl|⟨k,rfl⟩ <;> simp only [BCH.zero_mul,mz,alpha_mul,Nat.add_assoc]

structure F where
  val : B
  deriving DecidableEq

instance : Fintype F := Fintype.ofEquiv B ⟨F.mk,F.val,fun _ => rfl,fun _ => rfl⟩
instance : Zero F := ⟨⟨0⟩⟩
instance : One F := ⟨⟨1⟩⟩
instance : Add F := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Mul F := ⟨fun a b => ⟨mul a.val b.val⟩⟩
instance : Neg F := ⟨id⟩

theorem times (x y : F) : x*y=y*x := congrArg F.mk (times_comm _ _)
theorem dist (x y z : F) : (x+y)*z=x*z+y*z := congrArg F.mk (gf_xor _ _ _ 8)

instance : CommRing F where
  add_assoc a b c := congrArg F.mk (BitVec.xor_assoc _ _ _)
  add_comm a b := congrArg F.mk (BitVec.xor_comm _ _)
  add_zero a := congrArg F.mk (show a.val ^^^ 0#8 = a.val by simp)
  zero_add a := congrArg F.mk (show 0#8 ^^^ a.val = a.val by simp)
  neg_add_cancel a := congrArg F.mk (BitVec.xor_self (x:=a.val))
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_comm := times
  mul_assoc a b c := congrArg F.mk (times_assoc _ _ _)
  zero_mul a := congrArg F.mk (BCH.zero_mul a.val)
  mul_zero a := (times a 0).trans (congrArg F.mk (BCH.zero_mul a.val))
  one_mul a := congrArg F.mk (BCH.mul_one a.val)
  mul_one a := (times a 1).trans (congrArg F.mk (BCH.mul_one a.val))
  right_distrib := dist
  left_distrib a b c := by rw [times,dist,times b,times c]

instance : Nontrivial F := ⟨⟨0,1,by decide⟩⟩
instance : NoZeroDivisors F where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨a⟩ ⟨b⟩ h
    replace h : mul a b = 0 := congrArg F.val h
    rcases reps a with rfl|⟨i,rfl⟩
    · exact .inl rfl
    rcases reps b with rfl|⟨j,rfl⟩
    · exact .inr rfl
    rw [alpha_mul] at h
    exact (alpha_ne _ h).elim

@[simp] theorem twice (x : F) : x + x = 0 := congrArg F.mk (BitVec.xor_self (x:=x.val))
@[simp] theorem wrap_zero : F.mk 0 = 0 := rfl
@[simp] theorem wrap_one : F.mk 1 = 1 := rfl
theorem wrap_xor (a b : B) : F.mk (a ^^^ b) = F.mk a + F.mk b := rfl
theorem wrap_mul (a b : B) : F.mk (mul a b) = F.mk a * F.mk b := rfl

def X (i : Nat) : F := ⟨alpha i⟩
def Y (i : Nat) : F := X (255-i)
theorem X_ne (i : Nat) : X i ≠ 0 := fun h => alpha_ne i (congrArg F.val h)
theorem XY (i : Nat) (hi : i < 255) : X i * Y i = 1 := by
  unfold Y X
  rw [← wrap_mul,alpha_mul,show i+(255-i)=255 by omega, cycle,wrap_one]
theorem X_pow (i n : Nat) : X i ^ n = X (i*n) := by
  induction n with
  | zero => simp only [pow_zero, Nat.mul_zero]; rfl
  | succ n ih => rw [pow_succ,ih,Nat.mul_succ]; exact congrArg F.mk (alpha_mul _ _)


theorem power_steps (a b : B) (n e : Nat) (he : e < 2^n) :
    F.mk (powerSteps a b e n) = F.mk a * F.mk b ^ e := by
  induction n generalizing a b e with
  | zero =>
    have h : e=0 := by simpa using he
    rw [h,powerSteps,pow_zero,_root_.mul_one]
  | succ n ih =>
    rw [powerSteps, ih _ _ _ (by rw [pow_succ] at he; omega),wrap_mul,← sq,← pow_mul]
    split
    · rw [wrap_mul, mul_assoc, ← pow_succ', show 2*(e/2)+1=e by omega]
    · rw [show 2*(e/2)=e by omega]

theorem divide_ok (a b : B) (hb : b ≠ 0) :
    F.mk (divide a b) * F.mk b = F.mk a := by
  rw [divide,wrap_mul,power_steps _ _ _ _ (by decide),wrap_one,one_mul,mul_assoc,← pow_succ]
  rcases reps b with h|⟨i,rfl⟩
  · contradiction
  change F.mk a * (X i)^255 = _
  rw [X_pow,X, ← lookup (i*255),Nat.mul_mod_left]
  exact _root_.mul_one _

end VCB.BCH.Radius

#print axioms VCB.BCH.Radius.primitive
#print axioms VCB.BCH.Radius.X_pow
#print axioms VCB.BCH.Radius.divide_ok
