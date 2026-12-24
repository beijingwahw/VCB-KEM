import QROMMean

/-! Exact joint law for a fixed public key. Every spare coordinate is retained
by the permutation, including the overwritten coin, KDF entry and J row. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
noncomputable section
namespace VCB.QGame.Joint
open Finset

abbrev Seed := Fin (2^512)
scoped instance wordFinite : Fintype Word :=
  Fintype.ofEquiv (Fin (2^256)) ⟨fun x => ⟨x⟩,fun b => b.toFin,fun _ => rfl,fun _ => rfl⟩

structure Draw (M C : Type) where
  bit : Bool
  m : M
  z : Seed
  r : M → Word
  t : Table M C Word
  j : Seed → C → Word
  coins : Word
  key : Word
  fake : Word

variable {M C : Type}

abbrev Product (M C : Type) :=
  Bool × M × Seed × (M → Word) × Table M C Word × (Seed → C → Word) × Word × Word × Word

def coordinates : Product M C ≃ Draw M C where
  toFun p := let (b,m,z,r,t,j,v,k,a) := p; ⟨b,m,z,r,t,j,v,k,a⟩
  invFun s := (s.bit,s.m,s.z,s.r,s.t,s.j,s.coins,s.key,s.fake)
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype M] [Fintype C] [DecidableEq M] [DecidableEq C] : Fintype (Draw M C) :=
  Fintype.ofEquiv _ coordinates

instance [Nonempty M] : Nonempty (Draw M C) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  exact ⟨⟨true,m,0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,0,0,0⟩⟩

def hidden (p : Draw M C × Seed) : Draw M C × Seed :=
  ({p.1 with z := p.2}, p.1.z)

theorem hidden_twice : Function.Involutive (hidden (M:=M) (C:=C)) := fun _ => rfl

def toggle (s : Draw M C) := {s with bit := !s.bit}

theorem toggle_twice : Function.Involutive (toggle (M:=M) (C:=C)) := by
  intro s; simp [toggle]

def chooseKey (s : Draw M C) :=
  if s.bit then s else {s with key := s.fake, fake := s.key}

theorem key_twice : Function.Involutive (chooseKey (M:=M) (C:=C)) := by
  intro s; cases h : s.bit <;> simp [chooseKey,h]
  rw [← h]

variable [DecidableEq M] [DecidableEq C]

def coinsAt (s : Draw M C) :=
  {s with r := Function.update s.r s.m s.coins, coins := s.r s.m}

omit [DecidableEq C] in
theorem coins_twice : Function.Involutive (coinsAt (M:=M) (C:=C)) := by
  intro s; simp [coinsAt]

def star (enc : M → Word → C) (s : Draw M C) := image enc s.r s.m

def keyAt (enc : M → Word → C) (s : Draw M C) :=
  {s with t := plant s.m (star enc s) s.key s.t, key := s.t (star enc s) (some s.m)}

theorem plant_twice (m : M) (c : C) (v : Word) (t : Table M C Word) :
    plant m c (t c (some m)) (plant m c v t) = t := by
  funext x y
  by_cases h : x=c ∧ y=some m
  · rw [h.1,h.2]; simp [plant]
  · simp [plant,h]

theorem cell_twice (enc : M → Word → C) : Function.Involutive (keyAt enc) := by
  intro s
  unfold keyAt
  simp only [star,plant_twice]
  simp [plant]

def columns (enc : M → Word → C) (dec : C → M) (s : Draw M C) :=
  {s with t := relabel (image enc s.r) dec (star enc s) s.t}

theorem columns_twice (enc : M → Word → C) (dec : C → M) :
    Function.Involutive (columns enc dec) := by
  intro s
  unfold columns
  simp only [star,relabel_twice (image enc s.r) dec (image enc s.r s.m) s.t]

def withPrivate (t : Table M C Word) (k : C → Word) : Table M C Word
  | c, none => k c
  | c, some m => t c (some m)

def rejection (s : Draw M C) := {s with t := withPrivate s.t (s.j s.z), j := Function.update s.j s.z (fun c => s.t c none)}

omit [DecidableEq M] [DecidableEq C] in
theorem rejection_twice : Function.Involutive (rejection (M:=M) (C:=C)) := by
  intro s
  have e : withPrivate (withPrivate s.t (s.j s.z)) (fun c => s.t c none) = s.t := by
    funext c i; cases i <;> rfl
  simp only [rejection,Function.update_self,e]
  change {s with j := Function.update (Function.update s.j s.z (fun c => s.t c none)) s.z (s.j s.z)} = s
  rw [Function.update_idem, Function.update_eq_self]

def coupled (enc : M → Word → C) (dec : C → M) (s : Draw M C) :=
  rejection (columns enc dec (keyAt enc (coinsAt (chooseKey s))))

theorem joint_law [Fintype M] [Fintype C] (enc : M → Word → C) (dec : C → M)
    (f : Draw M C → ℝ) : avg (fun s => f (coupled enc dec s)) = avg f := by
  unfold coupled
  rw [avg_flip chooseKey key_twice (fun s => f (rejection (columns enc dec (keyAt enc (coinsAt s))))),
    avg_flip coinsAt coins_twice (fun s => f (rejection (columns enc dec (keyAt enc s)))),
    avg_flip (keyAt enc) (cell_twice enc) (fun s => f (rejection (columns enc dec s))),
    avg_flip (columns enc dec) (columns_twice enc dec) (fun s => f (rejection s)),
    avg_flip rejection rejection_twice]

end VCB.QGame.Joint
end

#print axioms VCB.QGame.Joint.plant_twice
#print axioms VCB.QGame.Joint.coins_twice
#print axioms VCB.QGame.Joint.cell_twice
#print axioms VCB.QGame.Joint.columns_twice
#print axioms VCB.QGame.Joint.rejection_twice
#print axioms VCB.QGame.Joint.joint_law
