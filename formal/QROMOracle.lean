import QROMDraw

/-! Public transcript, challenge restriction and joint G/KDF/J query. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
noncomputable section
namespace VCB.QGame.Joint
open Finset

abbrev Address (M C : Type) := (M × Option C) ⊕ (Seed × C)
abbrev Space (M C Z : Type) := Address M C × Word × Z
abbrev View (C : Type) := C × Word × (C → Option Word)
variable {M C Z : Type}

def access (f : Address M C → Word) (v : Space M C Z) : Space M C Z :=
  (v.1,v.2.1 ^^^ f v.1,v.2.2)

theorem access_twice (f : Address M C → Word) :
    Function.Involutive (access (Z:=Z) f) := by
  intro v; simp [access,BitVec.xor_assoc]

def gate (f : Address M C → Word) : Space M C Z ≃ Space M C Z :=
  ⟨access f,access f,access_twice f,access_twice f⟩

def actual (s : Draw M C) := withPrivate s.t (s.j s.z)

def publicOracle (s : Draw M C) : Address M C → Word
  | .inl x => real s.r (actual s) x
  | .inr (z,c) => s.j z c

def privateRow (z : Seed) : Address M C → Bool
  | .inl _ => false
  | .inr (x,_) => decide (x=z)

variable [DecidableEq M] [DecidableEq C]

def row (m : M) : Address M C → Bool
  | .inl (x,_) => decide (x=m)
  | .inr _ => false

def observed (enc : M → Word → C) (dec : C → M) (s : Draw M C) : View C :=
  let p := bindTables enc dec s.r (actual s)
  let out := v5Encaps p () s.m
  (out.1, if s.bit then out.2 else s.fake, classicalDec p out.1)

def challenge (enc : M → Word → C) (s : Draw M C) := enc s.m s.coins

def visible (enc : M → Word → C) (s : Draw M C) : View C :=
  (challenge enc s, s.key, fun c => if c=challenge enc s then none else some (s.t c none))

def reference (enc : M → Word → C) (s : Draw M C) : Address M C → Word
  | .inl x => sim enc s.r (challenge enc s) s.t x
  | .inr (z,c) => s.j z c

def fault (enc : M → Word → C) (dec : C → M) (s : Draw M C) : Address M C → Bool
  | .inl (m,some c) =>
    decide (c ≠ challenge enc s ∧ image enc s.r m = c ∧ dec c ≠ m)
  | _ => false

def flagged (enc : M → Word → C) (dec : C → M) (s : Draw M C) (x : Address M C) :=
  row s.m x || fault enc dec s x || privateRow s.z x

def planted (s : Draw M C) := Function.update s.r s.m s.coins
def cells (enc : M → Word → C) (s : Draw M C) :=
  plant s.m (challenge enc s) (if s.bit then s.key else s.fake) s.t

def prepared (enc : M → Word → C) (dec : C → M) (s : Draw M C) :=
  relabel (image enc (planted s)) dec (challenge enc s) (cells enc s)

theorem shape (enc : M → Word → C) (dec : C → M) (s : Draw M C) :
    let u := coupled enc dec s
    u.bit = s.bit ∧ u.m = s.m ∧ u.r = planted s ∧
    u.fake = (if s.bit then s.fake else s.key) ∧
    u.j = Function.update s.j s.z (fun c => prepared enc dec s c none) ∧
    actual u = prepared enc dec s := by
  have aux (u : Draw M C) : actual (rejection u) = u.t := by
    funext c i
    cases i <;> simp only [actual,rejection,withPrivate,Function.update_self]
  simp only [coupled,aux]
  cases h : s.bit <;>
    simp [chooseKey,h,columns,keyAt,coinsAt,rejection,star,image,prepared,planted,cells,challenge]

theorem view_eq (enc : M → Word → C) (dec : C → M) (s : Draw M C) :
    observed enc dec (coupled enc dec s) = visible enc s := by
  obtain ⟨hb,hm,hr,hk,_,ht⟩ := shape enc dec s
  have e : image enc (planted s) s.m = challenge enc s := by
    simp [image,planted,challenge]
  have k : prepared enc dec s (challenge enc s) (some s.m) =
      if s.bit then s.key else s.fake := by simp [prepared,relabel,cells,plant]
  have priv (c : C) : cells enc s c none = s.t c none := by simp [cells,plant]
  unfold observed
  rw [hb,hm,hr,hk,ht]
  change (image enc (planted s) s.m,
    (if s.bit then prepared enc dec s (image enc (planted s) s.m) (some s.m)
      else if s.bit then s.fake else s.key),
    classicalDec (bindTables enc dec (planted s) (prepared enc dec s))
      (image enc (planted s) s.m)) = _
  rw [e,k,prepared,decaps_sim]
  cases s.bit <;> simp [visible,priv]

theorem oracle_eq (enc : M → Word → C) (dec : C → M) (s : Draw M C)
    (x : Address M C) (clean : flagged enc dec s x = false) :
    publicOracle (coupled enc dec s) x = reference enc s x := by
  obtain ⟨_,_,hr,_,hj,ht⟩ := shape enc dec s
  rcases x with ⟨m,_|c⟩|⟨z,c⟩
  · simp [flagged,row,fault,privateRow] at clean
    simp [publicOracle,reference,hr,real,sim,planted,clean]
  · simp only [flagged,row,privateRow,fault,Bool.or_eq_false_iff,decide_eq_false_iff_not] at clean
    have ne : m ≠ s.m := clean.1.1
    have same : image enc (planted s) m = image enc s.r m := by
      simp [image,planted,ne]
    have ok : ¬ (c ≠ challenge enc s ∧ image enc (planted s) m = c ∧ dec c ≠ m) := by
      rw [same]; exact clean.1.2
    simp only [publicOracle,reference,ht,real,sim,prepared,local_swap _ _ _ _ _ _ _ ok]
    simp [answer,same,cells,plant,ne]
  · simp [flagged,row,fault,privateRow] at clean
    simp [publicOracle,reference,hj,clean]

end VCB.QGame.Joint
end

#print axioms VCB.QGame.Joint.access_twice
#print axioms VCB.QGame.Joint.shape
#print axioms VCB.QGame.Joint.view_eq
#print axioms VCB.QGame.Joint.oracle_eq
