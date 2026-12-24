import QROMState

/-! Fixed-key v0.5 table experiment. Quantum G/KDF access, classical
challenge-excluding decapsulation, and a single programmed message row. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace VCB.QGame

abbrev Word := BitVec 256
variable {M C Z : Type} [DecidableEq M] [DecidableEq C]

abbrev Basis (M C Z : Type) := (M × Option C) × Word × Z

def bindTables (enc : M → Word → C) (dec : C → M) (r : M → Word)
    (T : Table M C Word) : PKEModel Unit Unit M Word C Word Unit where
  enc _ := enc
  dec _ := dec
  coins _ := r
  valid m c := T c (some m)
  reject _ c := T c none

def image (enc : M → Word → C) (r : M → Word) := fun m => enc m (r m)

def real (r : M → Word) (T : Table M C Word) : M × Option C → Word
  | (m,none) => r m
  | (m,some c) => T c (some m)

def sim (enc : M → Word → C) (r : M → Word) (star : C) (T : Table M C Word) :
    M × Option C → Word
  | (m,none) => r m
  | (m,some c) => answer (image enc r) star T m c

def xorAt (a : M × Option C → Word) (v : Basis M C Z) : Basis M C Z :=
  (v.1,v.2.1 ^^^ a v.1,v.2.2)

omit [DecidableEq M] [DecidableEq C] in
theorem xor_twice (a : M × Option C → Word) :
    Function.Involutive (xorAt (Z:=Z) a) := by
  intro v
  simp [xorAt,BitVec.xor_assoc]

def query (a : M × Option C → Word) : Basis M C Z ≃ Basis M C Z :=
  ⟨xorAt a,xorAt a,xor_twice a,xor_twice a⟩

omit [DecidableEq M] in
theorem decaps_eq (enc : M → Word → C) (dec : C → M) (r : M → Word)
    (T : Table M C Word) (c : C) :
    v5Decaps (bindTables enc dec r T) () () () c = realDec (image enc r) dec T c := rfl

def classicalDec (p : PKEModel Unit Unit M Word C Word Unit) (star c : C) :=
  if c=star then none else some (v5Decaps p () () () c)

theorem decaps_sim (enc : M → Word → C) (dec : C → M) (r : M → Word)
    (T : Table M C Word) (star : C) :
    classicalDec (bindTables enc dec r (relabel (image enc r) dec star T)) star =
      fun c => if c=star then none else some (T c none) := by
  funext c
  unfold classicalDec
  by_cases h : c=star
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,decaps_eq,dec_swap _ _ _ _ _ h]

theorem real_sim (enc : M → Word → C) (dec : C → M) (r : M → Word)
    (T : Table M C Word) (m : M) (good : Function.LeftInverse dec (image enc r)) :
    let star := image enc r m
    let U := relabel (image enc r) dec star T
    query (Z:=Z) (real r U) = query (sim enc r star T) ∧
    v5Encaps (bindTables enc dec r U) () m = (star,T star (some m)) ∧
    classicalDec (bindTables enc dec r U) star =
      fun c => if c=star then none else some (T c none) := by
  intro star U
  have e : real r U = sim enc r star T := by
    funext x
    rcases x with ⟨i,_|c⟩
    · rfl
    · exact public_swap _ _ _ _ good i c
  refine ⟨congrArg query e,?_,decaps_sim _ _ _ _ _⟩
  change (star,U star (some m)) = _
  rw [show U star (some m) = T star (some m) by simp [U,relabel]]

def plant (target : M) (star : C) (key : Word) (T : Table M C Word) : Table M C Word :=
  fun c j => if c = star ∧ j = some target then key else T c j

def marked (target : M) (v : Basis M C Z) := decide (v.1.1 = target)

theorem unchanged (enc : M → Word → C) (r : M → Word) (star : C)
    (T : Table M C Word) (target : M) (coins key : Word) (v : Basis M C Z) :
    let a := query (Z:=Z) (sim enc (Function.update r target coins) star (plant target star key T))
    let b := query (Z:=Z) (sim enc r star T)
    marked target (a v) = true ∧ marked target (b v) = true ∨ a v = b v := by
  intro a b
  by_cases e : v.1.1=target
  · left
    exact ⟨decide_eq_true e,decide_eq_true e⟩
  · right
    have h : sim enc (Function.update r target coins) star (plant target star key T) v.1 =
        sim enc r star T v.1 := by
      rcases v with ⟨⟨m,_|c⟩,y,z⟩ <;> change m ≠ target at e <;>
        simp [sim,answer,image,plant,e,Function.update_of_ne]
    change xorAt _ v = xorAt _ v
    unfold xorAt
    rw [h]

theorem planted_bound [Fintype (Basis M C Z)] (enc : M → Word → C) (r : M → Word)
    (T : Table M C Word) (target : M) (coins key : Word) (x : Ket (Basis M C Z))
    (hx : ‖x‖=1) (g : ℕ → Gate (Basis M C Z)) (win : Basis M C Z → Bool) (q : ℕ) :
    let star := enc target coins
    let a := query (Z:=Z) (sim enc (Function.update r target coins) star (plant target star key T))
    let b := query (Z:=Z) (sim enc r star T)
    |mass (project win (walk x g a q)) - mass (project win (walk x g b q))| ≤
      2 * √(q : ℝ) * √(cost (marked target) (walk x g b) q) :=
  game_bound _ _ _ _ (unchanged enc r _ T target coins key) x hx g q

/-- One row needs only its own decryption equality. Other rows may fail or collide. -/
theorem local_swap (enc : M → Word → C) (dec : C → M) (r : M → Word)
    (T : Table M C Word) (star : C) (m : M) (c : C)
    (okRow : ¬ (c ≠ star ∧ image enc r m = c ∧ dec c ≠ m)) :
    relabel (image enc r) dec star T c (some m) = answer (image enc r) star T m c := by
  by_cases h : image enc r m = c
  · subst c
    by_cases e : image enc r m = star
    · simp [relabel,answer,e]
    · have good : dec (image enc r m) = m := by
        by_contra hne
        exact okRow ⟨e,rfl,hne⟩
      simp [relabel,answer,e,good]
  · simp only [answer,h,and_false,if_false]
    unfold relabel
    split
    · next ok =>
        have ne : m ≠ dec c := fun he => h ((congrArg (image enc r) he).trans ok.2)
        rw [Equiv.swap_apply_of_ne_of_ne (x := some m) (a := none)
          (b := some (dec c)) (by simp) (by simp [ne])]
    · rfl

def failedKDF (enc : M → Word → C) (dec : C → M) (r : M → Word)
    (star : C) (v : Basis M C Z) : Bool :=
  match v.1.2 with
  | none => false
  | some c => decide (c ≠ star ∧ image enc r v.1.1 = c ∧ dec c ≠ v.1.1)

theorem imperfect_bound [Fintype (Basis M C Z)] (enc : M → Word → C) (dec : C → M)
    (r : M → Word) (T : Table M C Word) (star : C) (x : Ket (Basis M C Z)) (hx : ‖x‖=1)
    (g : ℕ → Gate (Basis M C Z)) (win : Basis M C Z → Bool) (q : ℕ) :
    let a := query (Z:=Z) (real r (relabel (image enc r) dec star T))
    let b := query (Z:=Z) (sim enc r star T)
    |mass (project win (walk x g a q)) - mass (project win (walk x g b q))| ≤
      2 * √(q : ℝ) * √(cost (failedKDF enc dec r star) (walk x g b) q) := by
  intro a b
  refine game_bound a b _ _ ?_ x hx g q
  rintro ⟨⟨m,_|c⟩,y,z⟩
  · exact Or.inr rfl
  by_cases bad : c ≠ star ∧ image enc r m = c ∧ dec c ≠ m
  · exact Or.inl ⟨decide_eq_true bad,decide_eq_true bad⟩
  right
  have same := local_swap enc dec r T star m c bad
  change ((m,some c), y ^^^ relabel (image enc r) dec star T c (some m),z) =
    ((m,some c), y ^^^ answer (image enc r) star T m c,z)
  rw [same]

end VCB.QGame
end

#print axioms VCB.QGame.xor_twice
#print axioms VCB.QGame.decaps_eq
#print axioms VCB.QGame.decaps_sim
#print axioms VCB.QGame.real_sim
#print axioms VCB.QGame.planted_bound
#print axioms VCB.QGame.local_swap
#print axioms VCB.QGame.imperfect_bound
