import V5Codec

/-! Explicit instantiation of sampling, the fixed SHA3 coin frame and the
API observed in the game. A finite prefix is sufficient on successful
matrix draws. The prefix length is public and checked during replay. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16384

namespace VCB.QGame.Joint.V5
open VCB.V5Wire

abbrev Hash := Bytes → Word

def derive (h : Hash) (label : String) (d : Word) :=
  h (XOF.tag ("VCB-KEM-1024/v0.4/H" ++ label) ++ bytes 32 d.toNat)

def keyHash (h : Hash) (pk : Public) :=
  h (XOF.tag "VCB-KEM-1024/v0.5/Hek" ++ packColumns pk.2.2 ++ bytes 32 pk.1.toNat)

def coinsFor (h : Hash) (ekHash m : Word) :=
  h (XOF.frame "VCB-KEM-1024/v0.4/G" (bytes 32 ekHash.toNat) (bytes 32 m.toNat))

def candidates : Bytes → List ℕ
  | a::b::c::rest =>
    (a.toNat + 256*(b.toNat%16)) :: (b.toNat/16 + 16*c.toNat) :: candidates rest
  | _ => []

def accepted (x : Stream) (rho : Word) (n : ℕ) (i j : Fin 4) :=
  (candidates (x ([1,65] ++ bytes 32 rho.toNat ++ [i.val.toUInt8,j.val.toUInt8]) n)).filter (· < 3329)

def sufficient (x : Stream) (rho : Word) (n : ℕ) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    decide (256 ≤ (accepted x rho n i j).length)

def takePoly (xs : List ℕ) : Poly := fun k => field (xs[k.val]?.getD 0)

theorem stable_prefix (xs ys : List ℕ) (h : 256 ≤ xs.length) :
    takePoly (xs ++ ys) = takePoly xs := by
  funext k
  simp only [takePoly, List.getElem?_append_left (show k.val < xs.length by omega)]

def matrixData (n : ℕ) (x : Stream) (rho : Word) :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    let xs := accepted x rho n i j
    Vector.ofFn (takePoly xs)

def fromPrefix (n : ℕ) (x : Stream) (rho : Word) : Mat :=
  readTable (matrixData n x rho)

variable {K Z : Type}

def scheme (d : K → Word) (o : K → Stream) (x : Stream) (h : Hash) (n : ℕ) : System K :=
  ⟨d,o,x,derive h "rho",derive h "sigma",fromPrefix n,levels,recover false⟩

def build (x : Stream) (h : Hash) (n : ℕ) (d : Word) : Public :=
  let rho := derive h "rho" d
  let data := matrixData n (sample x) rho
  let a := readTable data
  let t := makeKeys x (derive h "sigma" d) a
  (rho,a,readTable t)

def privateKey (x : Stream) (h : Hash) (d : Word) : Columns :=
  readTable (freezeTable (secrets x (derive h "sigma" d)))

theorem build_eq (d : K → Word) (o : K → Stream) (x : Stream) (h : Hash) (n : ℕ) (k : K) :
    build x h n (d k) = publicKey (scheme d o x h n) k x := by
  simp only [build, makeKeys_eq]
  rfl

theorem private_eq (x : Stream) (h : Hash) (d : Word) :
    privateKey x h d = secrets x (derive h "sigma" d) := by
  exact readTable_eq _

def api (x : Stream) (h : Hash) (pk : Public) (sk : Columns) : Interface.Program Unit Unit where
  enc _ := sealWire x pk
  dec _ := recover true sk
  coins _ := coinsFor h (keyHash h pk)
  valid := kdf x
  reject z := reject x z.toFin

def install (x : Stream) (h : Hash) (pk : Public) (s : Draw Word Wire) :=
  { setReject x (setValid x s) with r := coinsFor h (keyHash h pk) }

theorem api_coins (x : Stream) (h : Hash) (pk : Public) (s : Draw Word Wire) (m : Word) :
    publicOracle (install x h pk s) (.inl (m,none)) = coinsFor h (keyHash h pk) m := rfl

theorem api_view (d : K → Word) (o : K → Stream) (x : Stream) (h : Hash) (n : ℕ) (k : K)
    (s : Draw Word Wire) :
    let b := scheme d o x h n
    let pk := build x h n (d k)
    let p := api x h pk (privateKey x h (d k))
    let out := v5Encaps (Interface.model p) () s.m
    observed (enc b (fun _ => x) k) (dec b (fun _ => x) k) (install x h (publicKey b k x) s) =
      (out.1, if s.bit then out.2 else s.fake, fun c => if c = out.1 then none
        else some (Interface.maskedDecaps p () () ⟨s.z⟩ c)) := by
  dsimp only
  rw [build_eq d o x h n k,private_eq]
  have e := sealWire_eq (scheme d o x h n) x (publicKey (scheme d o x h n) k x) rfl
  have f : recover true = recover false := funext fun sk => funext (recover_eq sk)
  simp only [Interface.masked_equation, api, e, f]
  rfl

noncomputable section
variable [Fintype K] [Fintype Z]

def concrete (b : System K) (a : Player Z) (q : ℕ) (h : Hash) :=
  avg fun k =>
    let pk := publicKey b k b.fixed
    avg fun s => realWin (a pk) (enc b (fun _ => b.fixed) k) (dec b (fun _ => b.fixed) k)
      q (install b.fixed h pk s)

def coinCost (b : System K) (a : Player Z) (q : ℕ) (h : Hash) :=
  |concrete b a q h - fixed b a q|

variable [Nonempty K]

theorem concrete_bound (b : System K) (a : Player Z) (q : ℕ) (h : Hash) :
    |concrete b a q h - 1/2| ≤ coinCost b a q h + gameBound b a q :=
  (abs_sub_le _ (fixed b a q) _).trans (add_le_add le_rfl (challenge_first b a q))

theorem api_adaptive (d : K → Word) (o : K → Stream) (x : Stream) (h : Hash)
    (n : ℕ) (a : Player Z) (q pre : ℕ) {win : ℝ}
    (early : Early pre win (concrete (scheme d o x h n) a q h)) :
    let b := scheme d o x h n
    |win - 1/2| ≤ earlyLoss pre + (coinCost b a q h + gameBound b a q) := by
  let b := scheme d o x h n
  exact (abs_sub_le _ (concrete b a q h) _).trans (add_le_add early.loss (concrete_bound b a q h))

end
end VCB.QGame.Joint.V5
#print axioms VCB.QGame.Joint.V5.stable_prefix
#print axioms VCB.QGame.Joint.V5.build_eq
#print axioms VCB.QGame.Joint.V5.private_eq
#print axioms VCB.QGame.Joint.V5.api_coins
#print axioms VCB.QGame.Joint.V5.api_view
#print axioms VCB.QGame.Joint.V5.concrete_bound
#print axioms VCB.QGame.Joint.V5.api_adaptive
