import PKECompiler

/-! Independent AST certificates for the seven arithmetic functions. Only
the source spelling of a witness is checked. Python's parser is not run here. -/
set_option autoImplicit false
set_option maxRecDepth 5000
namespace VCB.Lift
variable {i j k w : Nat}

def spelling : {w : Nat} → Leaf w → String
  | _,.value => "value" | _,.bit => "bit"
  | _,.left | _,.a => "left" | _,.right | _,.b => "right"
  | _,.q => "Q" | _,.mu => "Q_BARRETT_MU" | _,.zero => "0u"
  | _,.quotient => "quotient" | _,.remainder => "remainder"

def prec : {w : Nat} → Expr w → Nat
  | _,.atom _ => 8
  | _,.un .shift _ => 3
  | _,.un _ _ => 7
  | _,.bin .lte _ _ | _,.bin .le _ _ => 7
  | _,.bin .band _ _ => 1
  | _,.bin .mul _ _ | _,.bin .wideMul _ _ => 5
  | _,.bin _ _ _ => 4

def bracket (p level : Nat) (s : String) :=
  if p < level then "(" ++ s ++ ")" else s

def prefixOp : {i j : Nat} → Unary i j → String → String
  | _,_,.widen,s => "(uint32_t)" ++ s
  | _,_,.wide,s => "(uint64_t)" ++ s
  | _,_,.narrow,s => "(uint32_t)(\n        " ++ s ++ "\n    )"
  | _,_,.short,s => "(uint16_t)" ++ s
  | _,_,.shift,s => "(" ++ s ++ ") >> 32"
  | _,_,.mask,s => "ct_mask(" ++ s ++ ")"
  | _,_,.once,s => "reduce_once_q(" ++ s ++ ")"

def unLevel : {i j : Nat} → Unary i j → Nat
  | _,_,.widen | _,_,.wide | _,_,.short => 7
  | _,_,_ => 0

def pairOp : {i j k : Nat} → Binary i j k → String → String → String
  | _,_,_,.add,x,y | _,_,_,.add16,x,y => x ++ " + " ++ y
  | _,_,_,.sub,x,y | _,_,_,.sub16,x,y => x ++ " - " ++ y
  | _,_,_,.mul,x,y | _,_,_,.wideMul,x,y => x ++ " * " ++ y
  | _,_,_,.band,x,y => x ++ " & " ++ y
  | _,_,_,.le,x,y => "(uint32_t)(" ++ x ++ " <= " ++ y ++ ")"
  | _,_,_,.lte,x,y => "ct_lte(" ++ x ++ ", " ++ y ++ ")"

def render : {w : Nat} → Expr w → String
  | _,.atom l => spelling l
  | _,.un op x => prefixOp op (bracket (prec x) (unLevel op) (render x))
  | _,.bin op x y =>
    let p := prec (.bin op x y)
    pairOp op (bracket (prec x) p (render x)) (bracket (prec y) (p+1) (render y))

def localName : Local → String
  | .quotient => "quotient" | .remainder => "remainder"

def lines : Body w → List String
  | .ret x => ["    return " ++ render x ++ ";"]
  | .bind r x t => ("    uint32_t " ++ localName r ++ " = " ++ render x ++ ";") :: lines t

def listing (signature : String) (b : Body w) :=
  (String.intercalate "\n" (signature :: "{" :: lines b ++ ["}"])).splitOn "\n"

def locate (pattern : List String) : List String → Bool
  | [] => false
  | x :: xs => if (x::xs).take pattern.length = pattern then true else locate pattern xs

theorem locate_sound (p src : List String) (ok : locate p src = true) :
    ∃ pre post, src = pre ++ p ++ post := by
  induction src with
  | nil => contradiction
  | cons x xs ih =>
    rw [locate] at ok
    split at ok
    · rename_i e
      refine ⟨[], (x::xs).drop p.length, ?_⟩
      exact (List.take_append_drop p.length (x::xs)).symm.trans
        (congrArg (· ++ (x::xs).drop p.length) e)
    · obtain ⟨pre,post,h⟩ := ih ok
      exact ⟨x::pre,post,by rw [h]; rfl⟩

def validate (src : List String) (sig : String) (b : Body w) :=
  if locate (listing sig b) src then some (lower b) else none

theorem validate_sound (src : List String) (sig : String) (b : Body w) (ops : List Ins)
    (ok : validate src sig b = some ops) (e : Env) :
    (∃ pre post, src = pre ++ listing sig b ++ post) ∧
      execute e [] ops = some (finalEnv e b,[(value e b).toNat]) := by
  rw [validate] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨locate_sound _ _ h,exact_result _ _⟩
  · contradiction

open Expr
def cmp : Body 32 := .ret (bin .le (atom .left) (atom .right))
def mask : Body 32 := .ret (bin .sub (atom .zero) (atom .bit))
def reduce : Body 32 := .ret (bin .sub (atom .value)
  (bin .band (atom .q) (un .mask (bin .lte (atom .q) (atom .value)))))
def splitDiv (b : Body w) : Body w :=
  .bind .quotient (un .narrow (un .shift (bin .wideMul (un .wide (atom .value)) (atom .mu))))
    (.bind .remainder (bin .sub (atom .value) (bin .mul (atom .quotient) (atom .q))) b)
def modQ : Body 16 := splitDiv (.ret (un .short (un .once (atom .remainder))))
def divQ : Body 32 := splitDiv (.ret (bin .add (atom .quotient)
  (bin .lte (atom .q) (atom .remainder))))
def add : Body 16 := .ret (un .short (un .once (bin .add16 (un .widen (atom .a)) (atom .b))))
def sub : Body 16 := .ret (un .short (un .once
  (bin .sub16 (bin .add (un .widen (atom .a)) (atom .q)) (atom .b))))

theorem helpers (e : Env) :
    value e cmp = c_ct_lte e.left e.right ∧ value e mask = c_ct_mask e.bit ∧
    value e reduce = c_reduce_once_q e.value := ⟨rfl,rfl,rfl⟩

def result (e : Env) (ops : List Ins) := (execute e [] ops).map Prod.snd

theorem result_eq (e : Env) (b : Body w) : result e (lower b) = some [(value e b).toNat] := by
  rw [result,exact_result]; rfl

def checked (src sig : String) (b : Body w) : Bool :=
  let unit := src.replace "\r\n" "\n"
  let code := listing sig b
  (unit.splitOn ("\n" ++ String.intercalate "\n" code ++ "\n")).length == 2 &&
    (validate (unit.splitOn "\n") sig b).isSome

def verifyC (src : String) :=
  checked src "static uint32_t ct_lte(uint32_t left, uint32_t right)" cmp &&
  checked src "static uint32_t ct_mask(uint32_t bit)" mask &&
  checked src "static uint32_t reduce_once_q(uint32_t value)" reduce &&
  checked src "static uint16_t reduce_q(uint32_t value)" modQ &&
  checked src "static uint32_t quotient_q(uint32_t value)" divQ &&
  checked src "static uint16_t modular_add(uint16_t left, uint16_t right)" add &&
  checked src "static uint16_t modular_subtract(uint16_t left, uint16_t right)" sub &&
  ((src.replace "\r\n" "\n").splitOn "\n#define Q 3329u\n").length > 1 &&
  ((src.replace "\r\n" "\n").splitOn "\n#define Q_BARRETT_MU 1290167u\n").length > 1

private def native := include_str "../src/vcb_kem/_pke_native.c"
#guard verifyC native

end VCB.Lift

#print axioms VCB.Lift.locate_sound
#print axioms VCB.Lift.validate_sound
#print axioms VCB.Lift.helpers


