import PKE

/-! Translation validation for a typed fragment of unsigned straight-line
arithmetic. The source tree is a witness. Only an exact rendering is accepted.
Each expression compiles to a sequence of stack instructions. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace VCB.Lift
abbrev U := BitVec 32
abbrev H := BitVec 16

structure Env where
  value : U := 0
  left : U := 0
  right : U := 0
  a : H := 0
  b : H := 0
  bit : U := 0
  quotient : U := 0
  remainder : U := 0

inductive Leaf : Nat → Type
  | left : Leaf 32 | right : Leaf 32 | value : Leaf 32 | bit : Leaf 32
  | a : Leaf 16 | b : Leaf 16 | q : Leaf 32 | mu : Leaf 32 | zero : Leaf 32
  | quotient : Leaf 32 | remainder : Leaf 32

def read (e : Env) : {w : Nat} → Leaf w → BitVec w
  | _,.left => e.left | _,.right => e.right | _,.value => e.value | _,.bit => e.bit
  | _,.a => e.a | _,.b => e.b | _,.q => 3329 | _,.mu => 1290167 | _,.zero => 0
  | _,.quotient => e.quotient | _,.remainder => e.remainder

inductive Unary : Nat → Nat → Type
  | widen : Unary 16 32 | wide : Unary 32 64
  | narrow : Unary 64 32 | short : Unary 32 16 | shift : Unary 64 64
  | mask : Unary 32 32 | once : Unary 32 32

def unary : {i j : Nat} → Unary i j → BitVec i → BitVec j
  | _,_,.widen,x => x.setWidth 32
  | _,_,.wide,x => x.setWidth 64
  | _,_,.narrow,x => x.setWidth 32
  | _,_,.short,x => x.setWidth 16
  | _,_,.shift,x => x >>> 32
  | _,_,.mask,x => c_ct_mask x
  | _,_,.once,x => c_reduce_once_q x

inductive Binary : Nat → Nat → Nat → Type
  | add : Binary 32 32 32 | sub : Binary 32 32 32
  | add16 : Binary 32 16 32 | sub16 : Binary 32 16 32
  | mul : Binary 32 32 32 | wideMul : Binary 64 32 64
  | band : Binary 32 32 32 | le : Binary 32 32 32 | lte : Binary 32 32 32

def binary : {i j k : Nat} → Binary i j k → BitVec i → BitVec j → BitVec k
  | _,_,_,.add,x,y => x+y | _,_,_,.sub,x,y => x-y
  | _,_,_,.add16,x,y => x+y.setWidth 32 | _,_,_,.sub16,x,y => x-y.setWidth 32
  | _,_,_,.mul,x,y => x*y | _,_,_,.wideMul,x,y => x*y.setWidth 64
  | _,_,_,.band,x,y => x &&& y
  | _,_,_,.le,x,y => if x ≤ y then 1 else 0
  | _,_,_,.lte,x,y => c_ct_lte x y

inductive Expr : Nat → Type
  | atom {i} : Leaf i → Expr i
  | un {i j} : Unary i j → Expr i → Expr j
  | bin {i j k} : Binary i j k → Expr i → Expr j → Expr k

def eval (e : Env) : {w : Nat} → Expr w → BitVec w
  | _,.atom l => read e l
  | _,.un op a => unary op (eval e a)
  | _,.bin op a b => binary op (eval e a) (eval e b)

inductive Local where | quotient | remainder
def assign (e : Env) (r : Local) (v : U) :=
  match r with
  | .quotient => {e with quotient := v}
  | .remainder => {e with remainder := v}

inductive Body (w : Nat) where
  | ret : Expr w → Body w
  | bind : Local → Expr 32 → Body w → Body w

variable {w : Nat}
def value (e : Env) : Body w → BitVec w
  | .ret x => eval e x
  | .bind r x t => value (assign e r (eval e x)) t

inductive Ins where
  | push {w} : Leaf w → Ins
  | one {i j} : Unary i j → Ins
  | two {i j k} : Binary i j k → Ins
  | store : Local → Ins

def emit : {w : Nat} → Expr w → List Ins
  | _,.atom l => [.push l]
  | _,.un op a => emit a ++ [.one op]
  | _,.bin op a b => emit a ++ emit b ++ [.two op]

def lower : Body w → List Ins
  | .ret x => emit x
  | .bind r x t => emit x ++ .store r :: lower t

abbrev Stack := List Nat

def execute (e : Env) (s : Stack) : List Ins → Option (Env × Stack)
  | [] => some (e,s)
  | .push l :: t => execute e ((read e l).toNat :: s) t
  | .one op :: t => match s with
    | x :: xs => execute e ((unary op (BitVec.ofNat _ x)).toNat :: xs) t
    | [] => none
  | .two op :: t => match s with
    | y :: x :: xs =>
        execute e ((binary op (BitVec.ofNat _ x) (BitVec.ofNat _ y)).toNat :: xs) t
    | _ => none
  | .store r :: t => match s with
    | x :: xs => execute (assign e r (BitVec.ofNat 32 x)) xs t
    | [] => none

theorem width_id {n} (x : BitVec n) : x.setWidth n = x := by simp

theorem emit_correct (e : Env) (x : Expr w) (s : Stack) (t : List Ins) :
    execute e s (emit x ++ t) = execute e ((eval e x).toNat :: s) t := by
  induction x generalizing s t with
  | atom => rfl
  | un op a ih =>
    simp only [emit,List.append_assoc,ih,List.singleton_append,execute,BitVec.ofNat_toNat,width_id,eval]
  | bin op a b ha hb =>
    simp only [emit,List.append_assoc,ha,hb,List.singleton_append,execute,BitVec.ofNat_toNat,width_id,eval]

def finalEnv (e : Env) : Body w → Env
  | .ret _ => e
  | .bind r x t => finalEnv (assign e r (eval e x)) t

theorem lower_correct (e : Env) (b : Body w) (s : Stack) (t : List Ins) :
    execute e s (lower b ++ t) =
      execute (finalEnv e b) ((value e b).toNat :: s) t := by
  induction b generalizing e with
  | ret x => exact emit_correct _ _ _ _
  | bind r x b ih =>
    simp only [lower,List.append_assoc,emit_correct,List.cons_append,execute,
      BitVec.ofNat_toNat,width_id,ih,finalEnv,value]

theorem exact_result (e : Env) (b : Body w) :
    execute e [] (lower b) = some (finalEnv e b,[(value e b).toNat]) := by
  simpa only [List.append_nil,execute] using lower_correct e b [] []

end VCB.Lift

#print axioms VCB.Lift.emit_correct
#print axioms VCB.Lift.lower_correct
#print axioms VCB.Lift.exact_result
