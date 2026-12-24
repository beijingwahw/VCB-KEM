import V5ConcreteClosure

/-! Two-sided byte codecs. A successful parse certifies the exact consumed
prefix and every remaining byte. In particular, parsing a serialized key
does not assume a pre-existing matrix or a caller-supplied decoding law. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

variable {A B : Type}

structure Codec (A : Type) where
  put : A → Bytes
  get : Bytes → Option (A × Bytes)
  width : ℕ
  size : ∀ a, (put a).length = width
  consume : ∀ a xs, get (put a ++ xs) = some (a,xs)
  exactBytes : ∀ xs a ys, get xs = some (a,ys) → xs = put a ++ ys

def exactRead (c : Codec A) (xs : Bytes) : Option A := do
  let (a,rest) ← c.get xs
  if rest.isEmpty then some a else none

theorem exact_read (c : Codec A) (xs : Bytes) (a : A) :
    exactRead c xs = some a ↔ xs = c.put a := by
  constructor
  · intro h
    cases e : c.get xs with
    | none => simp [exactRead,e] at h
    | some v =>
      rcases v with ⟨b,_|⟨x,ys⟩⟩
      · simp [exactRead,e] at h
        subst b
        simpa using c.exactBytes _ _ _ e
      · simp [exactRead,e] at h
  · rintro rfl
    have h := c.consume a []
    rw [List.append_nil] at h
    simp [exactRead,h]

theorem wrong_length (c : Codec A) (xs : Bytes) (h : xs.length ≠ c.width) :
    exactRead c xs = none := by
  cases he : exactRead c xs with
  | none => rfl
  | some a => exact False.elim (h (by rw [(exact_read ..).mp he,c.size]))

def prod (c : Codec A) (d : Codec B) : Codec (A × B) where
  put a := c.put a.1 ++ d.put a.2
  get xs := do
    let (a,ys) ← c.get xs
    let (b,zs) ← d.get ys
    return ((a,b),zs)
  width := c.width + d.width
  size a := by rw [List.length_append,c.size,d.size]
  consume a xs := by simp [List.append_assoc,c.consume,d.consume]
  exactBytes xs ab zs h := by
    cases e : c.get xs with
    | none => simp [e] at h
    | some v =>
      obtain ⟨a,ys⟩ := v
      cases f : d.get ys with
      | none => simp [e,f] at h
      | some v =>
        obtain ⟨b,ws⟩ := v
        simp [e,f] at h
        rcases h with ⟨rfl,rfl⟩
        rw [c.exactBytes _ _ _ e, d.exactBytes _ _ _ f,List.append_assoc]

def via (c : Codec A) (f : A ≃ B) : Codec B where
  put b := c.put (f.symm b)
  get xs := (c.get xs).map fun v => (f v.1,v.2)
  width := c.width
  size b := c.size _
  consume b xs := by simp [c.consume]
  exactBytes xs b ys h := by
    obtain ⟨⟨a,rest⟩,e,q⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at q
    rcases q with ⟨rfl,rfl⟩
    simpa using c.exactBytes _ _ _ e

def prepend (n : ℕ) : (A × (Fin n → A)) ≃ (Fin (n+1) → A) where
  toFun v := Fin.cons v.1 v.2
  invFun f := (f 0, Fin.tail f)
  left_inv v := by
    apply Prod.ext
    · rfl
    · funext i; rfl
  right_inv f := Fin.cons_self_tail f

def series (c : Codec A) : (n : ℕ) → Codec (Fin n → A)
  | 0 => {
    put := fun _ => []
    get := fun xs => some (Fin.elim0,xs)
    width := 0
    size := fun _ => rfl
    consume := by intro a xs; rw [Subsingleton.elim a (Fin.elim0 : Fin 0 → A)]; rfl
    exactBytes := by intro xs a ys h; exact (Prod.mk.inj (Option.some.inj h)).2 }
  | n+1 => via (prod c (series c n)) (prepend n)

theorem series_write (c : Codec A) (n : ℕ) (f : Fin n → A) :
    (series c n).put f = (List.finRange n).flatMap fun i => c.put (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change c.put (f 0) ++ (series c n).put (Fin.tail f) = _
    rw [ih,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    rfl

theorem series_width (c : Codec A) (n : ℕ) :
    (series c n).width = c.width * n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    change c.width + (series c n).width = _
    rw [ih,Nat.mul_succ,Nat.add_comm]

theorem bytes_succ (n x : ℕ) :
    bytes (n+1) x = x.toUInt8 :: bytes n (x/256) := by
  rw [bytes,List.ofFn_succ]
  simp only [bytes,Fin.val_zero,Fin.val_succ,pow_zero,Nat.div_one,
    Nat.div_div_eq_div_mul,pow_succ']

theorem nat_cons (x : UInt8) (xs : Bytes) :
    asNat (x :: xs) = x.toNat + 256 * asNat xs := by
  simp only [asNat,List.foldr_cons]

theorem uint_mod (x : ℕ) : x.toUInt8.toNat = x % 256 := rfl

theorem read_write_nat (n x : ℕ) (hx : x < 256^n) : asNat (bytes n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    have h : x = 0 := by omega
    subst x; rfl
  | succ n ih =>
    rw [bytes_succ,nat_cons,uint_mod,ih (x/256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rwa [pow_succ] at hx))]
    exact Nat.mod_add_div _ _

theorem write_read_nat (xs : Bytes) : bytes xs.length (asNat xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := x.toNat_lt
    rw [List.length_cons,bytes_succ,nat_cons,
      show (x.toNat + 256 * asNat xs) / 256 = asNat xs by omega,ih]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [uint_mod]
    omega

theorem nat_fits (xs : Bytes) : asNat xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := x.toNat_lt
    rw [List.length_cons,pow_succ,nat_cons]
    omega

def octets (n : ℕ) : Codec (BitVec (8*n)) where
  put x := bytes n x.toNat
  get xs := if n ≤ xs.length then some (BitVec.ofNat (8*n) (asNat (xs.take n)),xs.drop n)
    else none
  width := n
  size x := List.length_ofFn
  consume x xs := by
    have h : (bytes n x.toNat).length = n := List.length_ofFn
    have hx : x.toNat < 256^n := by rw [show 256^n = 2^(8*n) by rw [pow_mul]; rfl]; exact x.isLt
    have t := List.take_left (l₁:=bytes n x.toNat) (l₂:=xs)
    have d := List.drop_left (l₁:=bytes n x.toNat) (l₂:=xs)
    rw [h] at t d
    simp [h,t,d,read_write_nat n _ hx]
  exactBytes xs a ys h := by
    split at h
    · rename_i le
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have eq : (xs.take n).length = n := by simp [le]
      have bound : asNat (xs.take n) < 2^(8*n) := by
        have b := nat_fits (xs.take n)
        rw [eq] at b
        rw [pow_mul]; exact b
      have rt := write_read_nat (xs.take n)
      rw [eq] at rt
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,rt,List.take_append_drop]
    · contradiction

theorem octets_exact (n : ℕ) (xs : Bytes) :
    exactRead (octets n) xs =
      if xs.length = n then some (BitVec.ofNat (8*n) (asNat xs)) else none := by
  split
  · rename_i e
    apply (exact_read ..).mpr
    have b := nat_fits xs
    have r := write_read_nat xs
    rw [e] at b r
    change xs = bytes n _
    rw [BitVec.toNat_ofNat,pow_mul,show 2^8 = (256:ℕ) by decide,Nat.mod_eq_of_lt b,r]
  · rename_i e
    exact wrong_length _ _ e

def pairBytes (v : R × R) : Bytes :=
  let t := pkePack12 v.1 v.2
  [t.1.val.toUInt8,t.2.1.val.toUInt8,t.2.2.val.toUInt8]

def getPair : Bytes → Option ((R × R) × Bytes)
  | a::b::c::xs =>
    if h : low12 a b < 3329 ∧ high12 b c < 3329 then
      some ((⟨_,h.1⟩,⟨_,h.2⟩),xs)
    else none
  | _ => none

theorem pair_consume (v : R × R) (xs : Bytes) :
    getPair (pairBytes v ++ xs) = some (v,xs) := by
  have h := pkeUnpack12Raw_pack12 v.1 v.2
  have e (i : Fin 256) : i.val.toUInt8.toNat = i.val := (uint_mod _).trans (Nat.mod_eq_of_lt i.isLt)
  simp only [pkeUnpack12Raw,Prod.mk.injEq] at h
  have lo (a b : UInt8) := (split12 a b 0).1
  have hi (b c : UInt8) := (split12 0 b c).2
  simp only [pairBytes,List.cons_append,List.nil_append,getPair,lo,hi,e,
    Nat.mul_comm 256,Nat.mul_comm 16,h.1,h.2]
  simp [v.1.isLt,v.2.isLt]

theorem pair_exact (xs : Bytes) (v : R × R) (ys : Bytes)
    (h : getPair xs = some (v,ys)) : xs = pairBytes v ++ ys := by
  match xs with
  | [] | [_] | [_,_] => simp [getPair] at h
  | a::b::c::zs =>
    rw [getPair] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have ha := a.toNat_lt
      have hb := b.toNat_lt
      have hc := c.toNat_lt
      simp only [pairBytes,pkePack12,(split12 a b c).1,(split12 a b c).2,List.cons_append,List.nil_append,
        List.cons.injEq,and_true]
      refine ⟨?_,?_,?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [uint_mod] <;> omega
    · contradiction

def pair : Codec (R × R) := ⟨pairBytes,getPair,3,fun _ => rfl,pair_consume,pair_exact⟩

def joinPairs : (Fin 128 → R × R) ≃ Poly where
  toFun f i :=
    let p := f ⟨i.val/2,by omega⟩
    if i.val%2 = 0 then p.1 else p.2
  invFun p i := (p ⟨2*i.val,by omega⟩, p ⟨2*i.val+1,by omega⟩)
  left_inv f := by
    funext i
    simp only [show 2*i.val%2 = 0 by omega,show (2*i.val+1)%2 = 1 by omega,if_true,
      Nat.one_ne_zero,if_false,show 2*i.val/2 = i.val by omega,show (2*i.val+1)/2 = i.val by omega]
  right_inv p := by
    funext i
    simp only
    split <;> congr 1 <;> apply Fin.ext <;> simp only <;> omega

/-- Cache the parse in reverse order during recursion. Lookup indexing
restores wire order without traversing a chain of function closures. -/
def batch (c : Codec A) : (n : ℕ) → Bytes → Option (Vector A n × Bytes)
  | 0,xs => some (#v[],xs)
  | n+1,xs => do
    let (a,ys) ← c.get xs
    let (v,zs) ← batch c n ys
    return (v.push a,zs)

def indexed {n : ℕ} (v : Vector A n) (i : Fin n) := v[n-1-i.val]'(by omega)

theorem indexed_push {n : ℕ} (v : Vector A n) (a : A) :
    indexed (v.push a) = Fin.cons a (indexed v) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [indexed]
  | succ i =>
    rw [Fin.cons_succ]
    simp only [indexed,Fin.val_succ,Nat.add_sub_cancel]
    rw [Vector.getElem_push_lt (by omega : n-(i.val+1)<n)]
    congr 1
    omega

def lookupMany (c : Codec A) (n : ℕ) (xs : Bytes) :=
  (batch c n xs).map fun v => (indexed v.1,v.2)

theorem batch_eq (c : Codec A) (n : ℕ) (xs : Bytes) :
    lookupMany c n xs = (series c n).get xs := by
  unfold lookupMany
  induction n generalizing xs with
  | zero =>
    simp only [batch,Option.map_some,series,Option.some.injEq,Prod.mk.injEq,and_true]
    exact Subsingleton.elim ..
  | succ n ih =>
    simp only [batch,series,via,prod,Option.bind_eq_bind]
    cases h : c.get xs with
    | none => rfl
    | some v =>
      rcases v with ⟨a,ys⟩
      simp only [Option.bind_some,← ih]
      cases t : batch c n ys with
      | none => rfl
      | some v =>
        rcases v with ⟨w,zs⟩
        simp only [Option.map_some,Option.bind_some,Option.pure_def,indexed_push]
        rfl

def buffered (c : Codec A) (n : ℕ) : Codec (Fin n → A) where
  put := (series c n).put
  get := lookupMany c n
  width := (series c n).width
  size := (series c n).size
  consume a xs := by rw [batch_eq]; exact (series c n).consume a xs
  exactBytes xs a ys h := (series c n).exactBytes xs a ys (by rw [← batch_eq]; exact h)

def polynomial : Codec Poly := via (buffered pair 128) joinPairs
def columns : Codec Columns := buffered (buffered polynomial 4) 84

theorem columns_write (t : Columns) : columns.put t = packColumns t := by
  simp only [columns,buffered,series_write,polynomial,via]
  rfl

theorem columns_width : columns.width = 129024 := by
  simp only [columns,buffered,series_width,polynomial,via]
  rfl

theorem columns_read (xs : Bytes) (t : Columns) :
    exactRead columns xs = some t ↔ xs = packColumns t := by
  rw [exact_read,columns_write]

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.exact_read
#print axioms VCB.QGame.Joint.V5.Loop.Binary.wrong_length
#print axioms VCB.QGame.Joint.V5.Loop.Binary.series_write
#print axioms VCB.QGame.Joint.V5.Loop.Binary.series_width
#print axioms VCB.QGame.Joint.V5.Loop.Binary.bytes_succ
#print axioms VCB.QGame.Joint.V5.Loop.Binary.nat_cons
#print axioms VCB.QGame.Joint.V5.Loop.Binary.uint_mod
#print axioms VCB.QGame.Joint.V5.Loop.Binary.read_write_nat
#print axioms VCB.QGame.Joint.V5.Loop.Binary.write_read_nat
#print axioms VCB.QGame.Joint.V5.Loop.Binary.nat_fits
#print axioms VCB.QGame.Joint.V5.Loop.Binary.octets_exact
#print axioms VCB.QGame.Joint.V5.Loop.Binary.pair_consume
#print axioms VCB.QGame.Joint.V5.Loop.Binary.pair_exact
#print axioms VCB.QGame.Joint.V5.Loop.Binary.indexed_push
#print axioms VCB.QGame.Joint.V5.Loop.Binary.batch_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.columns_write
#print axioms VCB.QGame.Joint.V5.Loop.Binary.columns_width
#print axioms VCB.QGame.Joint.V5.Loop.Binary.columns_read
