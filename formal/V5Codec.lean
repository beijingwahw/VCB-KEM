import BCH
import V5Hybrids

/-! Executable code for the two 128-bit blocks. Buffer evaluation uses
the same scheduled arithmetic as the per-kernel execution traces. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16384
namespace VCB.QGame.Joint.V5
open VCB.V5Wire Finset

@[inline] def store {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let data := Vector.ofFn f
  fun i => data.get i

theorem store_eq {n : ℕ} {α : Type} (f : Fin n → α) : store f = f := by
  funext i
  exact Vector.getElem_ofFn (f := f) i.isLt

def runNTT (d : Bool) (p : Poly) : Vector R 256 :=
  let v := (pkeSchedule d).foldl pkeWritePair (Vector.ofFn p)
  if d then Vector.ofFn (pkeScale pkeCMul v.get) else v

theorem runNTT_eq (d : Bool) (p : Poly) : (runNTT d p).get = NTT.buffered d p := by
  cases d
  · rfl
  · exact store_eq _

def productBuffer (p q : Poly) : Vector R 256 :=
  runNTT true (NTT.storedBase (runNTT false p).get (runNTT false q).get)

def dotData (u v : Vec) : Vector R 256 :=
  let terms := Vector.ofFn fun i => productBuffer (u i) (v i)
  Vector.ofFn (∑ i, (terms.get i).get)

@[inline] def bufferedDot (u v : Vec) : Poly := (dotData u v).get

theorem bufferedDot_eq (u v : Vec) : bufferedDot u v = dot u v := by
  have h {n : ℕ} {α : Type} (f : Fin n → α) : (Vector.ofFn f).get = f := store_eq f
  simp only [bufferedDot, dotData, h, productBuffer, runNTT_eq, dot_buffers]

theorem readArray {n : ℕ} {α : Type} (f : Fin n → α) : (Vector.ofFn f).get = f := store_eq f

def readTable {n : ℕ} (a : Vector (Vector (Vector R 256) 4) n) : Fin n → Vec :=
  fun i j => ((a.get i).get j).get

def freezeTable {n : ℕ} (a : Fin n → Vec) :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn (a i j)

theorem readTable_eq {n : ℕ} (a : Fin n → Vec) : readTable (freezeTable a) = a := by
  unfold readTable freezeTable
  simp only [readArray]

def noisyDot (u v : Vec) (e : Poly) : Vector R 256 :=
  let y := dotData u v
  Vector.ofFn (y.get + e)

theorem noisyDot_eq (u v : Vec) (e : Poly) : (noisyDot u v e).get = dot u v + e := by
  simp only [noisyDot, readArray]
  exact congrArg (· + e) (bufferedDot_eq u v)

def makeKeys (x : Stream) (sigma : Word) (a : Mat) :=
  Vector.ofFn fun i : Fin 84 =>
    let sk := Vector.ofFn (secrets x sigma i)
    Vector.ofFn fun j : Fin 4 => noisyDot (a j) sk.get (poly x sigma "e" i.val j.val)

theorem makeKeys_eq (x : Stream) (sigma : Word) (a : Mat) :
    readTable (makeKeys x sigma a) = keyColumns x sigma a := by
  unfold readTable makeKeys keyColumns
  simp only [readArray, noisyDot_eq]

def makeRows (x : Stream) (coins : Word) (a : Mat) (t : Columns) : Rows :=
  let r := Vector.ofFn fun i : Fin 4 => poly x coins "r" 0 i.val
  let u := Vector.ofFn fun i : Fin 4 => noisyDot (fun j => a j i) r.get (poly x coins "e1" 0 i.val)
  let v := Vector.ofFn fun i : Fin 84 => noisyDot (t i) r.get (poly x coins "e2" i.val 0)
  (fun i => (u.get i).get, fun i => (v.get i).get)

theorem makeRows_eq (x : Stream) (coins : Word) (a : Mat) (t : Columns) :
    makeRows x coins a t = jointRows x coins a t := by
  simp only [makeRows, readArray, noisyDot_eq, jointRows]

def field (x : ℕ) : R := ⟨x % 3329,Nat.mod_lt _ (by decide)⟩
def level (s : ℕ) := field ((3329 * s + 4) / 8)

def levels (m : Word) : Levels := fun b =>
  let msg := Array.ofFn fun i : Fin 128 =>
    m.getLsbD (128*b.val + 8*(i.val/8) + (7-i.val%8))
  let code := BCH.encode (Array.replicate 3 false ++ msg)
  fun i =>
    let bit := fun j => (code[3 + 3*i.val + j]?.getD false).toNat
    let g := 4 * bit 0 + 2 * bit 1 + bit 2
    level (g ^^^ (g >>> 1) ^^^ (g >>> 2))

def gray (x : R) : ℕ :=
  let dist := fun s => min (x - level s).val (level s - x).val
  let s := (List.range 8).foldl (fun best i => if dist i < dist best then i else best) 0
  s ^^^ (s >>> 1)

def unpack (c : Wire) : Vec × (Fin 2 → Fin 84 → R) :=
  let raw := bytes 1576 c.toNat
  let us := ((pkeUnpack11Stream 1024 0 0 ((raw.take 1408).map fun b => pkeByte b.toNat)).getD []).toArray
  let vs := (raw.drop 1408).toArray
  (fun i j => field (pkeDecompress (us[256*i.val+j.val]?.getD 0).val 11),
   fun b i => field (pkeDecompress (vs[84*b.val+i.val]?.getD 0).toNat 8))

def received (sk : Columns) (c : Wire) : Vector (Array Bool) 2 :=
  let rows := unpack c
  let products := Vector.ofFn fun i => dotData (sk i) rows.1
  Vector.ofFn fun b =>
    let gs := Vector.ofFn fun i => gray (rows.2 b i - (products.get i).get ⟨b.val,by omega⟩)
    Array.ofFn fun j : Fin 252 => (gs.get ⟨j.val / 3,by omega⟩).testBit (2-j.val%3)

def recover (native : Bool) (sk : Columns) (c : Wire) : Word :=
  let bits := received sk c
  let l := BCH.decode native (bits.get 0)
  let r := BCH.decode native (bits.get 1)
  if l.2 && r.2 then
    BitVec.ofNat 256 ((l.1 ++ r.1).foldr (fun b acc => b.toNat + 256*acc) 0)
  else 0

theorem recover_eq (sk : Columns) (c : Wire) :
    recover true sk c = recover false sk c := by
  simp only [recover, BCH.decode_eq]

def packColumns (t : Columns) : Bytes :=
  (List.finRange 84).flatMap fun i => (List.finRange 4).flatMap fun j =>
    (List.finRange 128).flatMap fun k =>
      let b := pkePack12 (t i j ⟨2*k.val,by omega⟩) (t i j ⟨2*k.val+1,by omega⟩)
      [b.1.val.toUInt8, b.2.1.val.toUInt8, b.2.2.val.toUInt8]

def sealWire (x : Stream) (pk : Public) (m coins : Word) : Wire :=
  serialize (makeRows x coins pk.2.1 pk.2.2 + signal (levels m))

theorem sealWire_eq {K : Type} (b : System K) (x : Stream) (pk : Public)
    (hl : b.levels = levels) : sealWire x pk = encrypt b x pk := by
  funext m coins
  rw [sealWire, makeRows_eq, encrypt, hl]

end VCB.QGame.Joint.V5
#print axioms VCB.QGame.Joint.V5.store_eq
#print axioms VCB.QGame.Joint.V5.runNTT_eq
#print axioms VCB.QGame.Joint.V5.bufferedDot_eq
#print axioms VCB.QGame.Joint.V5.readArray
#print axioms VCB.QGame.Joint.V5.readTable_eq
#print axioms VCB.QGame.Joint.V5.noisyDot_eq
#print axioms VCB.QGame.Joint.V5.makeKeys_eq
#print axioms VCB.QGame.Joint.V5.makeRows_eq
#print axioms VCB.QGame.Joint.V5.recover_eq
#print axioms VCB.QGame.Joint.V5.sealWire_eq
