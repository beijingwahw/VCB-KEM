import V5Sponge
import V5Concrete

/-! Replay deterministic public inputs. Recompute every SHA3 and SHAKE
call inside Lean before caching it. The input supplies frame bytes and
output lengths only. Missing frames and duplicate entries abort. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 16384
namespace VCB.QGame.Joint.V5
open VCB.V5Wire

def asNat (bs : Bytes) := bs.foldr (fun b n => b.toNat + 256*n) 0
def toWord (bs : Bytes) : Word := BitVec.ofNat 256 (asNat bs)
def toArray (bs : Bytes) : ByteArray := ⟨bs.toArray⟩

def parseBytes (line : String) : Bytes :=
  (line.splitOn " ").map fun s => s.toNat!.toUInt8

abbrev Lookup := Std.HashMap (UInt8 × ByteArray × ℕ) Bytes

def useTable (tab : Lookup) (domain : UInt8) : Stream :=
  fun input size => tab[(domain,toArray input,size)]!

def observedBytes (p : Interface.Program Unit Unit) (z : Interface.RejectSeed)
    (c : Wire) : Bytes :=
  let m := p.dec () c
  let regenerated := p.enc () m (p.coins () m)
  let good := p.valid m c
  let bad := p.reject z c
  let result := Interface.selectBits (decide (regenerated = c)) good bad
  bytes 32 m.toNat ++ bytes 1576 regenerated.toNat ++ bytes 32 good.toNat ++
    bytes 32 bad.toNat ++ bytes 32 result.toNat

theorem observedBytes_eq (p : Interface.Program Unit Unit) (z : Interface.RejectSeed) (c : Wire) :
    observedBytes p z c =
      bytes 32 (p.dec () c).toNat ++ bytes 1576 (p.enc () (p.dec () c) (p.coins () (p.dec () c))).toNat ++
      bytes 32 (p.valid (p.dec () c) c).toNat ++ bytes 32 (p.reject z c).toNat ++
      bytes 32 (Interface.maskedDecaps p () () z c).toNat := rfl

def runFixture (input hashes output : _root_.System.FilePath)
    (after : Stream → Hash → Word → Interface.RejectSeed → Word → IO Unit :=
      fun _ _ _ _ _ => pure ()) : IO Unit := do
  let lines ← IO.FS.lines input
  unless lines.size ≥ 5 && lines.size % 2 == 1 do throw (IO.userError "invalid table")
  let d := toWord (parseBytes lines[0]!)
  let z := BitVec.ofNat 512 (asNat (parseBytes lines[1]!))
  let m := toWord (parseBytes lines[2]!)
  let mut tab : Lookup := {}
  let mut raw := ByteArray.empty
  for i in [:((lines.size - 3)/2)] do
    let line := lines[3+2*i]!
    let frame := if line.isEmpty then [] else parseBytes line
    let [mode,len] := (lines[4+2*i]!.splitOn " ").map String.toNat!
      | throw (IO.userError "invalid hash descriptor")
    unless (mode == 6 && len == 32) || (mode == 31 && len ≤ 3072) do
      throw (IO.userError "invalid hash domain or length")
    let key := (mode.toUInt8,toArray frame,len)
    if tab.contains key then throw (IO.userError "duplicate hash input")
    let value := Keccak.output mode.toUInt8 frame len
    raw := raw ++ toArray value
    tab := tab.insert key value
  IO.FS.writeBinFile hashes raw
  let x := useTable tab 31
  let h := digest (useTable tab 6)
  unless sufficient (sample x) (derive h "rho" d) 768 do throw (IO.userError "matrix prefix")
  let pk := build x h 768 d
  let skData := freezeTable (secrets x (derive h "sigma" d))
  let sk := readTable skData
  let p := api x h pk sk
  let coins := p.coins () m
  let ct := p.enc () m coins
  let ek := toArray (packColumns pk.2.2 ++ bytes 32 pk.1.toNat)
  let secret := toArray (packColumns sk)
  let header := bytes 32 (keyHash h pk).toNat ++ bytes 32 coins.toNat ++ bytes 1576 ct.toNat
  let traces := [ct,ct ^^^ 1,0].flatMap (observedBytes p z)
  IO.FS.writeBinFile output (ek ++ secret ++ toArray (header ++ traces))
  after x h d z m

end VCB.QGame.Joint.V5
#print axioms VCB.QGame.Joint.V5.observedBytes_eq
