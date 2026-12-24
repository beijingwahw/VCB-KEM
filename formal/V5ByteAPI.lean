import V5Binary

/-! Byte-level v0.5 operations. Validation is modeled by Option. No
exception class or timing claim is attached to a failed parse. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

abbrev ZSeed := Interface.RejectSeed
abbrev EK := Columns × Word
abbrev DK := Columns × EK × Word × ZSeed
abbrev Matrix := Word → Mat

def msg : Codec Word := octets 32
def wire : Codec Wire := octets 1576
def seed : Codec (Word × ZSeed) := prod msg (octets 64)
def pub : Codec EK := prod columns msg
def priv : Codec DK := prod columns (prod pub (prod msg (octets 64)))

theorem field_widths : msg.width = 32 ∧ wire.width = 1576 ∧ seed.width = 96 ∧
    pub.width = 129056 ∧ priv.width = 258176 := by
  simp only [seed,priv,pub,prod,columns_width,msg,wire,octets]
  decide

theorem read_put {A : Type} (c : Codec A) (v : A) :
    exactRead c (c.put v) = some v := (exact_read ..).mpr rfl

def dropMatrix (pk : Public) : EK := (pk.2.2,pk.1)
def rebuild (mat : Matrix) (k : EK) : Public := (k.2, mat k.2, k.1)

def layout (h : Hash) (pk : Public) (sk : Columns) (z : ZSeed) : DK :=
  (sk,dropMatrix pk,keyHash h pk,z)

theorem public_layout (pk : Public) :
    pub.put (dropMatrix pk) = packColumns pk.2.2 ++ bytes 32 pk.1.toNat := by
  simp only [pub,prod,dropMatrix,columns_write,msg,octets]

theorem private_layout (h : Hash) (pk : Public) (sk : Columns) (z : ZSeed) :
    priv.put (layout h pk sk z) = packColumns sk ++ pub.put (dropMatrix pk) ++
      bytes 32 (keyHash h pk).toNat ++ bytes 64 z.toNat := by
  simp only [priv,prod,layout,columns_write,msg,octets,List.append_assoc]

def ekHash (h : Hash) (k : EK) := h (XOF.tag "VCB-KEM-1024/v0.5/Hek" ++ pub.put k)

theorem hash_layout (h : Hash) (pk : Public) :
    ekHash h (dropMatrix pk) = keyHash h pk := by
  rw [ekHash,public_layout,keyHash,List.append_assoc]

def checked (h : Hash) (data : Bytes) : Option DK := do
  let k ← exactRead priv data
  if k.2.2.1 = ekHash h k.2.1 then some k else none

theorem checked_iff (h : Hash) (data : Bytes) (k : DK) :
    checked h data = some k ↔ data = priv.put k ∧ k.2.2.1 = ekHash h k.2.1 := by
  rw [← exact_read]
  cases e : exactRead priv data with
  | none => simp [checked,e]
  | some t =>
    by_cases eq : t.2.2.1 = ekHash h t.2.1
    · simp [checked,e,eq]
      intro ht
      subst k; exact eq
    · simp [checked,e,eq]
      rintro rfl; exact eq

theorem checked_layout (h : Hash) (pk : Public) (sk : Columns) (z : ZSeed) :
    checked h (priv.put (layout h pk sk z)) = some (layout h pk sk z) :=
  (checked_iff ..).mpr ⟨rfl,(hash_layout h pk).symm⟩

def expand (x : Stream) (h : Hash) (pk : Word → Public) (data : Bytes) :
    Option (Bytes × Bytes) := do
  let (d,z) ← exactRead seed data
  let key := pk d
  -- Eager storage prevents re-evaluating the entire private table for every coefficient.
  let skData := freezeTable (secrets x (derive h "sigma" d))
  return (pub.put (dropMatrix key),priv.put (layout h key (readTable skData) z))

theorem expand_eq (x : Stream) (h : Hash) (pk : Word → Public) (d : Word) (z : ZSeed) :
    expand x h pk (bytes 32 d.toNat ++ bytes 64 z.toNat) =
      some (pub.put (dropMatrix (pk d)),priv.put (layout h (pk d) (privateKey x h d) z)) := by
  change expand x h pk (seed.put (d,z)) = _
  simp [expand,read_put,privateKey]

def send (x : Stream) (h : Hash) (mat : Matrix) (ek data : Bytes) :
    Option (Bytes × Bytes) := do
  let m ← exactRead msg data
  let k ← exactRead pub ek
  let c := sealWire x (rebuild mat k) m (coinsFor h (ekHash h k) m)
  return (wire.put c,msg.put (kdf x m c))

def installed (dec : Columns → Wire → Word) (x : Stream) (h : Hash)
    (pk : Public) (sk : Columns) (cached : Word) : Interface.Program Unit Unit where
  enc _ := sealWire x pk
  dec _ := dec sk
  coins _ := coinsFor h cached
  valid := kdf x
  reject z := reject x z.toFin

def selectBytes (a : Interface.Program Unit Unit) (z : ZSeed) (c : Wire) (data : Bytes) :=
  let m := a.dec () c
  let again := a.enc () m (a.coins () m)
  let mask := decide (wire.put again = data)
  msg.put (Interface.selectBits mask (a.valid m c) (a.reject z c))

def receive (native : Bool) (x : Stream) (h : Hash) (mat : Matrix) (dk data : Bytes) :
    Option Bytes := do
  let c ← exactRead wire data
  let (sk,k,digestKey,z) ← checked h dk
  let a := installed (recover native) x h (rebuild mat k) sk digestKey
  return selectBytes a z c data

def fromSeed (native : Bool) (x : Stream) (h : Hash) (pk : Word → Public) (mat : Matrix)
    (raw data : Bytes) : Option Bytes := do
  let (_,dk) ← expand x h pk raw
  receive native x h mat dk data

theorem compare_bytes {A : Type} [DecidableEq A] (c : Codec A) (a b : A) :
    decide (c.put a = c.put b) = decide (a = b) := by
  have inj : Function.Injective c.put := by
    intro u v eq
    have read := read_put c u
    rw [eq,read_put] at read
    exact (Option.some.inj read).symm
  simp [inj.eq_iff]

theorem send_api (x : Stream) (h : Hash) (mat : Matrix) (pk : Public) (sk : Columns)
    (m : Word) (good : rebuild mat (dropMatrix pk) = pk) :
    let out := v5Encaps (Interface.model (api x h pk sk)) () m
    send x h mat (pub.put (dropMatrix pk)) (msg.put m) =
      some (wire.put out.1,msg.put out.2) := by
  simp only [send,read_put,Option.bind_eq_bind,Option.bind_some,Option.pure_def,good,hash_layout,
    v5Encaps,Interface.model,api]

theorem selected (a : Interface.Program Unit Unit) (z : ZSeed) (c : Wire) :
    selectBytes a z c (wire.put c) = msg.put (Interface.maskedDecaps a () () z c) := by
  simp only [selectBytes,compare_bytes,Interface.maskedDecaps]

theorem installed_api (x : Stream) (h : Hash) (pk : Public) (sk : Columns) :
    installed (recover true) x h pk sk (keyHash h pk) = api x h pk sk := rfl

theorem receive_api (x : Stream) (h : Hash) (mat : Matrix) (pk : Public) (sk : Columns)
    (z : ZSeed) (c : Wire) (good : rebuild mat (dropMatrix pk) = pk) :
    receive true x h mat (priv.put (layout h pk sk z)) (wire.put c) =
      some (msg.put (Interface.maskedDecaps (api x h pk sk) () () z c)) := by
  simp only [receive,read_put,checked_layout,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  simp only [layout,good,installed_api,selected]

theorem receive_native (x : Stream) (h : Hash) (mat : Matrix) :
    receive true x h mat = receive false x h mat := by
  have de : recover true = recover false := funext fun sk => funext (recover_eq sk)
  unfold receive
  rw [de]

theorem all_inputs (b : Buffers) :
    expand (C.stream 31) cHash (cKey b) = expand shake fixedHash pyKey ∧
    send (C.stream 31) cHash (cMatrix b) = send shake fixedHash pyMatrix ∧
    receive true (C.stream 31) cHash (cMatrix b) = receive false shake fixedHash pyMatrix ∧
    fromSeed true (C.stream 31) cHash (cKey b) (cMatrix b) =
      fromSeed false shake fixedHash pyKey pyMatrix := by
  have ke : cKey b = pyKey :=
    funext fun d => (keys_eq b d).1.trans (keys_eq b d).2.symm
  rw [xof_eq,cHash_eq,ke,show cMatrix b = pyMatrix from funext (matrix_agree b),receive_native]
  exact ⟨rfl,rfl,rfl,by unfold fromSeed; rw [receive_native]⟩

theorem loaded_key (b : Buffers) (d : Word) :
    rebuild (cMatrix b) (dropMatrix (cKey b d)) = cKey b d := rfl

theorem compact_api (b : Buffers) (d : Word) (z : ZSeed) (c : Wire) :
    fromSeed true (C.stream 31) cHash (cKey b) (cMatrix b)
      (seed.put (d,z)) (wire.put c) =
    some (msg.put (Interface.maskedDecaps (cProgram b d) () () z c)) := by
  unfold fromSeed
  have e : seed.put (d,z) = bytes 32 d.toNat ++ bytes 64 z.toNat := rfl
  rw [e,expand_eq]
  simp only [Option.bind_eq_bind,Option.bind_some,
    receive_api _ _ _ _ _ _ _ (loaded_key b d),cProgram]

theorem cache_matrix (x : Stream) (rho : Word) (n : ℕ) :
    Function.update (fromPrefix n (sample x)) rho (readTable (matrixData n (sample x) rho)) =
      fromPrefix n (sample x) := Function.update_eq_self _ _

/-- Public fixture only. Hash lookups come from the preceding Lean sponge
execution. No serialized key, ciphertext or decoded result enters this runner. -/
def runBytes (file : _root_.System.FilePath) (x : Stream) (h : Hash)
    (d : Word) (z : ZSeed) (m : Word) : IO Unit := do
  let compact := seed.put (d,z)
  let rho := derive h "rho" d
  let data := matrixData 768 (sample x) rho
  let mat := Function.update (fromPrefix 768 (sample x)) rho (readTable data)
  let some (ek,dk) := expand x h (build x h 768) compact
    | throw (IO.userError "compact key rejected")
  let some (ct,ss) := send x h mat ek (msg.put m)
    | throw (IO.userError "public key rejected")
  let some c := exactRead wire ct | throw (IO.userError "bad ciphertext format")
  let mut out := toArray ek ++ toArray dk ++ toArray ct ++ toArray ss
  for w in [c,c ^^^ 1,0] do
    let some key := receive true x h mat dk (wire.put w)
      | throw (IO.userError "decapsulation input rejected")
    out := out ++ toArray key
  -- Both coefficients of the first packed pair become 0xfff.
  let badEK : Bytes := [255,255,255] ++ ek.drop 3
  let badSK : Bytes := [255,255,255] ++ dk.drop 3
  let badHash := dk.take 258080 ++
    [((dk[258080]?).getD 0) ^^^ 1] ++ dk.drop 258081
  unless (exactRead pub badEK).isNone && (checked h badSK).isNone &&
      (checked h badHash).isNone && (exactRead priv (dk ++ [0])).isNone &&
      (exactRead seed (compact.drop 1)).isNone && (exactRead wire (ct ++ [0])).isNone do
    throw (IO.userError "invalid encoding accepted")
  IO.FS.writeBinFile file out

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.field_widths
#print axioms VCB.QGame.Joint.V5.Loop.Binary.read_put
#print axioms VCB.QGame.Joint.V5.Loop.Binary.public_layout
#print axioms VCB.QGame.Joint.V5.Loop.Binary.private_layout
#print axioms VCB.QGame.Joint.V5.Loop.Binary.hash_layout
#print axioms VCB.QGame.Joint.V5.Loop.Binary.checked_iff
#print axioms VCB.QGame.Joint.V5.Loop.Binary.checked_layout
#print axioms VCB.QGame.Joint.V5.Loop.Binary.expand_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.compare_bytes
#print axioms VCB.QGame.Joint.V5.Loop.Binary.send_api
#print axioms VCB.QGame.Joint.V5.Loop.Binary.selected
#print axioms VCB.QGame.Joint.V5.Loop.Binary.installed_api
#print axioms VCB.QGame.Joint.V5.Loop.Binary.receive_api
#print axioms VCB.QGame.Joint.V5.Loop.Binary.receive_native
#print axioms VCB.QGame.Joint.V5.Loop.Binary.all_inputs
#print axioms VCB.QGame.Joint.V5.Loop.Binary.loaded_key
#print axioms VCB.QGame.Joint.V5.Loop.Binary.compact_api
#print axioms VCB.QGame.Joint.V5.Loop.Binary.cache_matrix
