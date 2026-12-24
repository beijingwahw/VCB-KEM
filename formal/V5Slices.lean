import V5Accumulator

/-! Bounds and slicing at the v0.5 wrapper. Validate the embedded
public-key hash on the bytes before decoding either coefficient table.
The two table readers have independent loops and validation order. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 16384
section
namespace VCB.QGame.Joint.V5.Loop
open VCB.Keccak VCB.V5Wire

namespace Binary

variable {A B : Type}

theorem read_slice (c : Codec A) (d : Codec B) (xs : Bytes) (a : A) (b : B) :
    exactRead (prod c d) xs = some (a,b) ↔
      exactRead c (xs.take c.width) = some a ∧ exactRead d (xs.drop c.width) = some b := by
  rw [exact_read,exact_read,exact_read]
  change xs = c.put a ++ d.put b ↔ _
  constructor
  · rintro rfl
    rw [← c.size a,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,t⟩
    rw [← h,← t,List.take_append_drop]

abbrev Reader := Bytes → Option (Columns × Bytes)

def reader (native : Bool) : Reader := if native then cRead else pyRead

theorem reader_eq (native : Bool) : reader native = columns.get := by
  cases native
  · exact funext python_read
  · exact funext native_read

def vectorLoad (native : Bool) (xs : Bytes) : Option Columns := do
  if xs.length ≠ 129024 then none else
    let (t,tail) ← reader native xs
    if tail.isEmpty then some t else none

theorem vector_read (native : Bool) (xs : Bytes) :
    vectorLoad native xs = exactRead columns xs := by
  unfold vectorLoad
  split
  · rename_i h
    exact (wrong_length columns xs (by rw [columns_width]; exact h)).symm
  · rw [reader_eq]
    rfl

def publicLoad (native : Bool) (ek : Bytes) : Option EK := do
  if ek.length ≠ 129056 then none else
    let t ← vectorLoad native (ek.take 129024)
    let rho ← exactRead msg (ek.drop 129024)
    return (t,rho)

theorem public_read (native : Bool) (ek : Bytes) :
    publicLoad native ek = exactRead pub ek := by
  unfold publicLoad
  split
  · rename_i h
    exact (wrong_length pub ek (by rw [field_widths.2.2.2.1]; exact h)).symm
  · apply Option.ext
    rintro ⟨t,rho⟩
    rw [pub,read_slice,columns_width,vector_read]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨t',ht,r',hr,rfl,rfl⟩
      exact ⟨ht,hr⟩
    · rintro ⟨ht,hr⟩
      exact ⟨t,ht,rho,hr,rfl,rfl⟩

def segment (xs : Bytes) := (xs.drop 129024).take 129056
def cached (xs : Bytes) := (xs.drop 258080).take 32

theorem private_fields (xs : Bytes) (sk : Columns) (k : EK) (u : Word) (z : ZSeed) :
    exactRead priv xs = some (sk,k,u,z) ↔
      exactRead columns (xs.take 129024) = some sk ∧
      exactRead pub (segment xs) = some k ∧
      exactRead msg (cached xs) = some u ∧
      exactRead (octets 64) (xs.drop 258112) = some z := by
  rw [priv,read_slice,read_slice,read_slice,columns_width,field_widths.2.2.2.1,field_widths.1,
    List.drop_drop,List.drop_drop]
  rfl

def encodedHash (h : Hash) (ek : Bytes) := h (XOF.tag "VCB-KEM-1024/v0.5/Hek" ++ ek)

def privateLoad (native : Bool) (h : Hash) (xs : Bytes) : Option DK := do
  if xs.length ≠ 258176 then none else
    let actual := encodedHash h (segment xs)
    if cached xs ≠ msg.put actual then none else
      let sk ← vectorLoad native (xs.take 129024)
      let k ← publicLoad native (segment xs)
      let z ← exactRead (octets 64) (xs.drop 258112)
      return (sk,k,actual,z)

theorem byte_cache (h : Hash) (xs : Bytes) (k : EK)
    (hk : exactRead pub (segment xs) = some k) :
    encodedHash h (segment xs) = ekHash h k := by
  rw [(exact_read ..).mp hk]
  rfl

theorem private_read (native : Bool) (h : Hash) (xs : Bytes) :
    privateLoad native h xs = checked h xs := by
  apply Option.ext
  rintro ⟨sk,k,u,z⟩
  rw [checked_iff,← exact_read,private_fields,exact_read msg]
  change _ ↔ (_ ∧ _ ∧ _ ∧ _) ∧ u = ekHash h k
  unfold privateLoad
  split
  · rename_i len
    constructor
    · intro eq; contradiction
    · rintro ⟨⟨a,b,c,d⟩,_⟩
      have ok := (private_fields xs sk k u z).mpr ⟨a,b,(exact_read ..).mpr c,d⟩
      rw [wrong_length priv xs (by rw [field_widths.2.2.2.2]; exact len)] at ok
      contradiction
  · simp only [vector_read,public_read]
    split
    · rename_i ne
      constructor
      · intro eq; contradiction
      · rintro ⟨⟨_,e,f,_⟩,g⟩
        exact False.elim (ne (by rw [byte_cache h xs k e,← g]; exact f))
    · rename_i stored
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨sk',a,k',b,z',d,rfl,rfl,rfl,rfl⟩
        exact ⟨⟨a,b,not_ne_iff.mp stored,d⟩,byte_cache _ _ _ b⟩
      · rintro ⟨⟨a,b,_,d⟩,g⟩
        exact ⟨sk,a,k,b,z,d,rfl,rfl,(byte_cache _ _ _ b).trans g.symm,rfl⟩

def sendVia (native : Bool) (x : Stream) (h : Hash) (mat : Matrix)
    (ek data : Bytes) : Option (Bytes × Bytes) := do
  let m ← exactRead msg data
  let digest := encodedHash h ek
  let k ← publicLoad native ek
  let c := sealWire x (rebuild mat k) m (coinsFor h digest m)
  return (wire.put c,msg.put (kdf x m c))

def receiveVia (native : Bool) (x : Stream) (h : Hash) (mat : Matrix)
    (dk data : Bytes) : Option Bytes := do
  let c ← exactRead wire data
  let (sk,k,digestKey,z) ← privateLoad native h dk
  let a := installed (recover native) x h (rebuild mat k) sk digestKey
  return selectBytes a z c data

def seedVia (native : Bool) (x : Stream) (h : Hash) (pk : Word → Public) (mat : Matrix)
    (raw data : Bytes) : Option Bytes := do
  let (_,dk) ← expand x h pk raw
  receiveVia native x h mat dk data

theorem send_via (native : Bool) (x : Stream) (h : Hash) (mat : Matrix) :
    sendVia native x h mat = send x h mat := by
  funext ek data
  simp only [sendVia,send,public_read]
  cases m : exactRead msg data with
  | none => simp only [Option.bind_eq_bind,Option.bind_none]
  | some message =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases t : exactRead pub ek with
    | none => simp only [Option.bind_none]
    | some k =>
      have eq : encodedHash h ek = ekHash h k := by rw [(exact_read ..).mp t]; rfl
      simp only [Option.bind_some,eq]

theorem receive_via (native : Bool) (x : Stream) (h : Hash) (mat : Matrix) :
    receiveVia native x h mat = receive native x h mat := by
  funext dk data
  simp only [receiveVia,receive,private_read]

theorem seed_via (native : Bool) (x : Stream) (h : Hash) (pk : Word → Public) (mat : Matrix) :
    seedVia native x h pk mat = fromSeed native x h pk mat := by
  unfold seedVia fromSeed
  rw [receive_via]

theorem decoder_equivalence (b : Buffers) :
    sendVia true (C.stream 31) cHash (cMatrix b) = sendVia false shake fixedHash pyMatrix ∧
    receiveVia true (C.stream 31) cHash (cMatrix b) = receiveVia false shake fixedHash pyMatrix ∧
    seedVia true (C.stream 31) cHash (cKey b) (cMatrix b) =
      seedVia false shake fixedHash pyKey pyMatrix := by
  simp only [send_via,receive_via,seed_via]
  exact (all_inputs b).2

end Binary
end VCB.QGame.Joint.V5.Loop
end

#print axioms VCB.QGame.Joint.V5.Loop.Binary.read_slice
#print axioms VCB.QGame.Joint.V5.Loop.Binary.reader_eq
#print axioms VCB.QGame.Joint.V5.Loop.Binary.vector_read
#print axioms VCB.QGame.Joint.V5.Loop.Binary.public_read
#print axioms VCB.QGame.Joint.V5.Loop.Binary.private_fields
#print axioms VCB.QGame.Joint.V5.Loop.Binary.byte_cache
#print axioms VCB.QGame.Joint.V5.Loop.Binary.private_read
#print axioms VCB.QGame.Joint.V5.Loop.Binary.send_via
#print axioms VCB.QGame.Joint.V5.Loop.Binary.receive_via
#print axioms VCB.QGame.Joint.V5.Loop.Binary.seed_via
#print axioms VCB.QGame.Joint.V5.Loop.Binary.decoder_equivalence
