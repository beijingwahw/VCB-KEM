import Std

/-! Byte-addressed C-subset memory semantics. Objects have provenance and fixed
bounds. Reads outside an object or from an uninitialized byte return none.
The model intentionally excludes casts, pointer forging and allocator reuse. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace VCB.CMemory

abbrev Byte := BitVec 8
inductive Obj where
  | input | output | scratch | table | extra (id : Nat)
  deriving DecidableEq

def bound : Obj → Nat
  | .input => 252
  | .output => 252
  | .scratch => 255
  | .table => 256
  | .extra _ => 0

abbrev Heap := Obj → Nat → Option Byte

def load (h : Heap) (o : Obj) (i : Nat) : Option Byte :=
  if i < bound o then h o i else none

def put (h : Heap) (o : Obj) (i : Nat) (b : Byte) : Heap :=
  fun p j => if p = o ∧ j = i then some b else h p j

def store (h : Heap) (o : Obj) (i : Nat) (b : Byte) : Option Heap :=
  if i < bound o then some (put h o i b) else none

def frame (o : Obj) (h h' : Heap) := ∀ p, p ≠ o → h' p = h p

def initialized (h : Heap) (o : Obj) (n : Nat) :=
  ∀ i < n, (load h o i).isSome = true

def disjoint (a b : Obj) := a ≠ b

theorem load_invalid (h : Heap) (o : Obj) (i : Nat) (hi : ¬i < bound o) :
    load h o i = none := by simp [load,hi]

theorem load_store_same (h : Heap) (o : Obj) (i : Nat) (b : Byte)
    (hi : i < bound o) : load (put h o i b) o i = some b := by
  simp [load,hi,put]

theorem load_store_other (h : Heap) (o p : Obj) (i j : Nat) (b : Byte)
    (hp : p ≠ o) : load (put h o i b) p j = load h p j := by
  simp [load,put,hp]

theorem frame_put (h : Heap) (o : Obj) (i : Nat) (b : Byte) :
    frame o h (put h o i b) := by
  intro p hp
  funext j
  simp [put,hp]

theorem store_ok (h : Heap) (o : Obj) (i : Nat) (b : Byte) (hi : i < bound o) :
    ∃ h', store h o i b = some h' ∧ frame o h h' ∧
      load h' o i = some b := by
  refine ⟨put h o i b,?_,frame_put h o i b,load_store_same h o i b hi⟩
  simp [store,hi]

noncomputable def copy (h : Heap) (src dst : Obj) (n : Nat) : Option Heap :=
  let _ := Classical.propDecidable
  if disjoint src dst ∧ n ≤ bound src ∧ n ≤ bound dst ∧ initialized h src n then
    some (fun p j => if p = dst ∧ j < n then load h src j else h p j)
  else none

theorem copy_ok (h : Heap) (src dst : Obj) (n : Nat)
    (hd : disjoint src dst) (hn : n ≤ bound src) (hn' : n ≤ bound dst)
    (hi : initialized h src n) :
    ∃ h', copy h src dst n = some h' ∧ frame dst h h' ∧
      (∀ i < n, load h' dst i = load h src i) ∧
      (∀ p, p ≠ dst → h' p = h p) := by
  let _ := Classical.propDecidable
  refine ⟨fun p j => if p = dst ∧ j < n then load h src j else h p j,?_,?_,?_,?_⟩
  · unfold copy
    rw [if_pos (show disjoint src dst ∧ n ≤ bound src ∧ n ≤ bound dst ∧ initialized h src n
      from ⟨hd, hn, hn', hi⟩)]
  · intro p hp
    funext j
    simp [hp]
  · intro i hin
    have hdst : i < bound dst := Nat.lt_of_lt_of_le hin hn'
    simp only [load, hdst]
    simp [hin]
  · intro p hp
    funext j
    simp [hp]

theorem copy_frame (h : Heap) (src dst : Obj) (n : Nat)
    (hd : disjoint src dst) (hn : n ≤ bound src) (hn' : n ≤ bound dst)
    (hi : initialized h src n) :
    ∀ p, p ≠ dst → (copy h src dst n).getD h p = h p := by
  obtain ⟨h',eq,fr,_,other⟩ := copy_ok h src dst n hd hn hn' hi
  rw [eq]
  exact other

def loopStore (h : Heap) (o : Obj) (xs : List (Nat × Byte)) : Option Heap :=
  xs.foldl (fun acc x => acc.bind fun h' => store h' o x.1 x.2) (some h)

/-- Sequential stores preserve bytes in all other objects. -/
theorem loop_frame (h : Heap) (o : Obj) (xs : List (Nat × Byte))
    (ok : ∀ x ∈ xs, x.1 < bound o) :
    ∃ h', loopStore h o xs = some h' ∧ frame o h h' := by
  induction xs generalizing h with
  | nil => exact ⟨h,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    have hx := ok x (by simp)
    obtain ⟨u,eu,fu,_⟩ := store_ok h o x.1 x.2 hx
    obtain ⟨t,et,ft⟩ := ih u (fun y hy => ok y (by simp [hy]))
    refine ⟨t,?_,fun p hp => (ft p hp).trans (fu p hp)⟩
    simp only [loopStore, List.foldl]
    rw [show (some h).bind (fun h' => store h' o x.1 x.2) = some u by simp [eu]]
    simpa [loopStore] using et

theorem copy_id (h : Heap) (o : Obj) (n : Nat) :
    copy h o o n = none := by simp [copy,disjoint]

end VCB.CMemory

#print axioms VCB.CMemory.load_invalid
#print axioms VCB.CMemory.load_store_same
#print axioms VCB.CMemory.load_store_other
#print axioms VCB.CMemory.frame_put
#print axioms VCB.CMemory.store_ok
#print axioms VCB.CMemory.copy_ok
#print axioms VCB.CMemory.copy_frame
#print axioms VCB.CMemory.loop_frame
#print axioms VCB.CMemory.copy_id
