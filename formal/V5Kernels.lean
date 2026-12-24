import PKE
import BCH

/-! Live data projections of ten x86-64 blocks. Each instruction carries its
complete encoding, including prefixes, ModRM, SIB, displacements and immediates.
The trusted step annotations only apply to this exact sequence. L and R denote
distinct, accessible u16 cells at the two effective butterfly addresses. Stack
arguments refer to disjoint u32 slots relative to the entry frame. Only CF at
the indicated compares and the loop condition at JNE are live. Calls project
the selector's result across normal ABI return and the cleanup of its inputs.
No prologue, fault, asynchronous modification or whole-ABI claim. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace VCB.Kernels

abbrev W := BitVec 32
abbrev H := BitVec 16
abbrev B := BitVec 8

structure Regs where
  a : W := 0
  b : W := 0
  c : W := 0
  d : W := 0
  si : W := 0
  di : W := 0
  bp : W := 0
  r8 : W := 0
  r9 : W := 0
  r11 : W := 0
  r12 : W := 0
  r13 : W := 0
  r14 : W := 0
  r15 : W := 0
  slotX : W := 0
  slotY : W := 0
  slotM : W := 0
  result : W := 0
  wide : BitVec 64 := 0
  low : H := 0
  L : H := 0
  R : H := 0
  cf : Bool := false
  again : Bool := false
  sp : BitVec 64 := 0
  ptr : BitVec 64 := 0
  base : BitVec 64 := 0
  addr : BitVec 64 := 0

abbrev Program := List (List Nat × (Regs → Regs))

def image (p : Program) := p.flatMap Prod.fst
def run (p : Program) (s : Regs) := p.foldl (fun r ins => ins.2 r) s
def execute (p : Program) (raw : List Nat) (s : Regs) : Option Regs :=
  if raw = image p then some (run p s) else none

theorem exact_image (p : Program) (raw : List Nat) (s t : Regs) :
    execute p raw s = some t ↔ raw = image p ∧ run p s = t := by
  unfold execute
  split <;> simp_all

def msvcReduce : Program := [
  ([0x8b,0xc1], fun s => { s with a := s.c }), -- mov eax,ecx
  ([0x48,0x69,0xd0,0xb7,0xaf,0x13,0x00], fun s => { s with wide := s.a.setWidth 64 * 1290167#64 }), -- imul rdx,rax,0x13afb7
  ([0x48,0xc1,0xea,0x20], fun s => { s with d := (s.wide >>> 32).setWidth 32 }), -- shr rdx,0x20
  ([0x69,0xc2,0x01,0x0d,0x00,0x00], fun s => { s with a := s.d * 3329 }), -- imul eax,edx,0xd01
  ([0xba,0x01,0x0d,0x00,0x00], fun s => { s with d := 3329 }), -- mov edx,0xd01
  ([0x2b,0xc8], fun s => { s with c := s.c - s.a }), -- sub ecx,eax
  ([0x33,0xc0], fun s => { s with a := 0 }), -- xor eax,eax
  ([0x3b,0xca], fun s => { s with cf := decide (s.c < s.d) }), -- cmp ecx,edx
  ([0x66,0x0f,0x43,0xc2], fun s => { s with a := if s.cf then s.a else (s.d.setWidth 16).setWidth 32 }), -- cmovae ax,dx
  ([0x66,0x2b,0xc8], fun s => { s with low := (s.c.setWidth 16) - (s.a.setWidth 16) }), -- sub cx,ax
  ([0x0f,0xb7,0xc1], fun s => { s with a := s.low.setWidth 32 })] -- movzx eax,cx

def gccNTT : Program := [
  ([0x0f,0xb7,0x04,0x4e], fun s => { s with a := s.R.setWidth 32 }), -- movzx eax,WORD PTR [rsi+rcx*2]
  ([0x41,0x0f,0xaf,0xc1], fun s => { s with a := s.a * s.r9 }), -- imul eax,r9d
  ([0x89,0xc2], fun s => { s with d := s.a }), -- mov edx,eax
  ([0x48,0x69,0xd2,0xb7,0xaf,0x13,0x00], fun s => { s with wide := s.d.setWidth 64 * 1290167#64 }), -- imul rdx,rdx,0x13afb7
  ([0x48,0xc1,0xea,0x20], fun s => { s with d := (s.wide >>> 32).setWidth 32 }), -- shr rdx,0x20
  ([0x69,0xd2,0x01,0x0d,0x00,0x00], fun s => { s with d := s.d * 3329 }), -- imul edx,edx,0xd01
  ([0x29,0xd0], fun s => { s with a := s.a - s.d }), -- sub eax,edx
  ([0x3d,0x01,0x0d,0x00,0x00], fun s => { s with cf := decide (s.a < 3329) }), -- cmp eax,0xd01
  ([0x19,0xd2], fun s => { s with d := 0 - (if s.cf then 1 else 0) }), -- sbb edx,edx
  ([0xf7,0xd2], fun s => { s with d := ~~~s.d }), -- not edx
  ([0x81,0xe2,0x01,0x0d,0x00,0x00], fun s => { s with d := s.d &&& 3329 }), -- and edx,0xd01
  ([0x29,0xd0], fun s => { s with a := s.a - s.d }), -- sub eax,edx
  ([0x0f,0xb7,0x14,0x4f], fun s => { s with d := s.L.setWidth 32 }), -- movzx edx,WORD PTR [rdi+rcx*2]
  ([0x0f,0xb7,0xc0], fun s => { s with a := (s.a.setWidth 16).setWidth 32 }), -- movzx eax,ax
  ([0x81,0xc2,0x01,0x0d,0x00,0x00], fun s => { s with d := s.d + 3329 }), -- add edx,0xd01
  ([0x29,0xc2], fun s => { s with d := s.d - s.a }), -- sub edx,eax
  ([0x81,0xfa,0x01,0x0d,0x00,0x00], fun s => { s with cf := decide (s.d < 3329) }), -- cmp edx,0xd01
  ([0x45,0x19,0xf6], fun s => { s with r14 := 0 - (if s.cf then 1 else 0) }), -- sbb r14d,r14d
  ([0x41,0xf7,0xd6], fun s => { s with r14 := ~~~s.r14 }), -- not r14d
  ([0x41,0x81,0xe6,0x01,0x0d,0x00,0x00], fun s => { s with r14 := s.r14 &&& 3329 }), -- and r14d,0xd01
  ([0x44,0x29,0xf2], fun s => { s with d := s.d - s.r14 }), -- sub edx,r14d
  ([0x66,0x89,0x14,0x4e], fun s => { s with R := s.d.setWidth 16 }), -- mov WORD PTR [rsi+rcx*2],dx
  ([0x0f,0xb7,0x14,0x4f], fun s => { s with d := s.L.setWidth 32 }), -- movzx edx,WORD PTR [rdi+rcx*2]
  ([0x01,0xd0], fun s => { s with a := s.a + s.d }), -- add eax,edx
  ([0x3d,0x01,0x0d,0x00,0x00], fun s => { s with cf := decide (s.a < 3329) }), -- cmp eax,0xd01
  ([0x19,0xd2], fun s => { s with d := 0 - (if s.cf then 1 else 0) }), -- sbb edx,edx
  ([0xf7,0xd2], fun s => { s with d := ~~~s.d }), -- not edx
  ([0x81,0xe2,0x01,0x0d,0x00,0x00], fun s => { s with d := s.d &&& 3329 }), -- and edx,0xd01
  ([0x29,0xd0], fun s => { s with a := s.a - s.d }), -- sub eax,edx
  ([0x66,0x89,0x04,0x4f], fun s => { s with L := s.a.setWidth 16 })] -- mov WORD PTR [rdi+rcx*2],ax

def clangNTT : Program := [
  ([0x45,0x0f,0xb7,0x2c,0x42], fun s => { s with r13 := s.R.setWidth 32 }), -- movzx r13d,WORD PTR [r10+rax*2]
  ([0x44,0x0f,0xaf,0xeb], fun s => { s with r13 := s.r13 * s.b }), -- imul r13d,ebx
  ([0x4d,0x69,0xc5,0xb7,0xaf,0x13,0x00], fun s => { s with wide := s.r13.setWidth 64 * 1290167#64 }), -- imul r8,r13,0x13afb7
  ([0x49,0xc1,0xe8,0x20], fun s => { s with r8 := (s.wide >>> 32).setWidth 32 }), -- shr r8,0x20
  ([0x45,0x69,0xc0,0xff,0xf2,0xff,0xff], fun s => { s with r8 := s.r8 * 0xfffff2ff }), -- imul r8d,r8d,0xfffff2ff
  ([0x43,0x8d,0x34,0x28], fun s => { s with si := s.r8 + s.r13 }), -- lea esi,[r8+r13*1]
  ([0x81,0xfe,0x01,0x0d,0x00,0x00], fun s => { s with cf := decide (s.si < 3329) }), -- cmp esi,0xd01
  ([0x47,0x8d,0x84,0x28,0xff,0xf2,0x00,0x00], fun s => { s with r8 := s.r8 + s.r13 + 0xf2ff }), -- lea r8d,[r8+r13*1+0xf2ff]
  ([0x44,0x0f,0x42,0xc6], fun s => { s with r8 := if s.cf then s.si else s.r8 }), -- cmovb r8d,esi
  ([0x0f,0xb7,0x3c,0x41], fun s => { s with di := s.L.setWidth 32 }), -- movzx edi,WORD PTR [rcx+rax*2]
  ([0x45,0x0f,0xb7,0xc0], fun s => { s with r8 := (s.r8.setWidth 16).setWidth 32 }), -- movzx r8d,r8w
  ([0x45,0x8d,0x2c,0x38], fun s => { s with r13 := s.r8 + s.di }), -- lea r13d,[r8+rdi*1]
  ([0x89,0xfe], fun s => { s with si := s.di }), -- mov esi,edi
  ([0x44,0x29,0xc6], fun s => { s with si := s.si - s.r8 }), -- sub esi,r8d
  ([0x44,0x8d,0x9e,0x01,0x0d,0x00,0x00], fun s => { s with r11 := s.si + 3329 }), -- lea r11d,[rsi+0xd01]
  ([0x81,0xc6,0x00,0x00,0x01,0x00], fun s => { s with si := s.si + 65536 }), -- add esi,0x10000
  ([0x41,0x81,0xfb,0x01,0x0d,0x00,0x00], fun s => { s with cf := decide (s.r11 < 3329) }), -- cmp r11d,0xd01
  ([0x41,0x0f,0x42,0xf3], fun s => { s with si := if s.cf then s.r11 else s.si }), -- cmovb esi,r11d
  ([0x44,0x01,0xc7], fun s => { s with di := s.di + s.r8 }), -- add edi,r8d
  ([0x81,0xc7,0xff,0xf2,0x00,0x00], fun s => { s with di := s.di + 0xf2ff }), -- add edi,0xf2ff
  ([0x41,0x81,0xfd,0x01,0x0d,0x00,0x00], fun s => { s with cf := decide (s.r13 < 3329) }), -- cmp r13d,0xd01
  ([0x41,0x0f,0x42,0xfd], fun s => { s with di := if s.cf then s.r13 else s.di }), -- cmovb edi,r13d
  ([0x66,0x41,0x89,0x34,0x42], fun s => { s with R := s.si.setWidth 16 }), -- mov WORD PTR [r10+rax*2],si
  ([0x66,0x89,0x3c,0x41], fun s => { s with L := s.di.setWidth 16 })] -- mov WORD PTR [rcx+rax*2],di

def msvcNTT : Program := [
  ([0x41,0x8d,0x0c,0x1b], fun s => { s with c := s.r11 + s.b }), -- lea ecx,[r11+rbx*1]
  ([0x44,0x0f,0xb7,0x04,0x4e], fun s => { s with r8 := s.R.setWidth 32 }), -- movzx r8d,WORD PTR [rsi+rcx*2]
  ([0x4c,0x8d,0x0c,0x4e], fun s => { s with addr := s.base + s.c.setWidth 64 * 2 }), -- lea r9,[rsi+rcx*2]
  ([0x44,0x0f,0xaf,0xc5], fun s => { s with r8 := s.r8 * s.bp }), -- imul r8d,ebp
  ([0x4d,0x8d,0x52,0x02], fun s => { s with ptr := s.ptr + 2 }), -- lea r10,[r10+0x2]
  ([0x49,0x69,0xc8,0xb7,0xaf,0x13,0x00], fun s => { s with wide := s.r8.setWidth 64 * 1290167#64 }), -- imul rcx,r8,0x13afb7
  ([0x48,0xc1,0xe9,0x20], fun s => { s with c := (s.wide >>> 32).setWidth 32 }), -- shr rcx,0x20
  ([0x69,0xd1,0x01,0x0d,0x00,0x00], fun s => { s with d := s.c * 3329 }), -- imul edx,ecx,0xd01
  ([0x33,0xc9], fun s => { s with c := 0 }), -- xor ecx,ecx
  ([0x44,0x2b,0xc2], fun s => { s with r8 := s.r8 - s.d }), -- sub r8d,edx
  ([0x41,0x0f,0xb7,0x52,0xfe], fun s => { s with d := s.L.setWidth 32 }), -- movzx edx,WORD PTR [r10-0x2]
  ([0x45,0x3b,0xc7], fun s => { s with cf := decide (s.r8 < s.r15) }), -- cmp r8d,r15d
  ([0x66,0x41,0x0f,0x43,0xcf], fun s => { s with c := if s.cf then s.c else (s.r15.setWidth 16).setWidth 32 }), -- cmovae cx,r15w
  ([0x66,0x44,0x2b,0xc1], fun s => { s with low := (s.r8.setWidth 16) - (s.c.setWidth 16) }), -- sub r8w,cx
  ([0x33,0xc9], fun s => { s with c := 0 }), -- xor ecx,ecx
  ([0x45,0x0f,0xb7,0xc0], fun s => { s with r8 := s.low.setWidth 32 }), -- movzx r8d,r8w
  ([0x41,0x2b,0xd0], fun s => { s with d := s.d - s.r8 }), -- sub edx,r8d
  ([0x41,0x03,0xd7], fun s => { s with d := s.d + s.r15 }), -- add edx,r15d
  ([0x41,0x3b,0xd7], fun s => { s with cf := decide (s.d < s.r15) }), -- cmp edx,r15d
  ([0x66,0x41,0x0f,0x43,0xcf], fun s => { s with c := if s.cf then s.c else (s.r15.setWidth 16).setWidth 32 }), -- cmovae cx,r15w
  ([0x66,0x2b,0xd1], fun s => { s with low := (s.d.setWidth 16) - (s.c.setWidth 16) }), -- sub dx,cx
  ([0x33,0xc9], fun s => { s with c := 0 }), -- xor ecx,ecx
  ([0x66,0x41,0x89,0x11], fun s => { s with R := s.low }), -- mov WORD PTR [r9],dx
  ([0x41,0x0f,0xb7,0x52,0xfe], fun s => { s with d := s.L.setWidth 32 }), -- movzx edx,WORD PTR [r10-0x2]
  ([0x41,0x03,0xd0], fun s => { s with d := s.d + s.r8 }), -- add edx,r8d
  ([0x41,0x3b,0xd7], fun s => { s with cf := decide (s.d < s.r15) }), -- cmp edx,r15d
  ([0x66,0x41,0x0f,0x43,0xcf], fun s => { s with c := if s.cf then s.c else (s.r15.setWidth 16).setWidth 32 }), -- cmovae cx,r15w
  ([0x41,0xff,0xc3], fun s => { s with r11 := s.r11 + 1 }), -- inc r11d
  ([0x66,0x2b,0xd1], fun s => { s with low := (s.d.setWidth 16) - (s.c.setWidth 16) }), -- sub dx,cx
  ([0x66,0x41,0x89,0x52,0xfe], fun s => { s with L := s.low })] -- mov WORD PTR [r10-0x2],dx

def corrG (r : W) : H :=
  (r - ((~~~(0 - (if decide (r < 3329) then 1 else 0) : W)) &&& 3329)).setWidth 16

def corrC (r : W) : H :=
  (if decide (r < 3329) then r else r + 0xf2ff).setWidth 16

def corrM (r : W) : H :=
  r.setWidth 16 - ((if decide (r < 3329) then 0 else 3329 : W).setWidth 16)

def fix16 (r : W) : H := (pkeMaskSub r).setWidth 16

theorem gcc_fix (r : W) : corrG r = fix16 r := by
  unfold corrG fix16 pkeMaskSub
  by_cases h : r < 3329#32
  · simp [h, BitVec.not_le.mpr h]
  · simp [h, BitVec.not_lt.mp h]

theorem clang_fix (r : W) : corrC r = fix16 r := by
  unfold corrC fix16 pkeMaskSub
  by_cases h : r < 3329#32
  · simp [h, BitVec.not_le.mpr h]
  · simp [h, BitVec.not_lt.mp h]
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_add _ _ (by decide)]
    rfl

theorem msvc_fix (r : W) : corrM r = fix16 r := by
  unfold corrM fix16 pkeMaskSub
  by_cases h : r < 3329#32
  · simp [h, BitVec.not_le.mpr h]
  · simp [h, BitVec.not_lt.mp h]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide)]
    rfl

def rem32 (x : W) : W := x - pkeEstimate32 x * 3329

theorem negative_multiplier (x : W) :
    pkeEstimate32 x * 0xfffff2ff + x = rem32 x := by
  unfold rem32
  rw [show (0xfffff2ff : W) = -3329 by decide, BitVec.mul_neg, BitVec.add_comm,
    ← BitVec.sub_eq_add_neg]

theorem diff_order (a b : W) : a - b + 3329 = a + 3329 - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-b), ← BitVec.add_assoc]

theorem clang_difference (a b : W) :
    (if decide (a - b + 3329 < 3329) then a - b + 3329 else a - b + 65536).setWidth 16 =
    fix16 (a + 3329 - b) := by
  rw [← diff_order, ← clang_fix]
  unfold corrC
  rw [BitVec.add_assoc (a - b)]
  rfl

theorem msvc_reduce (x : W) :
    (run msvcReduce {c := x}).a.toNat = x.toNat % 3329 := by
  change ((corrM (rem32 x)).setWidth 32).toNat = _
  rw [msvc_fix, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (fix16 (rem32 x)).isLt; omega)]
  exact (pkeDiv32_sound x).1

def butterfly (z a b : H) : H × H :=
  let y := (fix16 (rem32 (b.setWidth 32 * z.setWidth 32))).setWidth 32
  let x := a.setWidth 32
  (fix16 (x + y), fix16 (x + 3329 - y))

def cells (s : Regs) := (s.L, s.R)

theorem gcc_ntt (z a b : H) (s : Regs) :
    cells (run gccNTT {s with L := a, R := b, r9 := z.setWidth 32}) = butterfly z a b := by
  dsimp only [cells, run, gccNTT, List.foldl]
  let y := (corrG (rem32 (b.setWidth 32 * z.setWidth 32))).setWidth 32
  let x := a.setWidth 32
  change (corrG (y + x), corrG (x + 3329 - y)) = _
  rw [BitVec.add_comm y, gcc_fix, gcc_fix]
  unfold y
  rw [gcc_fix]
  rfl

theorem clang_ntt (z a b : H) (s : Regs) :
    cells (run clangNTT {s with L := a, R := b, b := z.setWidth 32}) = butterfly z a b := by
  dsimp only [cells, run, clangNTT, List.foldl]
  let p := b.setWidth 32 * z.setWidth 32
  let y := (corrC (pkeEstimate32 p * 0xfffff2ff + p)).setWidth 32
  let x := a.setWidth 32
  change ((if decide (y + x < 3329) then y + x else x + y + 0xf2ff).setWidth 16,
    (if decide (x - y + 3329 < 3329) then x - y + 3329 else x - y + 65536).setWidth 16) = _
  rw [clang_difference, BitVec.add_comm y]
  change (corrC (x + y), _) = _
  rw [clang_fix]
  unfold y
  rw [negative_multiplier, clang_fix]
  rfl

theorem msvc_ntt (z a b : H) (s : Regs) :
    cells (run msvcNTT {s with L := a, R := b, bp := z.setWidth 32, r15 := 3329}) =
    butterfly z a b := by
  dsimp only [cells, run, clangNTT, List.foldl]
  let y := (corrM (rem32 (b.setWidth 32 * z.setWidth 32))).setWidth 32
  let x := a.setWidth 32
  change (corrM (x + y), corrM (x - y + 3329)) = _
  rw [diff_order, msvc_fix, msvc_fix]
  unfold y
  rw [msvc_fix]
  rfl

def half (a : PKECoeff) := BitVec.ofNat 16 a.val

theorem half_zx (a : PKECoeff) : (half a).setWidth 32 = BitVec.ofNat 32 a.val := by
  have ha : a.val < 3329 := a.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [half, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem product_zx (z b : PKECoeff) :
    (fix16 (rem32 ((half b).setWidth 32 * (half z).setWidth 32))).setWidth 32 =
      BitVec.ofNat 32 (pkeMulCoeff z b).val := by
  let p := (half b).setWidth 32 * (half z).setWidth 32
  have hb : b.val < 3329 := b.isLt
  have hz : z.val < 3329 := z.isLt
  have hmul : b.val * z.val < 2^32 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hb hz) (by decide)
  have hp : p.toNat = z.val * b.val := by
    unfold p
    rw [half_zx, half_zx, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b.val < 2^32 by omega), Nat.mod_eq_of_lt (show z.val < 2^32 by omega),
      Nat.mod_eq_of_lt hmul, Nat.mul_comm]
  have hd : (fix16 (rem32 p)).toNat = p.toNat % 3329 := (pkeDiv32_sound p).1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hd, hp, BitVec.toNat_ofNat]
  rfl

theorem butterfly_spec (z a b : PKECoeff) :
    let out := butterfly (half z) (half a) (half b)
    (out.1.toNat, out.2.toNat) = ((pkeButterfly z a b).1.val, (pkeButterfly z a b).2.val) := by
  unfold butterfly
  dsimp only
  rw [product_zx, half_zx]
  exact Prod.ext (pkeMask_ops a (pkeMulCoeff z b)).1 (pkeMask_ops a (pkeMulCoeff z b)).2

def gccSelect : Program := [
  ([0x89,0x7d,0xec], fun s => { s with slotX := s.di }), -- mov DWORD PTR [rbp-0x14],edi
  ([0x89,0x75,0xe8], fun s => { s with slotY := s.si }), -- mov DWORD PTR [rbp-0x18],esi
  ([0x89,0x55,0xe4], fun s => { s with slotM := s.d }), -- mov DWORD PTR [rbp-0x1c],edx
  ([0x8b,0x55,0xec], fun s => { s with d := s.slotX }), -- mov edx,DWORD PTR [rbp-0x14]
  ([0x8b,0x45,0xe4], fun s => { s with a := s.slotM }), -- mov eax,DWORD PTR [rbp-0x1c]
  ([0x21,0xc2], fun s => { s with d := s.d &&& s.a }), -- and edx,eax
  ([0x8b,0x45,0xe4], fun s => { s with a := s.slotM }), -- mov eax,DWORD PTR [rbp-0x1c]
  ([0xf7,0xd0], fun s => { s with a := ~~~s.a }), -- not eax
  ([0x89,0xc1], fun s => { s with c := s.a }), -- mov ecx,eax
  ([0x8b,0x45,0xe8], fun s => { s with a := s.slotY }), -- mov eax,DWORD PTR [rbp-0x18]
  ([0x21,0xc8], fun s => { s with a := s.a &&& s.c }), -- and eax,ecx
  ([0x09,0xd0], fun s => { s with a := s.a ||| s.d }), -- or eax,edx
  ([0x89,0x45,0xfc], fun s => { s with result := s.a })] -- mov DWORD PTR [rbp-0x4],eax

def clangSelect : Program := [
  ([0x89,0x7d,0xf4], fun s => { s with slotX := s.di }), -- mov DWORD PTR [rbp-0xc],edi
  ([0x89,0x75,0xf0], fun s => { s with slotY := s.si }), -- mov DWORD PTR [rbp-0x10],esi
  ([0x89,0x55,0xec], fun s => { s with slotM := s.d }), -- mov DWORD PTR [rbp-0x14],edx
  ([0x8b,0x45,0xf4], fun s => { s with a := s.slotX }), -- mov eax,DWORD PTR [rbp-0xc]
  ([0x8b,0x4d,0xec], fun s => { s with c := s.slotM }), -- mov ecx,DWORD PTR [rbp-0x14]
  ([0x8b,0x55,0xf0], fun s => { s with d := s.slotY }), -- mov edx,DWORD PTR [rbp-0x10]
  ([0x31,0xd0], fun s => { s with a := s.a ^^^ s.d }), -- xor eax,edx
  ([0x21,0xc8], fun s => { s with a := s.a &&& s.c }), -- and eax,ecx
  ([0x31,0xd0], fun s => { s with a := s.a ^^^ s.d }), -- xor eax,edx
  ([0x89,0x45,0xe8], fun s => { s with result := s.a })] -- mov DWORD PTR [rbp-0x18],eax

def msvcSelect : Program := [
  ([0x44,0x89,0x44,0x24,0x18], fun s => { s with slotM := s.r8 }), -- mov DWORD PTR [rsp+0x18],r8d
  ([0x89,0x54,0x24,0x10], fun s => { s with slotY := s.d }), -- mov DWORD PTR [rsp+0x10],edx
  ([0x89,0x4c,0x24,0x08], fun s => { s with slotX := s.c }), -- mov DWORD PTR [rsp+0x8],ecx
  ([0x48,0x83,0xec,0x38], fun s => { s with sp := s.sp - 56 }), -- sub rsp,0x38
  ([0x8b,0x44,0x24,0x50], fun s => { s with a := s.slotM }), -- mov eax,DWORD PTR [rsp+0x50]
  ([0x8b,0x4c,0x24,0x40], fun s => { s with c := s.slotX }), -- mov ecx,DWORD PTR [rsp+0x40]
  ([0x23,0xc8], fun s => { s with c := s.c &&& s.a }), -- and ecx,eax
  ([0x8b,0xc1], fun s => { s with a := s.c }), -- mov eax,ecx
  ([0x8b,0x4c,0x24,0x50], fun s => { s with c := s.slotM }), -- mov ecx,DWORD PTR [rsp+0x50]
  ([0xf7,0xd1], fun s => { s with c := ~~~s.c }), -- not ecx
  ([0x8b,0x54,0x24,0x48], fun s => { s with d := s.slotY }), -- mov edx,DWORD PTR [rsp+0x48]
  ([0x23,0xd1], fun s => { s with d := s.d &&& s.c }), -- and edx,ecx
  ([0x8b,0xca], fun s => { s with c := s.d }), -- mov ecx,edx
  ([0x0b,0xc1], fun s => { s with a := s.a ||| s.c }), -- or eax,ecx
  ([0x89,0x44,0x24,0x20], fun s => { s with result := s.a })] -- mov DWORD PTR [rsp+0x20],eax

def gccCall (x y m : W) := (run gccSelect {di := x, si := y, d := m}).result
def clangCall (x y m : W) := (run clangSelect {di := x, si := y, d := m}).result
def msvcCall (x y m : W) := (run msvcSelect {c := x, d := y, r8 := m}).result

theorem gcc_select (x y : W) (b : Bool) :
    gccCall x y (BCH.mask b) = BCH.select b x y := by
  change ((y &&& ~~~BCH.mask b) ||| (x &&& BCH.mask b)) = _
  exact BitVec.or_comm _ _

theorem clang_select (x y : W) (b : Bool) :
    clangCall x y (BCH.mask b) = BCH.select b x y := by
  change (((x ^^^ y) &&& BCH.mask b) ^^^ y) = _
  have ones (w : W) : w &&& 4294967295#32 = w := BitVec.and_allOnes
  rw [BCH.select_eq]
  cases b <;> simp [BCH.mask, ones, BitVec.xor_assoc]

theorem msvc_select (x y : W) (b : Bool) :
    msvcCall x y (BCH.mask b) = BCH.select b x y := by rfl

theorem mask_low : ∀ y : B, 0 - (y.setWidth 32 &&& 1) =
    BCH.mask ((y.setWidth 32).getLsbD 0) := by decide +kernel

theorem mask_high : ∀ x : B,
    let t := x.setWidth 32 + x.setWidth 32
    (0 : W) - ((t >>> 8) &&& 1) = BCH.mask (t.getLsbD 8) := by decide +kernel

theorem mask_sar : ∀ x : B,
    ((x.setWidth 32 |>.setWidth 8).signExtend 32).sshiftRight 7 =
    BCH.mask ((x.setWidth 32 + x.setWidth 32).getLsbD 8) := by decide +kernel

theorem double_byte : ∀ x : B, x.setWidth 32 + x.setWidth 32 =
    x.setWidth 32 <<< 1 := by decide +kernel

def gccGF : Program := [
  ([0x44,0x89,0xe2], fun s => { s with d := s.r12 }), -- mov edx,r12d
  ([0x89,0xdf], fun s => { s with di := s.b }), -- mov edi,ebx
  ([0x44,0x89,0xf6], fun s => { s with si := s.r14 }), -- mov esi,r14d
  ([0x41,0xd1,0xec], fun s => { s with r12 := s.r12 >>> 1 }), -- shr r12d,1
  ([0x83,0xe2,0x01], fun s => { s with d := s.d &&& 1 }), -- and edx,0x1
  ([0x44,0x31,0xf7], fun s => { s with di := s.di ^^^ s.r14 }), -- xor edi,r14d
  ([0xf7,0xda], fun s => { s with d := 0 - s.d }), -- neg edx
  ([0xe8,0x38,0xfc,0xff,0xff], fun s => { s with a := gccCall s.di s.si s.d }), -- call 1280 <ct_select32>
  ([0x8d,0x34,0x1b], fun s => { s with si := s.b + s.b }), -- lea esi,[rbx+rbx*1]
  ([0x89,0xf2], fun s => { s with d := s.si }), -- mov edx,esi
  ([0x89,0xf7], fun s => { s with di := s.si }), -- mov edi,esi
  ([0x41,0x89,0xc6], fun s => { s with r14 := s.a }), -- mov r14d,eax
  ([0xc1,0xea,0x08], fun s => { s with d := s.d >>> 8 }), -- shr edx,0x8
  ([0x81,0xf7,0x1d,0x01,0x00,0x00], fun s => { s with di := s.di ^^^ 285 }), -- xor edi,0x11d
  ([0x83,0xe2,0x01], fun s => { s with d := s.d &&& 1 }), -- and edx,0x1
  ([0xf7,0xda], fun s => { s with d := 0 - s.d }), -- neg edx
  ([0xe8,0x1b,0xfc,0xff,0xff], fun s => { s with a := gccCall s.di s.si s.d }), -- call 1280 <ct_select32>
  ([0x89,0xc3], fun s => { s with b := s.a }), -- mov ebx,eax
  ([0x41,0x83,0xed,0x01], fun s => { s with r13 := s.r13 - 1 }), -- sub r13d,0x1
  ([0x75,0xc3], fun s => { s with again := s.r13 != 0 })] -- jne 1630 <gf_multiply+0x20>

def clangGF : Program := [
  ([0x44,0x89,0xef], fun s => { s with di := s.r13 }), -- mov edi,r13d
  ([0x44,0x31,0xff], fun s => { s with di := s.di ^^^ s.r15 }), -- xor edi,r15d
  ([0x44,0x89,0xf2], fun s => { s with d := s.r14 }), -- mov edx,r14d
  ([0x83,0xe2,0x01], fun s => { s with d := s.d &&& 1 }), -- and edx,0x1
  ([0xf7,0xda], fun s => { s with d := 0 - s.d }), -- neg edx
  ([0x44,0x89,0xfe], fun s => { s with si := s.r15 }), -- mov esi,r15d
  ([0xe8,0x2a,0x11,0x00,0x00], fun s => { s with a := clangCall s.di s.si s.d }), -- call 29d0 <ct_select32>
  ([0x41,0x89,0xc7], fun s => { s with r15 := s.a }), -- mov r15d,eax
  ([0x41,0xd1,0xee], fun s => { s with r14 := s.r14 >>> 1 }), -- shr r14d,1
  ([0x42,0x8d,0x34,0x6d,0x00,0x00,0x00,0x00], fun s => { s with si := s.r13 + s.r13 }), -- lea esi,[r13*2+0x0]
  ([0x89,0xf7], fun s => { s with di := s.si }), -- mov edi,esi
  ([0x81,0xf7,0x1d,0x01,0x00,0x00], fun s => { s with di := s.di ^^^ 285 }), -- xor edi,0x11d
  ([0x41,0x0f,0xbe,0xd5], fun s => { s with d := (s.r13.setWidth 8).signExtend 32 }), -- movsx edx,r13b
  ([0xc1,0xfa,0x07], fun s => { s with d := s.d.sshiftRight 7 }), -- sar edx,0x7
  ([0xe8,0x08,0x11,0x00,0x00], fun s => { s with a := clangCall s.di s.si s.d }), -- call 29d0 <ct_select32>
  ([0x41,0x89,0xc5], fun s => { s with r13 := s.a }), -- mov r13d,eax
  ([0x41,0xff,0xcc], fun s => { s with r12 := s.r12 - 1 }), -- dec r12d
  ([0x75,0xc0], fun s => { s with again := s.r12 != 0 })] -- jne 1890 <native_decode_block+0x2a0>

def msvcGF : Program := [
  ([0x44,0x8b,0xc7], fun s => { s with r8 := s.di }), -- mov r8d,edi
  ([0x8b,0xcb], fun s => { s with c := s.b }), -- mov ecx,ebx
  ([0x41,0x83,0xe0,0x01], fun s => { s with r8 := s.r8 &&& 1 }), -- and r8d,0x1
  ([0x33,0xce], fun s => { s with c := s.c ^^^ s.si }), -- xor ecx,esi
  ([0x41,0xf7,0xd8], fun s => { s with r8 := 0 - s.r8 }), -- neg r8d
  ([0x8b,0xd3], fun s => { s with d := s.b }), -- mov edx,ebx
  ([0xe8,0xca,0xee,0xff,0xff], fun s => { s with a := msvcCall s.c s.d s.r8 }), -- call 0x180001a60
  ([0x8d,0x14,0x36], fun s => { s with d := s.si + s.si }), -- lea edx,[rsi+rsi*1]
  ([0xd1,0xef], fun s => { s with di := s.di >>> 1 }), -- shr edi,1
  ([0x44,0x8b,0xc2], fun s => { s with r8 := s.d }), -- mov r8d,edx
  ([0x8b,0xca], fun s => { s with c := s.d }), -- mov ecx,edx
  ([0x41,0xc1,0xe8,0x08], fun s => { s with r8 := s.r8 >>> 8 }), -- shr r8d,0x8
  ([0x81,0xf1,0x1d,0x01,0x00,0x00], fun s => { s with c := s.c ^^^ 285 }), -- xor ecx,0x11d
  ([0x41,0x83,0xe0,0x01], fun s => { s with r8 := s.r8 &&& 1 }), -- and r8d,0x1
  ([0x8b,0xd8], fun s => { s with b := s.a }), -- mov ebx,eax
  ([0x41,0xf7,0xd8], fun s => { s with r8 := 0 - s.r8 }), -- neg r8d
  ([0xe8,0xa8,0xee,0xff,0xff], fun s => { s with a := msvcCall s.c s.d s.r8 }), -- call 0x180001a60
  ([0x8b,0xf0], fun s => { s with si := s.a }), -- mov esi,eax
  ([0x48,0x83,0xed,0x01], fun s => { s with wide := s.wide - 1 }), -- sub rbp,0x1
  ([0x75,0xc1], fun s => { s with again := s.wide != 0 })] -- jne 0x180002b81

inductive Compiler where | gcc | clang | msvc

structure Round where
  x : W
  y : W
  acc : W
  count : Nat
  again : Bool

def step (cc : Compiler) (x y a : W) (count : Nat) : Round :=
  match cc with
  | .gcc =>
    let s := run gccGF {b := x, r12 := y, r14 := a, r13 := BitVec.ofNat 32 count}
    ⟨s.b, s.r12, s.r14, s.r13.toNat, s.again⟩
  | .clang =>
    let s := run clangGF {r13 := x, r14 := y, r15 := a, r12 := BitVec.ofNat 32 count}
    ⟨s.r13, s.r14, s.r15, s.r12.toNat, s.again⟩
  | .msvc =>
    let s := run msvcGF {si := x, di := y, b := a, wide := BitVec.ofNat 64 count}
    ⟨s.si, s.di, s.b, s.wide.toNat, s.again⟩

def expected (x y a : W) (n : Nat) : Round :=
  ⟨BCH.cXT x, y >>> 1, BCH.select (y.getLsbD 0) (a ^^^ x) a, n, n != 0⟩

theorem counter (n : Nat) (hn : n < 8) :
    let w := BitVec.ofNat 32 (n+1) - 1
    let v := BitVec.ofNat 64 (n+1) - 1
    (w.toNat = n ∧ (w != 0) = (n != 0)) ∧ (v.toNat = n ∧ (v != 0) = (n != 0)) := by
  have finite : ∀ i : Fin 8,
      let w := BitVec.ofNat 32 (i.val+1) - 1
      let v := BitVec.ofNat 64 (i.val+1) - 1
      (w.toNat = i.val ∧ (w != 0) = (i.val != 0)) ∧
      (v.toNat = i.val ∧ (v != 0) = (i.val != 0)) := by decide +kernel
  exact finite ⟨n, hn⟩

theorem round (cc : Compiler) (x y : B) (a : W) (n : Nat) (hn : n < 8) :
    step cc (x.setWidth 32) (y.setWidth 32) a (n+1) =
      expected (x.setWidth 32) (y.setWidth 32) a n := by
  obtain ⟨⟨w, wb⟩, ⟨v, vb⟩⟩ := counter n hn
  cases cc
  · dsimp only [step, run, gccGF, List.foldl]
    rw [w, wb, mask_low, mask_high, gcc_select, gcc_select, double_byte, BitVec.xor_comm _ a]
    rfl
  · dsimp only [step, run, clangGF, List.foldl]
    rw [w, wb, mask_low, mask_sar, clang_select, clang_select, double_byte, BitVec.xor_comm _ a]
    rfl
  · dsimp only [step, run, msvcGF, List.foldl]
    rw [v, vb, mask_low, mask_high, msvc_select, msvc_select, double_byte]
    rfl

/-- Require the decoded back edge and remaining counter to agree with
the allotted fuel on every iteration, including the final fall-through. -/
def walk (cc : Compiler) (x y a : W) (count : Nat) : Nat → Option W
  | 0 => if count = 0 then some a else none
  | n + 1 =>
    let r := step cc x y a count
    if r.again = (n != 0) then walk cc r.x r.y r.acc r.count n else none

theorem gf_prefix (cc : Compiler) (x y : B) (a : W) (n : Nat) (hn : n ≤ 8) :
    walk cc (x.setWidth 32) (y.setWidth 32) a n n =
      some (BCH.cRounds (x.setWidth 32) (y.setWidth 32) a n) := by
  induction n generalizing x y a with
  | zero => rfl
  | succ n ih =>
    have shr : ∀ b : B, b.setWidth 32 >>> 1 = (b >>> 1).setWidth 32 := by decide +kernel
    rw [walk, round cc x y a n hn, BCH.cRounds]
    dsimp only [expected]
    rw [if_pos rfl, BCH.xt_width, shr]
    exact ih _ _ _ (by omega)

def gfBlock : Compiler → Program
  | .gcc => gccGF
  | .clang => clangGF
  | .msvc => msvcGF

def selector : Compiler → Program
  | .gcc => gccSelect
  | .clang => clangSelect
  | .msvc => msvcSelect

def multiply (cc : Compiler) (body call : List Nat) (x y : B) : Option B :=
  if body = image (gfBlock cc) ∧ call = image (selector cc) then
    (walk cc (x.setWidth 32) (y.setWidth 32) 0 8 8).map (BitVec.setWidth 8)
  else none

theorem bch_product (cc : Compiler) (body call : List Nat) (x y : B) :
    multiply cc body call x y = some (BCH.mul x y) ↔
      body = image (gfBlock cc) ∧ call = image (selector cc) := by
  unfold multiply
  rw [gf_prefix cc _ _ _ 8 (by decide)]
  simp only [Option.map_some, BCH.gf_eight]
  split <;> simp_all

def nttBlock : Compiler → Program
  | .gcc => gccNTT
  | .clang => clangNTT
  | .msvc => msvcNTT

def setup (cc : Compiler) (s : Regs) (z a b : H) : Regs :=
  match cc with
  | .gcc => {s with L := a, R := b, r9 := z.setWidth 32}
  | .clang => {s with L := a, R := b, b := z.setWidth 32}
  | .msvc => {s with L := a, R := b, bp := z.setWidth 32, r15 := 3329}

theorem ntt_result (cc : Compiler) (s : Regs) (z a b : H) :
    cells (run (nttBlock cc) (setup cc s z a b)) = butterfly z a b := by
  cases cc
  · exact gcc_ntt z a b s
  · exact clang_ntt z a b s
  · exact msvc_ntt z a b s

theorem ntt_bytes (cc : Compiler) (raw : List Nat) (s : Regs) (z a b : PKECoeff) :
    (execute (nttBlock cc) raw (setup cc s (half z) (half a) (half b))).map
        (fun t => ((cells t).1.toNat, (cells t).2.toNat)) =
      some ((pkeButterfly z a b).1.val, (pkeButterfly z a b).2.val) ↔
    raw = image (nttBlock cc) := by
  unfold execute
  split
  · simp only [Option.map_some, ntt_result]
    exact iff_of_true (congrArg some (butterfly_spec z a b)) (by assumption)
  · simp_all

end VCB.Kernels

#print axioms VCB.Kernels.exact_image
#print axioms VCB.Kernels.gcc_fix
#print axioms VCB.Kernels.clang_fix
#print axioms VCB.Kernels.msvc_fix
#print axioms VCB.Kernels.negative_multiplier
#print axioms VCB.Kernels.diff_order
#print axioms VCB.Kernels.clang_difference
#print axioms VCB.Kernels.msvc_reduce
#print axioms VCB.Kernels.gcc_ntt
#print axioms VCB.Kernels.clang_ntt
#print axioms VCB.Kernels.msvc_ntt
#print axioms VCB.Kernels.half_zx
#print axioms VCB.Kernels.product_zx
#print axioms VCB.Kernels.butterfly_spec
#print axioms VCB.Kernels.gcc_select
#print axioms VCB.Kernels.clang_select
#print axioms VCB.Kernels.msvc_select
#print axioms VCB.Kernels.mask_low
#print axioms VCB.Kernels.mask_high
#print axioms VCB.Kernels.mask_sar
#print axioms VCB.Kernels.double_byte
#print axioms VCB.Kernels.counter
#print axioms VCB.Kernels.round
#print axioms VCB.Kernels.gf_prefix
#print axioms VCB.Kernels.bch_product
#print axioms VCB.Kernels.ntt_result
#print axioms VCB.Kernels.ntt_bytes
