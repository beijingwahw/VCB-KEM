import Std

/-! Finite public test-vector measurements. The Python replay checks the CSV
and reference outputs. Lean checks the emitted integer summaries only. -/
set_option autoImplicit false
namespace VCB.SideChannel

def permutationBudget : Nat := 4000

-- BEGIN timing witness
-- windows-msvc bch CSV 0dcf6c67e5a426ca15696f5588738151a4c4d0c4037cce579fed845d69c1b938 JSON 144f15211ec5864a898d0ed3779f4a2bf5b50cead498c5011d0b6378d2776ece
-- windows-msvc pke CSV d2bdc49d47ad86b3835ea2a8b8fc74d4af860e70b21e651d9e760b84530986e4 JSON 9d1093c53211f460cd865197f3a972e4c3084300af92fa35f0756e68c3c8f680
-- linux-gcc bch CSV fcf037f7c81693043b7bf92797dde19a3b82cffda4fcabad6d8eebbb807c6e40 JSON ebedf8c2b0fc05fb453634c0b31b7e61ca2bbdd02fd532d9cf45a05a1c05c0d5
-- linux-gcc pke CSV ecc0479d2df39170175fb2c452d180b39cd4a29c23c734b59db39e45ac15dfa9 JSON 7803bfbc9ab9dc31b0bff3e0e0c04431c5114d16d95e4fdd9a846d4c718583fd
-- linux-clang bch CSV 98cfc448a3f39f7d8941f9181c45db13e1f280ac3562bce5ebdc36fe41582790 JSON 05544c7a57286c1624a04ea1e3898098cdf46267231a622eab9e08bc53a15747
-- linux-clang pke CSV 5572e797ffcad59858e88e2b1804c4447e3968bfa4fbd73e4f841cfc1a0cfeb8 JSON 81cacb704e46aed50a686d7b5fd6f9f3684af3d37cafc84d21c7ded2c9cf1c44
def bchSamples : List (Nat × Nat × Nat × Nat) := [
  (128, 1591200, 219317100, 2189400),
  (128, 1581700, 220158600, 2389500),
  (128, 1597100, 219759100, 2149600),
  (128, 1610800, 219184100, 2428500),
  (128, 1609100, 219569300, 2188500),
  (128, 1580700, 219968200, 2222900),
  (128, 1589900, 218367500, 1930600),
  (128, 1582500, 219297200, 2157200),
  (128, 1567781, 218872762, 2109760),
  (128, 1589192, 219054901, 1943545),
  (128, 1574879, 218343860, 2008003),
  (128, 1567624, 220336757, 2291341),
  (128, 1565522, 218596323, 2041592),
  (128, 1578483, 218749630, 1993909),
  (128, 1569472, 219117046, 2112536),
  (128, 1547887, 218918133, 2113741),
  (128, 1710031, 233575168, 2189053),
  (128, 1715801, 233888034, 2393474),
  (128, 1719090, 232375170, 2155372),
  (128, 1713445, 233590732, 2386766),
  (128, 1716404, 233432069, 2233557),
  (128, 1700988, 231494552, 2194581),
  (128, 1717812, 232318586, 2179751),
  (128, 1716142, 235913248, 2980479)]
def pkeSamples : List (Nat × Nat × Nat × Nat) := [
  (128, 4065300, 539911700, 4838200),
  (128, 4056000, 545173500, 5191100),
  (128, 4058700, 540702100, 5662100),
  (128, 4042800, 542584300, 5107000),
  (128, 4085800, 548332100, 6083700),
  (128, 4053900, 544606100, 5141900),
  (128, 4051700, 546617300, 5939800),
  (128, 3927511, 526126647, 4823933),
  (128, 3933647, 526051224, 5102305),
  (128, 3894220, 526639723, 5578942),
  (128, 3904564, 526969409, 4817806),
  (128, 3933927, 526043853, 4697426),
  (128, 3932517, 528857347, 5156848),
  (128, 3906391, 527564234, 6240717),
  (128, 4063845, 550830458, 6244774),
  (128, 4137200, 551246957, 5572149),
  (128, 4088616, 552391825, 5033024),
  (128, 4085234, 551443259, 5822739),
  (128, 4121146, 552189837, 5624015),
  (128, 4083834, 557392860, 6834391),
  (128, 4097174, 551950073, 6771786)]
def mismatchCounts : List Nat := [0, 0, 0, 0, 0, 0]
def holmFamilies : List (List (Nat × Nat)) := [
  [(779, 2337), (2879, 4001), (3837, 4001)],
  [(1022, 4001), (1136, 4001), (1849, 4001), (2726, 4001), (3135, 4001), (3217, 4001)],
  [(4, 24), (98, 490), (105, 490), (257, 771), (987, 1974), (2921, 2921)],
  [(2544, 4001), (2626, 4001), (3806, 4001)],
  [(1119, 4001), (2292, 4001), (2985, 4001), (3144, 4001), (3238, 4001), (3538, 4001)],
  [(1114, 4001), (2778, 4001), (2808, 4001), (3457, 4001), (3869, 4001), (3908, 4001)],
  [(472, 1416), (1504, 3008), (2910, 3008)],
  [(131, 786), (839, 4001), (916, 4001), (1273, 4001), (3331, 4001), (3601, 4001)],
  [(273, 1638), (2154, 4001), (2707, 4001), (2847, 4001), (3326, 4001), (3439, 4001)]]
-- END timing witness

def rows (xs : List (Nat × Nat × Nat × Nat)) : Nat :=
  (xs.map Prod.fst).sum

def bounded (s : Nat × Nat × Nat × Nat) : Bool :=
  let (n, lo, total, hi) := s
  n == 128 && 0 < lo && n * lo ≤ total && total ≤ n * hi

-- Each pair contains the add-one numerator and its adjusted numerator.
def holm : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (p, q) :: rest, previous, adjusted =>
    (0 < p) && (previous ≤ p) && (p ≤ permutationBudget + 1) &&
    (q == min (permutationBudget + 1) (max adjusted ((rest.length + 1) * p))) &&
    holm rest p q

theorem record_counts :
    bchSamples.length = 24 ∧ pkeSamples.length = 21 ∧
    rows bchSamples = 3072 ∧ rows pkeSamples = 2688 := by decide

theorem total_records : rows bchSamples + rows pkeSamples = 5760 := by decide

theorem p_value_resolution : permutationBudget + 1 = 4001 := by decide

theorem semantic_outputs_ok : mismatchCounts = [0, 0, 0, 0, 0, 0] := by decide

theorem sample_bounds : (bchSamples ++ pkeSamples).all bounded = true := by decide

theorem holm_consistent :
    holmFamilies.map List.length = [3, 6, 6, 3, 6, 6, 3, 6, 6] ∧
    holmFamilies.all (fun family => holm family 0 0) = true := by decide

inductive EvidenceStatus where
  | diagnosticOnly

def status : EvidenceStatus := .diagnosticOnly

theorem status_is_diagnostic : status = EvidenceStatus.diagnosticOnly := by rfl

end VCB.SideChannel

#print axioms VCB.SideChannel.record_counts
#print axioms VCB.SideChannel.total_records
#print axioms VCB.SideChannel.p_value_resolution
#print axioms VCB.SideChannel.semantic_outputs_ok
#print axioms VCB.SideChannel.sample_bounds
#print axioms VCB.SideChannel.holm_consistent
#print axioms VCB.SideChannel.status_is_diagnostic
