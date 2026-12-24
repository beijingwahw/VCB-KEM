import Std

/-! Finite public test-vector measurements. The Python replay checks the CSV
and reference outputs. Lean checks the emitted integer summaries only. -/
set_option autoImplicit false
namespace VCB.SideChannel

def permutationBudget : Nat := 4000

-- BEGIN timing witness
-- windows-msvc bch CSV 654a9d33fef7be25a8d8da555f549a2a493030b4e51be5975289ef4778a4a751 JSON 93de909caa1e001d4325db6799e2ddb9d9a6c771b806302b5e69adf7fddd66e4
-- windows-msvc pke CSV c92f4fe1e28a7f061afb243c27defa8902b9419332777ae8124ad456da34b292 JSON 9f08bbc746e31e7e135409db5d42b654a9a67e4c73e0f45de80349575c8eb651
-- linux-gcc bch CSV f3ebfe89df9f541bd45e9bd93632095e7076a9f1f61665572e5e4042591e6e19 JSON 99d19f70e0326489cc3a716bdaffb956328f72b69eef724bd641e12e50a83f39
-- linux-gcc pke CSV b4724cff893942a386f4d41d3e7bd3b23696e29e859fa3fe8778748d87811f5f JSON 4e7f6e35cf3f4b1fb15e5966e7aafe67208416f0cd7c3bdd2b763a00ec6eaf0f
-- linux-clang bch CSV 3d81b1dee5870aaec21f7734af9e03fc6004fd5f534af4d829331859aaceb3c8 JSON eacae43331f3a297b96f00a467bc4adb0baf48df24ccbc341c7d469ded214e26
-- linux-clang pke CSV 6b1439cb1023713d76074166997d2358781b431bc0ad7091bd82e007469c316a JSON 1b0b97b19f8d53d501e13fade10998289afa26f4a2f57c2e9aea79de0da9dae9
def bchSamples : List (Nat × Nat × Nat × Nat) := [
  (128, 1611500, 218935000, 2210600),
  (128, 1609900, 219490000, 2051800),
  (128, 1609900, 218879000, 1943900),
  (128, 1605100, 218456100, 2035800),
  (128, 1612200, 218450400, 1929200),
  (128, 1608900, 219635600, 2518400),
  (128, 1606400, 220351100, 3040200),
  (128, 1609600, 219235600, 1942100),
  (128, 1566863, 222548908, 2211636),
  (128, 1571184, 222023533, 2205051),
  (128, 1585260, 224602439, 2313676),
  (128, 1581036, 222656564, 2331173),
  (128, 1589691, 223889140, 2264913),
  (128, 1569600, 222833780, 2283142),
  (128, 1567876, 222226631, 2359097),
  (128, 1571058, 221409596, 2333756),
  (128, 1469971, 201176522, 1968714),
  (128, 1467582, 199990582, 1938155),
  (128, 1475176, 200112251, 1922009),
  (128, 1447497, 199778492, 1843082),
  (128, 1484709, 199816302, 2046720),
  (128, 1465632, 201303788, 2579539),
  (128, 1473278, 200040132, 2110330),
  (128, 1468207, 199610024, 2023684)]
def pkeSamples : List (Nat × Nat × Nat × Nat) := [
  (128, 4131700, 550665200, 6935600),
  (128, 4101600, 550476900, 5668400),
  (128, 4069700, 547753600, 5097200),
  (128, 4122100, 548538600, 4920700),
  (128, 4116900, 546756200, 5033100),
  (128, 4075200, 548257900, 5142600),
  (128, 4106900, 550469400, 5920000),
  (128, 3937024, 536377967, 5248115),
  (128, 3915911, 532053196, 5672899),
  (128, 3884552, 533211380, 5673087),
  (128, 3913628, 538280242, 6574497),
  (128, 3959723, 534982163, 5051355),
  (128, 3940625, 536286326, 5179244),
  (128, 3878871, 533059205, 5260961),
  (128, 4056912, 539705190, 4811756),
  (128, 4030105, 543977978, 5205998),
  (128, 4063020, 543029763, 6260540),
  (128, 4049904, 537860063, 4677092),
  (128, 4041025, 539381921, 5119836),
  (128, 4017566, 543584325, 5287866),
  (128, 4033426, 540004371, 5114945)]
def mismatchCounts : List Nat := [0, 0, 0, 0, 0, 0]
def holmFamilies : List (List (Nat × Nat)) := [
  [(1722, 4001), (2309, 4001), (3437, 4001)],
  [(1074, 4001), (1901, 4001), (2616, 4001), (3169, 4001), (3650, 4001), (3857, 4001)],
  [(1201, 4001), (1813, 4001), (2166, 4001), (2329, 4001), (3844, 4001), (3853, 4001)],
  [(784, 2352), (957, 2352), (2402, 2402)],
  [(682, 4001), (1469, 4001), (2056, 4001), (2415, 4001), (2648, 4001), (3309, 4001)],
  [(1010, 4001), (1206, 4001), (1452, 4001), (2537, 4001), (2678, 4001), (3926, 4001)],
  [(1528, 4001), (1965, 4001), (3952, 4001)],
  [(1415, 4001), (1584, 4001), (1626, 4001), (1976, 4001), (3153, 4001), (3528, 4001)],
  [(427, 2562), (494, 2562), (1304, 4001), (1396, 4001), (3592, 4001), (3626, 4001)]]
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
