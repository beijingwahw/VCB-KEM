import math
import unittest

from analysis.ind_cca_bound import D_ENV_LOG2, Queries, evaluate


class INDCCABoundTests(unittest.TestCase):
    def test_implicit_query_accounting(self):
        queries = Queries(q_d=7, q_rs=3, q_x=4)
        self.assertEqual((queries.total_g, queries.total_h), (16, 8))
        self.assertEqual(queries.total_j, 7)
        self.assertEqual((queries.total_rs, queries.total_x), (5, 1664))
        with self.assertRaises(ValueError):
            Queries(q_d=-1)
        with self.assertRaises(ValueError):
            Queries(q_x=-1)

    def test_zero_cpa_and_correctness_known_answers(self):
        queries = Queries()
        self.assertEqual((queries.total_rs, queries.total_x), (2, 904))
        expected_seed = 6 * 2**-256 + 3620 / math.sqrt(2**256 - 3)
        self.assertAlmostEqual(queries.seed_error, expected_seed)
        result = evaluate(-math.inf, -math.inf, queries)
        expected_ow = 2 * expected_seed + 2**-256
        self.assertEqual(result["rom_bound"]["ow_cpa_input"], expected_ow)
        qrom = result["qrom_bound"]
        self.assertEqual(qrom["reject_seed_term"], 0.0)
        self.assertEqual(qrom["correctness_term"], 0.0)
        self.assertEqual(qrom["seed_collision_error"], 6 * 2**-256)
        self.assertAlmostEqual(qrom["seed_o2h_error"], 3620 / math.sqrt(2**256 - 3))
        self.assertAlmostEqual(qrom["ow_cpa_term"], 6 * math.sqrt(expected_ow))
        self.assertAlmostEqual(qrom["bound"]["value"], 6 * math.sqrt(expected_ow))
        self.assertNotIn("qrom_collision_term", qrom)

    def test_direct_ow_excludes_pco_correctness(self):
        queries = Queries()
        result = evaluate(D_ENV_LOG2, -math.inf, queries)
        self.assertAlmostEqual(
            result["qrom_bound"]["ow_cpa_input"],
            2 * queries.seed_error + 2**-256,
        )
        self.assertIn("Direct-message", result["qrom_bound"]["ow_convention"])

    def test_seed_error_enters_wire_cpa(self):
        queries = Queries(q_rs=1, q_x=2)
        self.assertEqual((queries.total_rs, queries.total_x), (3, 906))
        expected_seed = 6 * 2**-256 + 3630 / math.sqrt(2**256 - 3)
        self.assertAlmostEqual(queries.seed_error, expected_seed)
        result = evaluate(-math.inf, -math.inf, queries)
        self.assertEqual(result["qrom_bound"]["wire_cpa_input"], queries.seed_error)
        self.assertAlmostEqual(result["qrom_bound"]["ow_cpa_input"], 2 * expected_seed + 2**-256)

    def test_h_queries_update_joint_and_seed_budgets(self):
        queries = Queries(q_h=1000)
        self.assertEqual((queries.total_g, queries.total_h), (1002, 1001))
        self.assertEqual(queries.total_x, 108904)
        result = evaluate(D_ENV_LOG2, -128.0, queries)
        baseline = evaluate(D_ENV_LOG2, -128.0, Queries())
        self.assertGreater(result["qrom_bound"]["ow_cpa_term"], baseline["qrom_bound"]["ow_cpa_term"])
        self.assertNotIn("Q_C", result["total_queries"])

    def test_current_trivial_inputs_cannot_be_presented_as_security(self):
        result = evaluate(0.0, -1.0, Queries(q_d=1))
        self.assertGreaterEqual(result["rom_bound"]["bound"]["value"], 0.5)
        self.assertGreaterEqual(result["qrom_bound"]["bound"]["value"], 0.5)
        self.assertFalse(result["rom_bound"]["bound"]["nontrivial_under_half_advantage_convention"])

    def test_conditional_dfr_square_root(self):
        result = evaluate(D_ENV_LOG2, -128.0, Queries())
        self.assertAlmostEqual(
            result["qrom_bound"]["correctness_term"],
            8 * 2 ** (D_ENV_LOG2 / 2),
        )
        self.assertLess(result["qrom_bound"]["bound"]["value"], 0.5)


if __name__ == "__main__":
    unittest.main()
