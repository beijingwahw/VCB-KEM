import hashlib
import json
from pathlib import Path
from unittest.mock import patch
import unittest

from analysis import bch_trace, loop_lift, pke_lift, pke_trace
from analysis.pke_core_contract import LEAN_THEOREMS, verify
from scripts import verify_qrom


class PKECoreContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checked = json.loads(Path("analysis/results/pke-core-semantics.json").read_bytes())

    def test_checked_certificate_schema_and_domains(self):
        self.assertEqual(self.checked["schema"], "vcb-pke-core-semantics-v3")
        exhaustive = self.checked["python_formula_enumeration"]
        self.assertEqual(exhaustive["reduce_once"]["inputs"], 2 * 3329)
        self.assertEqual(exhaustive["modular_add"]["inputs"], 3329 ** 2)
        self.assertEqual(exhaustive["modular_subtract"]["inputs"], 3329 ** 2)
        self.assertEqual(exhaustive["barrett_reduce"]["inputs"], 3328 ** 2 + 1)
        self.assertEqual(exhaustive["pack12_roundtrip"]["pairs"], 3329 ** 2)
        codec = self.checked["key_codec"]
        self.assertEqual(codec["triples"], 2**24)
        self.assertEqual(codec["python_triples"], codec["triples"])
        self.assertEqual(codec["noncanonical"], 2**24 - 3329**2)
        self.assertEqual(codec["canonical"], exhaustive["pack12_roundtrip"]["pairs"])
        self.assertEqual(codec["distinct_vector_pairs"], 84 * 4 * 128)
        self.assertEqual(codec["full_vector_invalid_slots"], 84 * 4 * 2)
        trace = self.checked["runtime_trace"]
        self.assertEqual(trace["c_barrett_interval_endpoints"], 2 * ((1 << 32) // 3329 + 1))
        self.assertEqual(trace["c_pack12_pairs"], 3329 ** 2)
        self.assertEqual(trace["codec_events_c_python_lean"], 2 * 3329 + 256 + 2048 + 1408 + 1024)

    def test_sources_and_lean_theorems_are_current(self):
        result = verify()
        saved = dict(self.checked)
        del saved["python_formula_enumeration"], saved["runtime_trace"], saved["bch_trace"]
        self.assertEqual(result, saved)
        self.assertEqual(result["lean_theorems"], list(LEAN_THEOREMS))
        self.assertIn("pkeDiv32_sound", LEAN_THEOREMS)
        self.assertIn("pkeBuffer_refines", LEAN_THEOREMS)
        self.assertIn("pkeDot_prefix", LEAN_THEOREMS)
        self.assertIn("pkePack11_roundtrip", LEAN_THEOREMS)

    def test_radius_memory_source_and_game_dependencies(self):
        proof = json.loads(Path("analysis/results/qrom-lean.json").read_bytes())
        for name in ("BCH.Radius.recover_bytes", "BCH.Radius.exact_roots",
                     "BCH.Radius.Memory.from_received", "BCH.Source.scan_sound",
                     "QGame.imperfect_bound", "QGame.planted_bound", "QGame.decaps_sim"):
            self.assertLessEqual(set(proof["checked_axioms"]["VCB." + name]), verify_qrom.STANDARD)
        self.assertEqual(set(proof["included_sha256"]), set(verify_qrom.INCLUDED_SOURCES))
        for group, directory in (("formal_sha256", "formal"), ("included_sha256", "src/vcb_kem")):
            for name, digest in proof[group].items():
                self.assertEqual(hashlib.sha256(Path(directory, name).read_bytes()).hexdigest(), digest)

    def test_stale_included_units_and_recovery_modules_fail_closed(self):
        path = Path("analysis/results/qrom-lean.json")
        for group, names in (("formal_sha256", verify_qrom.BCH_MODULES),
                             ("included_sha256", verify_qrom.INCLUDED_SOURCES)):
            for name in names:
                report = json.loads(path.read_bytes())
                report[group][name] = "0" * 64
                with self.subTest(name=name), patch("analysis.pke_core_contract.json.loads",
                                                   return_value=report):
                    with self.assertRaisesRegex(ValueError, "stale"):
                        verify()

    def test_extracted_functions_and_arithmetic_proofs(self):
        self.assertEqual(self.checked["source_extraction"], {**pke_lift.verify(), **loop_lift.verify()})
        self.assertEqual(len(self.checked["source_extraction"]["c_functions"]), 7)
        self.assertIn("pkeSource_divmod", LEAN_THEOREMS)
        self.assertIn("pkeSource_add_sub", LEAN_THEOREMS)

    def test_extraction_detects_semantic_changes_and_unsupported_syntax(self):
        c = pke_trace.C_SOURCE.read_text(encoding="utf8")
        py = Path("src/vcb_kem/ring.py").read_text(encoding="utf8")
        lean = pke_trace.PKE.read_text(encoding="utf8")
        pke_lift.check_block(c, py, lean)
        for original, changed in (
            ("1290167u", "1290168u"),
            ("return 0u - bit;", "return 0u + bit;"),
            ("((uint64_t)value * Q_BARRETT_MU) >> 32", "((uint64_t)value * Q_BARRETT_MU) >> 31"),
            ("return 0u - bit;", "if (bit) return 1u; return 0u;"),
            ("return 0u - bit;", "return 0u ^ bit;"),
        ):
            with self.subTest(change=changed), self.assertRaises(ValueError):
                pke_lift.check_block(c.replace(original, changed), py, lean)
        for mutated in (py.replace("(x - y) % Q", "(x + y) % Q"),
                        py.replace("zip(a, b)", "zip(a, a)")):
            with self.assertRaises(ValueError):
                pke_lift.check_block(c, mutated, lean)

    def test_scheduled_ntt_and_decoder_results_are_kernel_checked(self):
        proof = json.loads(Path("analysis/results/qrom-lean.json").read_bytes())
        self.assertEqual(list(proof["checked_axioms"]), ["VCB." + s for s in verify_qrom.THEOREMS])
        for name in ("NTT.source_zetas", "NTT.inverse_tables", "NTT.forward_shift",
                     "NTT.roundtrip", "NTT.ntt_convolution", "NTT.buffer_convolution",
                     "BCH.scatter_prefix", "BCH.source_product", "BCH.table_horner",
                     "BCH.locator_safe", "BCH.locator_prefix", "BCH.correction_prefix",
                     "BCH.encoder_row", "BCH.decode_eq", "BCH.accepted_checks", "BCH.rejected_zero"):
            self.assertIn(name, self.checked["lean_theorems"])
            self.assertLessEqual(set(proof["checked_axioms"]["VCB." + name]), verify_qrom.STANDARD)

    def test_changed_table_or_gf_loop_is_rejected(self):
        c = pke_trace.C_SOURCE.read_text(encoding="utf8")
        other = (bch_trace.PKG / "_bch_native.c").read_text(encoding="utf8")
        py = (bch_trace.PKG / "bch.py").read_text(encoding="utf8")
        params = (bch_trace.PKG / "params.py").read_text(encoding="utf8")
        lean = Path("formal/NTT.lean").read_text(encoding="utf8")
        with self.assertRaises(ValueError):
            loop_lift.check(lean, loop_lift.twiddles(c.replace("1729u", "1728u", 1)))
        for copies, python in (
                ([c.replace("left ^ 0x11du", "left ^ 0x11bu"), other], py),
                ([c, other.replace("right >>= 1", "right >>= 2")], py),
                ([c, other], py.replace("right >>= 1", "right >>= 2"))):
            with self.assertRaises(ValueError):
                loop_lift.gf_block(copies, python, params)

    def test_bch_event_distribution_and_digest(self):
        result = self.checked["bch_trace"]
        words = bch_trace.cases()
        rows, flags = bch_trace.python_events(words)
        self.assertEqual(flags, [True, True, True, False, False])
        self.assertEqual(flags, result["accepted"])
        self.assertEqual(result["cases"], len(words))
        self.assertEqual(result["gf_products"], 256**2)
        counts = dict(S=64, D=32*32, T=32*33, L=32, R=255*33, H=255, C=255,
                      E=131, F=255, O=16, V=1)
        self.assertEqual(result["counts"], {"G": 256, **{k: len(words)*v for k, v in counts.items()}})
        self.assertEqual(result["events"], len(rows))
        self.assertEqual(result["events_sha256"],
                         hashlib.sha256(("\n".join(rows)+"\n").encode()).hexdigest())

    def test_missing_decoder_sites_are_fatal(self):
        for name in bch_trace.SOURCES:
            text = (bch_trace.PKG / name).read_text(encoding="utf8")
            self.assertIn("decode_validated", bch_trace.instrument(text))
            with self.assertRaisesRegex(ValueError, "BCH event"):
                bch_trace.instrument(text.replace("root_count += root_flags[location];", ""))

    def test_runtime_trace_counts_and_python_replay(self):
        trace = self.checked["runtime_trace"]
        cases = pke_trace.vectors()
        self.assertEqual(trace["cases"], len(cases))
        lines = pke_trace.python_events(cases)
        per_case = dict(F=1792, f=1792, I=896, i=896, M=128, m=128, S=256, D=255, R=1)
        self.assertEqual(trace["events"], len(lines))
        self.assertEqual(trace["counts"], {k: n*len(cases) for k, n in per_case.items()})

    def test_rejects_wrong_or_missing_intermediate_store(self):
        for altered in ([], ["F 128 1729 0 1"], ["F 128 1729 0 0"] * 2):
            with self.assertRaises(ValueError):
                pke_trace.compare(["F 128 1729 0 0"], altered, "test")

    def test_missing_instrumentation_site_is_fatal(self):
        source = pke_trace.C_SOURCE.read_text(encoding="utf8")
        with self.assertRaises(ValueError):
            pke_trace.instrument(source.replace("3303u * output[index]", "3302u * output[index]"))

    def test_axiom_free_and_untrusted_output(self):
        line = "'VCB.pkeDiv32_sound' does not depend on any axioms"
        names = ("pkeDiv32_sound",)
        self.assertEqual(verify_qrom.dependencies(line, names), {"VCB.pkeDiv32_sound": []})
        for bad in ("", line + "\n" + line, "junk " + line, line + " [sorryAx]",
                    "'VCB.pkeDiv32_sound' depends on axioms: [sorryAx]"):
            with self.assertRaises(ValueError):
                verify_qrom.dependencies(bad, names)


if __name__ == "__main__":
    unittest.main()
