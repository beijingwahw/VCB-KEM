"""Public finite cross-language replay and guards for the v0.5 game report."""

import copy
import hashlib
import json
import struct
import unittest
from unittest.mock import patch

from analysis import implementation_contract as wrapper, v5_game_contract as game
from scripts import verify_platform, verify_qrom


class GameReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs, cls.fields = game.fixture()
        cls.report = json.loads((game.ROOT / "analysis/results/qrom-lean.json").read_bytes())

    def test_kernel_images_every_byte_and_permissions(self):
        from analysis import native_kernels as k
        images = k.images(k.LEAN.read_text(encoding="utf8"))
        self.assertEqual((len(images), sum(map(len, images.values()))), (10, 687))
        for compiler in ("gcc", "clang", "msvc"):
            for module in ("pke", "bch"):
                # Synthetic read-only fixtures, never loaded or run.
                raw = bytearray(0x8000)
                if compiler == "msvc":
                    raw[:2] = b"MZ"
                    struct.pack_into("<I", raw, 60, 128)
                    struct.pack_into("<4sHH12xH2xH", raw, 128, b"PE\0\0", 0x8664, 1, 240, 0x20b)
                    struct.pack_into("<8sIIII12xI", raw, 392, b".text", 0x7000, 0x1000,
                                     0x7000, 0x400, 0x60000020)
                    permission, mask = 431, 0x80
                else:
                    k.HEADER.pack_into(raw, 0, b"\x7fELF\x02\x01\x01", 3, 62, 1, 0,
                                       64, 0, 0, 64, 56, 1, 64, 0, 0)
                    k.SEGMENT.pack_into(raw, 64, 1, 5, 0, 0, 0, len(raw), len(raw), 1)
                    permission, mask = 68, 2
                ranges = []
                for name, (cc, mod, addr, _, size) in k.BLOCKS.items():
                    if (cc, mod) == (compiler, module):
                        pos = addr - (0xc00 if compiler == "msvc" else 0)
                        raw[pos:pos+size] = images[name]
                        ranges.extend(range(pos, pos+size))
                good = k.sha(raw)
                self.assertEqual(k.attest(raw, compiler, module, good), k.expected(compiler, module, good))
                with self.assertRaisesRegex(ValueError, "digest"):
                    k.attest(raw, compiler, module, "0" * 64)
                for i in ranges:
                    raw[i] ^= 1
                    with self.assertRaises(ValueError):
                        k.attest(raw, compiler, module, k.sha(raw))
                    raw[i] ^= 1
                raw[permission] ^= mask
                with self.assertRaisesRegex(ValueError, "permissions"):
                    k.attest(raw, compiler, module, k.sha(raw))

    def test_native_kernels_bind_compiler_and_proof(self):
        from analysis import native_kernels as k
        base = k.contract()
        self.assertFalse(base["full_native_equivalence"])
        outer = {"security_obligations": {"native_kernels": base}}
        core = {"native_kernels": base}
        reports = {}
        for target in verify_platform.TARGETS:
            binaries = {m: k.sha((target + m).encode()) for m in ("pke", "bch")}
            blocks = {m: k.expected(target.split("-")[1], m, d) for m, d in binaries.items()}
            reports[target] = {"binaries": binaries, "native_kernels": blocks}
        verify_platform.bind_kernels(reports, self.report, outer, core)
        proof = copy.deepcopy(self.report)
        del proof["checked_axioms"]["VCB.Kernels.bch_product"]
        with self.assertRaises(RuntimeError):
            verify_platform.bind_kernels(reports, proof, outer, core)
        for target in verify_platform.TARGETS:
            for module in ("pke", "bch"):
                altered = copy.deepcopy(reports)
                altered[target]["native_kernels"][module]["blocks"].popitem()
                with self.assertRaises(RuntimeError):
                    verify_platform.bind_kernels(altered, self.report, outer, core)

    def test_validator_elf_symbol_and_every_byte(self):
        from analysis import amd64_validation as elf
        # A file-layout fixture only. It is never loaded or executed.
        raw = bytearray(1024)
        image = elf.image()
        elf.HEADER.pack_into(raw, 0, b"\x7fELF\x02\x01\x01", 3, 62, 1, 0,
                             64, 128, 0, 64, 56, 1, 64, 4, 0)
        elf.SEGMENT.pack_into(raw, 64, 1, 5, 512, 0x1200, 0, 90, 90, 1)
        names = b"\0" + elf.SYMBOL + b"\0"
        raw[800:800+len(names)] = names
        elf.SECTION.pack_into(raw, 192, 0, 1, 6, 0x1200, 512, 90, 0, 0, 1, 0)
        elf.SECTION.pack_into(raw, 256, 0, 2, 0, 0, 640, 48, 3, 2, 8, 24)
        elf.SECTION.pack_into(raw, 320, 0, 3, 0, 0, 800, len(names), 0, 0, 1, 0)
        elf.SYMENT.pack_into(raw, 664, 1, 2, 0, 1, 0x1200, 90)
        raw[512:602] = image
        self.assertEqual(elf.extract(raw), (0x1200, 512, image))
        self.assertFalse(elf.attest(raw, elf.sha(raw))["full_native_equivalence"])
        with self.assertRaisesRegex(ValueError, "loaded ELF digest"):
            elf.attest(raw, "0" * 64)
        for offset in range(512, 602):
            wrong = raw.copy()
            wrong[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaisesRegex(ValueError, "instruction stream"):
                elf.attest(wrong, elf.sha(wrong))
        for offset in (0, 4, 18, 68, 72, 200, 668, 670, 680, 801):
            wrong = raw.copy()
            wrong[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                elf.extract(wrong)
        with self.assertRaisesRegex(ValueError, "file extent"):
            elf.extract(raw[:319])

    def test_validator_binding_has_a_single_binary_scope(self):
        from analysis import amd64_validation as elf
        base = elf.contract()
        outer = {"security_obligations": {"amd64_validator": base}}
        core = {"amd64_validator": base}
        reports = {name: {} for name in verify_platform.TARGETS}
        evidence = dict(base, elf_sha256="a" * 64, symbol_address=0x1dc0, file_offset=0x1dc0)
        reports["linux-gcc"] = {"binaries": {"pke": "a" * 64}, "amd64_validator": evidence}
        for report in reports.values():
            report["native_table"] = {
                name: {"accepted_controls": 2, "single_rejections": 86016}
                for name in ("encrypt", "decrypt")
            }
        verify_platform.bind_validator(reports, self.report, outer, core)
        changed = copy.deepcopy(reports)
        changed["windows-msvc"]["native_table"]["decrypt"]["single_rejections"] -= 1
        with self.assertRaisesRegex(RuntimeError, "incomplete native table"):
            verify_platform.bind_validator(changed, self.report, outer, core)
        for field in ("elf_sha256", "code_sha256", "file_offset", "symbol_address", "lean_sha256"):
            changed = copy.deepcopy(reports)
            changed["linux-gcc"]["amd64_validator"][field] = None
            with self.subTest(field=field), self.assertRaisesRegex(RuntimeError, "validator differs"):
                verify_platform.bind_validator(changed, self.report, outer, core)
        proof = copy.deepcopy(self.report)
        del proof["checked_axioms"][elf.PREFIX + "returned"]
        with self.assertRaisesRegex(RuntimeError, "unbound validator"):
            verify_platform.bind_validator(reports, proof, outer, core)
        reports["linux-clang"]["amd64_validator"] = evidence
        with self.assertRaisesRegex(RuntimeError, "different target"):
            verify_platform.bind_validator(reports, self.report, outer, core)

    def test_current_binary_and_python_against_lean_replay(self):
        witness = game.describe(self.inputs, self.fields)
        self.assertEqual(witness, self.report["v5_game_replay"])
        self.assertEqual(witness["hash_frames"], 883)
        self.assertEqual(len(self.fields["ct"]), 1576)
        self.assertEqual(len(self.fields["secret"]), 84 * 4 * 384)
        self.assertEqual(len(self.fields["ek"]), len(self.fields["secret"]) + 32)

    def test_all_preimages_and_matrix_prefixes(self):
        lines = self.inputs.splitlines()
        seen = set()
        matrix = set()
        for a, b in zip(lines[3::2], lines[4::2], strict=True):
            frame = bytes(map(int, a.split()))
            result = bytes(map(int, b.split()))
            self.assertNotIn(frame, seen)
            seen.add(frame)
            if frame.startswith((game.V4 + b"X", game.V5 + b"KDF", game.V5 + b"J")):
                self.assertEqual(result, hashlib.shake_256(frame).digest(len(result)))
            else:
                self.assertTrue(frame.startswith((game.V4 + b"H", game.V4 + b"G", game.V5 + b"Hek")))
                self.assertEqual(result, hashlib.sha3_256(frame).digest())
            if frame.startswith(game.V4 + b"X\x01A"):
                self.assertEqual(len(result), 768)
                matrix.add(tuple(frame[-2:]))
                words = int.from_bytes(result, "little")
                self.assertGreaterEqual(sum(((words >> i) & 4095) < 3329
                                            for i in range(0, 768 * 8, 12)), 256)
        self.assertEqual(matrix, {(i, j) for i in range(4) for j in range(4)})

    def test_implicit_rejection_even_when_message_recovers(self):
        f = self.fields
        self.assertEqual(f["honest.message"], f["changed.message"])
        self.assertEqual(f["changed.regenerated"], f["ct"])
        self.assertEqual(f["zero.message"], bytes(32))
        for case in game.CASES:
            arm = ".valid" if case == "honest" else ".reject"
            self.assertEqual(f[case + ".selected"], f[case + arm])
            self.assertNotEqual(f[case + ".valid"], f[case + ".reject"])

    def test_output_must_match_every_field_and_length(self):
        output = bytearray(b"".join(self.fields.values()))
        game.compare(self.fields, output)
        offset = 0
        for name, field in self.fields.items():
            output[offset] ^= 1
            with self.subTest(field=name), self.assertRaisesRegex(ValueError, "Lean " + name):
                game.compare(self.fields, output)
            output[offset] ^= 1
            offset += len(field)
        for changed in (output + b"\0", output[:-1]):
            with self.assertRaises(ValueError):
                game.compare(self.fields, changed)

    def test_concrete_game_declarations_and_obligations(self):
        contract = wrapper.verify()
        self.assertEqual(contract["games"]["replay_sha256"], game.checked(self.report))
        self.assertEqual(contract["games"]["shake_games"], ["labelGame", "sampled", "valid", "fixed"])
        self.assertEqual(contract["games"]["uniform_sampler"]["block_size_round"], 1607)
        self.assertEqual(contract["games"]["uniform_sampler"]["state_bits"], 1600)
        self.assertEqual(contract["games"]["mlwe"], {
            "columns": 84, "shared_ephemeral_rows": 88, "joint_steps": 1})
        self.assertEqual(contract["security_obligations"]["theorem"], "VCB.QGame.Joint.V5.Loop.loop_bound")
        for item in ("mlwe", "coins", "seed", "matrix", "adaptive", "xof"):
            self.assertTrue(contract["security_obligations"][item])
        for mod in game.MODULES:
            names = verify_qrom.MODULES[mod]
            for name in names:
                used = self.report["checked_axioms"]["VCB." + name]
                self.assertLessEqual(set(used), verify_qrom.STANDARD)
                self.assertEqual(used, contract["games"]["checked_axioms"][mod][name])

    def test_adaptive_route_certificate(self):
        outer = json.loads((game.ROOT / "analysis/results/pure-public-v5-contract.json").read_bytes())
        core = json.loads((game.ROOT / "analysis/results/pke-core-semantics.json").read_bytes())
        route = outer["games"]["adaptive_route"]
        self.assertEqual(route["prefix_loss"], "pre/2^256")
        self.assertEqual(route["failure"], "tableCost")
        self.assertEqual(route["stages"], ["prefixIdeal", "sampling", "setValid", "setReject", "install"])
        for field, name in (("bound", "program_bound"), ("functional", "functional_closure")):
            self.assertEqual(route[field], outer["security_obligations"][name])
            self.assertIn(route[field], self.report["checked_axioms"])
        for module in ("V5Packed.lean", "V5Adaptive.lean", "V5ConcreteClosure.lean",
                       "V5Binary.lean", "V5ByteAPI.lean", "V5ByteGame.lean", "V5RowFailure.lean",
                       "V5Validation.lean", "V5KeyMemory.lean", "V5Accumulator.lean",
                       "V5Slices.lean", "V5DecodedGame.lean", "V5KeySource.lean"):
            checked = outer["games"]["checked_axioms"][module]
            self.assertEqual(set(checked), set(verify_qrom.MODULES[module]))
            for name in checked:
                self.assertIn(name, core["lean_theorems"])
                self.assertEqual(checked[name], self.report["checked_axioms"]["VCB." + name])

    def test_real_sampler_bytes_and_stopping_groups(self):
        expected = game.sampler_evidence()["targets"]["windows-msvc"]
        raw = bytearray()
        for line in game.sampler.INPUT.read_text().splitlines():
            rho = bytes(map(int, line.split()))
            for i in range(4):
                for j in range(4):
                    stream = hashlib.shake_256(game.V4 + b"X\x01A" + rho + bytes((i, j))).digest(768)
                    values = []
                    for k in range(0, 768, 3):
                        a, b, c = stream[k:k+3]
                        pair = (a + ((b & 15) << 8), (b >> 4) + (c << 4))
                        values.extend(v for v in pair if v < 3329)
                        if len(values) >= 256:
                            break
                    raw.extend(struct.pack("<257H", k // 3 + 1, *values[:256]))
        game.check_sampler_bytes(raw, expected)
        self.assertEqual(game.sha(raw), self.report["v5_game_replay"]["real_sampler_sha256"])
        for index, error in ((0, "stops"), (2, "bytes"), (-1, "bytes")):
            changed = raw.copy()
            changed[index] ^= 1
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, error):
                game.check_sampler_bytes(changed, expected)
        for changed in (raw[:-1], raw + b"\0"):
            with self.assertRaisesRegex(ValueError, "length"):
                game.check_sampler_bytes(changed, expected)

    def test_real_sampler_rejects_stale_records(self):
        for field in ("sampler_runner_sha256", "real_sampler_sha256"):
            bad = copy.deepcopy(self.report)
            del bad["v5_game_replay"][field]
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "sampler"):
                game.checked(bad)
        for key in ("checker_sha256", "input_sha256", "count_sum", "record_sha256", "target"):
            data = game.sampler_evidence()
            data["targets"]["linux-clang"][key] = "altered"
            with patch.object(game, "SAMPLER_REPORT") as witness:
                witness.read_bytes.return_value = json.dumps(data).encode()
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "sampler"):
                    game.sampler_evidence()

    def test_rejects_stale_source_and_untrusted_declaration(self):
        bad = copy.deepcopy(self.report)
        del bad["v5_game_replay"]["sources"]["src/vcb_kem/pke.py"]
        with self.assertRaisesRegex(ValueError, "stale source"):
            game.checked(bad)
        for mod in game.MODULES:
            bad = copy.deepcopy(self.report)
            names = verify_qrom.MODULES[mod]
            bad["checked_axioms"]["VCB." + names[0]] = ["sorryAx"]
            with self.subTest(module=mod), self.assertRaisesRegex(ValueError, "untrusted"):
                wrapper._checked_module(bad, game.ROOT / "formal" / mod, names)

    def test_each_target_must_reproduce_the_same_witness(self):
        digest = game.checked(self.report)
        matrix = self.report["v5_game_replay"]["dynamic_matrix"]
        fixed = self.report["v5_game_replay"]["fixed_sponge"]
        real = self.report["v5_game_replay"]["real_sampler_sha256"]
        reports = {name: {"v5_game_replay_sha256": digest, "dynamic_matrix_sha256": matrix["output_sha256"],
                          "fixed_sponge_sha256": fixed["output_sha256"], "real_sampler_sha256": real}
                   for name in verify_platform.TARGETS}
        real_evidence = json.loads((game.ROOT / "analysis/results/real-sampler-crosscheck.json").read_bytes())
        outer = {"games": {"replay_sha256": digest, "dynamic_matrix": matrix, "fixed_sponge": fixed,
                            "lane_trace": self.report["v5_game_replay"]["lane_trace"], "real_sampler": real_evidence}, "matrix_source": {}}
        core = {"v5_game_replay_sha256": digest, "matrix_source": {}, "fixed_sponge": fixed,
                "real_sampler": real_evidence}
        outer["keccak_round"] = core["keccak_round"] = {}
        from analysis import v5_key_codec
        byte = self.report["v5_game_replay"]["byte_api"]
        codec = v5_key_codec.contract()
        outer["games"]["byte_api"] = core["byte_api"] = byte
        outer["games"]["key_codec"] = core["key_codec"] = codec
        lanes = self.report["v5_game_replay"]["lane_trace"]
        outer["games"]["lane_trace"] = core["lane_trace"] = lanes
        for target in reports.values():
            target["lane_trace_sha256"] = lanes["output_sha256"]
            target["byte_api_sha256"] = byte["record_sha256"]
            target["key_codec"] = codec
        self.assertEqual(verify_platform.bind_game(reports, self.report, outer, core), digest)
        for name in reports:
            changed = dict(reports, **{name: {}})
            with self.subTest(target=name), self.assertRaisesRegex(RuntimeError, "game replays"):
                verify_platform.bind_game(changed, self.report, outer, core)
        altered = dict(reports)
        altered["linux-gcc"] = dict(reports["linux-gcc"], dynamic_matrix_sha256="0" * 64)
        with self.assertRaisesRegex(RuntimeError, "dynamic matrix"):
            verify_platform.bind_game(altered, self.report, outer, core)
        altered["linux-gcc"] = dict(reports["linux-gcc"], fixed_sponge_sha256="0"*64)
        with self.assertRaisesRegex(RuntimeError, "fixed sponge"):
            verify_platform.bind_game(altered, self.report, outer, core)
        altered["linux-gcc"] = dict(reports["linux-gcc"], lane_trace_sha256="0"*64)
        with self.assertRaisesRegex(RuntimeError, "lane traces"):
            verify_platform.bind_game(altered, self.report, outer, core)
        altered["linux-gcc"] = dict(reports["linux-gcc"], real_sampler_sha256="0" * 64)
        with self.assertRaisesRegex(RuntimeError, "real SHAKE"):
            verify_platform.bind_game(altered, self.report, outer, core)
        altered["linux-gcc"] = dict(reports["linux-gcc"], byte_api_sha256="0" * 64)
        with self.assertRaisesRegex(RuntimeError, "byte API outputs"):
            verify_platform.bind_game(altered, self.report, outer, core)
        altered["linux-gcc"] = dict(reports["linux-gcc"], key_codec=dict(codec, canonical=1))
        with self.assertRaisesRegex(RuntimeError, "compiled key codecs"):
            verify_platform.bind_game(altered, self.report, outer, core)
        # Even unanimously copied target evidence must agree with the Lean output.
        other = dict(real_evidence, common_record_sha256="0" * 64)
        forged = {t: dict(v, real_sampler_sha256="0" * 64) for t, v in reports.items()}
        with self.assertRaisesRegex(RuntimeError, "Lean and native sampler"):
            verify_platform.bind_game(forged, self.report,
                                      dict(outer, games=dict(outer["games"], real_sampler=other)),
                                      dict(core, real_sampler=other))
        with self.assertRaisesRegex(RuntimeError, "game certificates"):
            verify_platform.bind_game(reports, self.report, outer, {"v5_game_replay_sha256": "0"*64})

    def test_rejects_substituted_runner_or_output(self):
        bad = copy.deepcopy(self.report)
        del bad["v5_game_replay"]["byte_api"]
        with self.assertRaisesRegex(ValueError, "byte API schema"):
            game.checked(bad)
        bad = copy.deepcopy(self.report)
        bad["v5_game_replay"]["byte_api"]["fields"]["private"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "runtime evidence"):
            game.checked(bad, rerun=True)
        bad = copy.deepcopy(self.report)
        bad["v5_game_replay"]["runner_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "runner"):
            game.checked(bad)
        bad = copy.deepcopy(self.report)
        bad["v5_game_replay"]["fields"]["changed.selected"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "runtime evidence"):
            game.checked(bad, rerun=True)


if __name__ == "__main__":
    unittest.main()
