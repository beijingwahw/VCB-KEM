"""Check byte-level inputs, field order, source guards and the ideal table identity."""

import ast
from fractions import Fraction
import hashlib
from itertools import product
from math import prod
import unittest
from unittest.mock import patch

from analysis import implementation_contract as wrapper, v5_game_contract as game, v5_key_codec as codec
from scripts import verify_qrom
from vcb_kem import pure_public_v5 as v5


class BinaryReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload, cls.fields = game.fixture()
        cls.parts = game.byte_fields(cls.payload, cls.fields)
        cls.d, cls.z, cls.m = (bytes(map(int, line.split())) for line in cls.payload.splitlines()[:3])

    def test_public_seed_to_both_key_formats(self):
        raw = self.d + self.z
        ek, dk = v5.expand_seed(raw)
        self.assertEqual((ek, dk), (self.parts["public"], self.parts["private"]))
        self.assertEqual(dk[v5.SECRET_BYTES:v5.EK_HASH_OFFSET], ek)
        self.assertEqual(dk[v5.EK_HASH_OFFSET:], v5._key_hash(ek) + self.z)
        self.assertEqual(self.parts["honest"], self.parts["encapsulated"])
        self.assertEqual(list(map(len, self.parts.values())), [129056, 258176, 1576, 32, 32, 32, 32])
        self.assertEqual(game.sha(b"".join(self.parts.values())),
                         "33bf391c83dbf24e8b9f1ec4784daae2c32246b7844519e0698012b6edf570b1")
        # The rejection seed occupies the final 64 bytes only. Exercise
        # high and low offsets with distinct values and an unchanged d.
        for z in (bytes(64), bytes(range(64)), b"\xff" * 64):
            seed = self.d + z
            self.assertEqual(v5.expand_seed(seed), (ek, dk[:-64] + z))
            self.assertEqual(v5.decaps_from_seed(seed, self.parts["ciphertext"]), self.parts["honest"])
            invalid = bytes(1576)
            reject = hashlib.shake_256(game.V5 + b"J" + z + invalid).digest(32)
            self.assertEqual(v5.decaps_from_seed(seed, invalid), reject)

    def test_replay_covers_every_field_boundary(self):
        raw = bytearray(b"".join(self.parts.values()))
        game.compare(self.parts, raw)
        off = 0
        for key, value in self.parts.items():
            for i in (off, off + len(value) - 1):
                with self.subTest(field=key, index=i):
                    raw[i] ^= 1
                    with self.assertRaisesRegex(ValueError, "Lean " + key):
                        game.compare(self.parts, raw)
                    raw[i] ^= 1
            off += len(value)
        for other in (raw[:-1], raw + b"\x00"):
            with self.assertRaises(ValueError):
                game.compare(self.parts, other)

    def test_all_negative_examples_actually_rejected(self):
        game.rejected_inputs(self.payload, self.fields)
        with patch.object(v5, "decaps", return_value=bytes(32)):
            with self.assertRaisesRegex(ValueError, "accepted malformed input: noncanonical_secret"):
                game.rejected_inputs(self.payload, self.fields)

    def test_readers_on_replay_inputs(self):
        evidence = game.byte_evidence(self.payload, self.fields)["table_readers"]
        self.assertEqual(evidence["models"], ["C.validate+unpack", "Python.accumulator"])
        self.assertEqual(evidence["coefficients_per_table"], 84 * 4 * 256)
        self.assertEqual(evidence["reencoded"], ["public", "private"])
        ek = self.parts["public"]
        end = v5.SECRET_BYTES
        # 0xD01000 has high coefficient 3329 and low coefficient zero.
        cases = {"first_pair": b"\xff\xff\xff" + ek[3:],
                 "last_high_q": ek[:end-3] + b"\x00\x10\xd0" + ek[end:],
                 "short_vector": ek[:end-1] + ek[end:]}
        self.assertEqual(evidence["invalid"], [*cases, "secret_pair"])
        for field, key in cases.items():
            with self.subTest(field=field):
                with self.assertRaises(ValueError):
                    v5.pke.parse_encapsulation_key(key)
                with self.assertRaises(ValueError):
                    v5.encaps_deterministic(key, self.m)
        bad = b"\xff\xff\xff" + self.parts["private"][3:]
        with self.assertRaises(ValueError):
            v5.decaps(bad, self.parts["ciphertext"])
        with self.assertRaises(ValueError):
            v5.pke._unpack_vector(bad[:end])

    def test_multiple_bad_slots_cannot_cancel(self):
        ek = bytearray(self.parts["public"])
        for offset in (0, v5.SECRET_BYTES - 3):
            ek[offset:offset+3] = (3329).to_bytes(3, "little")
        with self.assertRaises(ValueError):
            v5.pke.parse_encapsulation_key(bytes(ek))
        with self.assertRaises(ValueError):
            v5.encaps_deterministic(bytes(ek), self.m)

    def test_bad_cached_hash_fails_before_decryption(self):
        off, dk = v5.EK_HASH_OFFSET, self.parts["private"]
        with patch.object(v5.pke, "decrypt", side_effect=AssertionError("unexpected decryption")):
            for i in (off, off + 31):
                with self.assertRaisesRegex(ValueError, "hash"):
                    v5.decaps(dk[:i] + bytes([dk[i] ^ 1]) + dk[i+1:], self.parts["ciphertext"])

    def test_noncanonical_coefficients_in_both_key_halves(self):
        ek, dk, ct = self.parts["public"], self.parts["private"], self.parts["ciphertext"]
        secret = dk[:v5.SECRET_BYTES]
        for i, shift, x in product((0, len(secret)//2, len(secret)-3), (0, 12), (3329, 4095)):
            pair = (x << shift).to_bytes(3, "little")
            key = ek[:i] + pair + ek[i+3:]
            # Keep the embedded digest valid to reach the PKE validator.
            embedded = secret + key + v5._key_hash(key) + self.z
            with self.subTest(i=i, shift=shift, x=x):
                with self.assertRaises(ValueError):
                    v5.pke.parse_encapsulation_key(key)
                with self.assertRaises(ValueError):
                    v5.encaps_deterministic(key, self.m)
                with self.assertRaises(ValueError):
                    v5.decaps(embedded, ct)
                with self.assertRaises(ValueError):
                    v5.decaps(dk[:i] + pair + dk[i+3:], ct)

    def test_canonical_extremes_preserve_length(self):
        pair = (3328 + (3328 << 12)).to_bytes(3, "little")
        for triple in (bytes(3), pair, bytes([1, 16, 0])):
            data = triple * (v5.SECRET_BYTES // 3)
            key = data + self.parts["public"][-32:]
            dk = data + key + v5._key_hash(key) + self.z
            ct, shared = v5.encaps_deterministic(key, self.m)
            # The parser checks canonicality and digest, not key-pair consistency.
            # Reconstruct both output paths using the independent Python PKE.
            digest = hashlib.sha3_256(game.V5 + b"Hek" + key).digest()

            def encrypt(message):
                coins = hashlib.sha3_256(game.V4 + b"G" + digest + message).digest()
                return v5.pke._encrypt_reference(key, message, coins)

            self.assertEqual(ct, encrypt(self.m))
            self.assertEqual(shared, hashlib.shake_256(game.V5 + b"KDF" + self.m + ct).digest(32))
            recovered = v5.pke._decrypt_reference(data, ct)
            prefix = b"KDF" + recovered if encrypt(recovered) == ct else b"J" + self.z
            self.assertEqual(v5.decaps(dk, ct), hashlib.shake_256(game.V5 + prefix + ct).digest(32))


class BinaryContractTests(unittest.TestCase):
    def test_registered_endpoints(self):
        for module, names in {
            "V5Binary.lean": ("exact_read", "batch_eq", "columns_read"),
            "V5ByteAPI.lean": ("all_inputs", "compact_api", "cache_matrix"),
            "V5ByteGame.lean": ("seed_bijection", "byte_game_eq", "byte_bound"),
            "V5RowFailure.lean": ("average_rows", "table_exact", "row_bound"),
            "V5Validation.lean": ("mark_zero", "loads_iff", "checked_extent", "valid_columns"),
            "V5KeyMemory.lean": ("unpack_value", "validated_loads", "native_read"),
            "V5Accumulator.lean": ("walk_state", "walk_entry", "collect_eq", "independent_reads"),
            "V5Slices.lean": ("private_read", "decoder_equivalence"),
            "V5DecodedGame.lean": ("decoded_play", "decoded_game", "decoded_bound",
                                   "column_budget", "prefix_budget", "query_budget",
                                   "decoded_margin", "decoded_conditional64"),
            "V5KeySource.lean": ("recognized_part", "extract_reader_sound"),
        }.items():
            self.assertIn(module, game.MODULES)
            for name in names:
                self.assertIn("QGame.Joint.V5.Loop.Binary." + name, verify_qrom.MODULES[module])

    def test_reader_bindings(self):
        self.assertIn("V5KeySource", game.RUNNER)
        self.assertIn("Binary.runDecoded", game.RUNNER)
        for filename in ("_pke_native.c", "codec.py", "pke.py", "pure_public_v5.py"):
            self.assertIn(filename, verify_qrom.INCLUDED_SOURCES)
            self.assertIn("src/vcb_kem/" + filename, game.bindings())

    def test_streaming_register_at_every_pair_boundary(self):
        from vcb_kem.codec import unpack_coefficients
        pairs = [(0, 0), (4095, 4095), (3328, 3329), (15, 16), (255, 256), (256, 255)]
        raw = b"".join((lo | (hi << 12)).to_bytes(3, "little") for lo, hi in pairs)
        for count in range(len(pairs) + 1):
            cut = 3 * count
            want = [x for pair in pairs[:count] for x in pair]
            self.assertEqual(unpack_coefficients(raw[:cut], 12, count * 2), want)
            for size in (cut - 2, cut - 1, cut + 1, cut + 2):
                if 0 <= size <= len(raw):
                    with self.assertRaises(ValueError):
                        unpack_coefficients(raw[:size], 12, count * 2)

    def test_malformed_wrapper_control_flow(self):
        def check(text):
            wrapper._path_statements({node.name: node for node in ast.parse(text).body
                                      if isinstance(node, ast.FunctionDef)})

        source = wrapper.PYTHON.read_text(encoding="utf8")
        check(source)
        for before, after in (
            ("seed[:32]", "seed[:31]"), ("seed[32:]", "seed[33:]"),
            ("not hmac.compare_digest(ek_hash", "hmac.compare_digest(ek_hash"),
            ("secret + ek +", "ek + secret +"), ("len(dk) !=", "len(dk) =="),
            ("valid, reject, match", "reject, valid, match"),
            ('b"/J" + z', 'b"/KDF" + z'), ('b"/KDF" + message', 'b"/J" + message'),
            ("secrets.token_bytes(COMPACT_SEED_BYTES)", "bytes(COMPACT_SEED_BYTES)"),
        ):
            with self.subTest(before=before), self.assertRaises(ValueError):
                check(source.replace(before, after, 1))

    def test_native_source_and_validation_guards(self):
        source = codec.C_SOURCE.read_text(encoding="utf8")
        codec.extract(source)
        for before, after in (
            ("#define Q 3329u", "#define Q 3330u"),
            ("typedef uint16_t Poly[N];", "typedef int16_t Poly[N];"),
            ("!validate_packed12(secret", "validate_packed12(secret"),
            ("!validate_packed12(encapsulation_key", "!validate_packed12(secret"),
            ("static void pack_poly12(", "static void other("),
            ("invalid |= (uint32_t)(first >= Q)", "invalid ^= (uint32_t)(first >= Q)"),
            ("((size_t)layer * K + row)", "((size_t)row * LAYERS + layer)"),
            ("secret_key + offset, secret[row]", "secret_key + offset, error[row]"),
            ("sample_matrix(matrix, encapsulation_key + POLY_VECTOR_BYTES)",
             "sample_matrix(matrix, encapsulation_key + POLY_BYTES)"),
            ("unpack_poly12(secret[row]", "unpack_poly12(secret[0]"),
        ):
            with self.subTest(before=before), self.assertRaises(ValueError):
                codec.extract(source.replace(before, after, 1))

    def test_incomplete_compiled_counters_fail(self):
        from vcb_kem import codec as python_codec
        for line in ("16777215 11082241 672", "16777216 11082240 672", "16777216 11082241 671"):
            with patch.object(codec, "compiled_events", return_value=[line]):
                with self.assertRaisesRegex(ValueError, "compiled key codec mismatch"):
                    codec.verify_compiled()
        with patch.object(python_codec, "unpack_coefficients", return_value=[0] * 8192):
            with self.assertRaisesRegex(ValueError, "Python 12-bit decoding"):
                codec.check_python()
        with patch.object(python_codec, "pack_coefficients", return_value=bytes(12288)):
            with self.assertRaisesRegex(ValueError, "Python 12-bit packing"):
                codec.check_python()

    def test_conditional_ideal_failure_product(self):
        # Three messages and three coin values. Each key fixes an entire
        # table. The two keys correlate failure probabilities across rows.
        counts = ((0, 0, 1), (2, 2, 1))
        failures = sum(any(v < sizes[m] for m, v in enumerate(row))
                       for sizes in counts for row in product(range(3), repeat=3))
        exact = Fraction(failures, len(counts) * 3**3)
        conditional = sum(1 - prod(1 - Fraction(n, 3) for n in key)
                          for key in counts) / len(counts)
        independent = 1 - prod(1 - Fraction(sum(col), 3 * len(counts)) for col in zip(*counts))
        self.assertEqual(exact, conditional)
        self.assertNotEqual(exact, independent)
