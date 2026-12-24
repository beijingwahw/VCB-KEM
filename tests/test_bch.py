import json
import random
import unittest
from pathlib import Path
from unittest.mock import patch

from vcb_kem import bch, params


def _reference_multiply(left, right):
    result = 0
    for _ in range(8):
        if right & 1:
            result ^= left
        right >>= 1
        left <<= 1
        if left & 0x100:
            left ^= 0x11D
    return result & 0xFF


def _reference_alpha(power):
    value = 1
    for _ in range(power):
        value = _reference_multiply(value, 2)
    return value


def _reference_evaluate(coefficients, point):
    value = 0
    for coefficient in coefficients:
        value = _reference_multiply(value, point) ^ coefficient
    return value


def _reference_polynomial_multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for left_index, left_coefficient in enumerate(left):
        for right_index, right_coefficient in enumerate(right):
            result[left_index + right_index] ^= _reference_multiply(
                left_coefficient, right_coefficient
            )
    return result


def _message_bits(block):
    return [
        (byte >> shift) & 1
        for byte in block
        for shift in range(7, -1, -1)
    ]


def _codeword_bits(text):
    return [
        (int(nibble, 16) >> shift) & 1
        for nibble in text
        for shift in range(3, -1, -1)
    ]


def _error_positions(weight, kind):
    if weight == 0:
        return []
    if kind == "spread":
        start = (weight * 19 + 3) % 252
        return [(start + index * 47) % 252 for index in range(weight)]
    if kind == "consecutive":
        start = (weight * 11 + 5) % (253 - weight)
        return list(range(start, start + weight))
    if kind == "shortened-boundary":
        return list(range(weight))
    if kind == "message-parity-boundary":
        start = 128 - weight // 2
        return list(range(start, start + weight))
    if kind == "end-boundary":
        return list(range(252 - weight, 252))
    if kind == "seeded":
        return random.Random(0xB000 + weight).sample(range(252), weight)
    raise AssertionError(f"unknown error pattern: {kind}")


def _received_with_errors(codeword, positions):
    received = codeword[:]
    for position in positions:
        received[position] ^= 1
    return received


def _reference_divide(numerator, denominator):
    if denominator == 0:
        raise ZeroDivisionError("GF(256) division by zero")
    inverse = 1
    base = denominator
    exponent = 254
    while exponent:
        if exponent & 1:
            inverse = _reference_multiply(inverse, base)
        base = _reference_multiply(base, base)
        exponent >>= 1
    return _reference_multiply(numerator, inverse)


def _reference_encode_full(message):
    coefficients = [
        (params.BCH_GENERATOR >> degree) & 1
        for degree in range(124, -1, -1)
    ]
    work = list(message) + [0] * 124
    for position in range(131):
        if work[position]:
            for offset, coefficient in enumerate(coefficients):
                work[position + offset] ^= coefficient
    return list(message) + work[131:]


def _reference_encode_block(block):
    return _reference_encode_full([0, 0, 0] + _message_bits(block))[3:]


def _reference_syndromes(full):
    return [
        _reference_evaluate(full, _reference_alpha(power))
        for power in range(1, 33)
    ]


def _reference_error_locator(values):
    size = 33
    locator = [1] + [0] * 32
    previous_locator = locator[:]
    degree = 0
    shift = 1
    previous_discrepancy = 1
    for step in range(32):
        discrepancy = values[step]
        for index in range(1, degree + 1):
            discrepancy ^= _reference_multiply(
                locator[index], values[step - index]
            )
        if discrepancy == 0:
            shift += 1
            continue
        old_locator = locator[:]
        scale = _reference_divide(discrepancy, previous_discrepancy)
        for index in range(size - shift):
            locator[index + shift] ^= _reference_multiply(
                scale, previous_locator[index]
            )
        if 2 * degree <= step:
            degree = step + 1 - degree
            previous_locator = old_locator
            previous_discrepancy = discrepancy
            shift = 1
        else:
            shift += 1
    return locator, degree


def _reference_locator_roots(locator, degree):
    roots = []
    for location in range(255):
        inverse_location = _reference_alpha(-location % 255)
        value = 0
        for coefficient in reversed(locator[:degree + 1]):
            value = _reference_multiply(value, inverse_location) ^ coefficient
        if value == 0:
            roots.append(location)
    return roots


def _reference_pack_message(bits):
    return bytes(
        sum(bits[offset + index] << (7 - index) for index in range(8))
        for offset in range(0, 128, 8)
    )


def _reference_decode_block(received):
    full = [0, 0, 0] + list(received)
    values = _reference_syndromes(full)
    corrected = full
    if any(values):
        locator, degree = _reference_error_locator(values)
        if degree < 1 or degree > 16:
            return bytes(16), False
        roots = _reference_locator_roots(locator, degree)
        if len(roots) != degree:
            return bytes(16), False
        corrected = full[:]
        for location in roots:
            corrected[254 - location] ^= 1
        if any(_reference_syndromes(corrected)):
            return bytes(16), False
    message = [0, 0, 0] + corrected[3:131]
    if _reference_encode_full(message) != corrected:
        return bytes(16), False
    return _reference_pack_message(corrected[3:131]), True


def _differential_received_cases(messages):
    yield "zero-received", [0] * 252
    yield "one-received", [1] * 252
    patterns = (
        "spread",
        "consecutive",
        "shortened-boundary",
        "message-parity-boundary",
        "end-boundary",
        "seeded",
    )
    weights = (0, 1, 2, 15, 16, 17, 18, 31, 32, 33, 64, 127, 128, 251, 252)
    for pattern_index, pattern in enumerate(patterns):
        for weight in weights:
            if pattern == "message-parity-boundary" and weight > 128:
                continue
            message = messages[(weight + pattern_index) % len(messages)]
            received = _received_with_errors(
                _reference_encode_block(message),
                _error_positions(weight, pattern),
            )
            yield f"{pattern}-{weight}", received
    for seed in range(64):
        rng = random.Random(0xD100 + seed)
        yield f"random-received-{seed}", [rng.randrange(2) for _ in range(252)]
    for seed in range(64):
        rng = random.Random(0xD200 + seed)
        message = rng.randbytes(16)
        weight = (seed * 37) % 253
        positions = rng.sample(range(252), weight)
        received = _received_with_errors(
            _reference_encode_block(message), positions
        )
        yield f"random-codeword-{seed}-weight-{weight}", received
    original = bytes(range(16))
    other = bytes.fromhex("0123456789abcdeffedcba9876543210")
    received = _received_with_errors(
        _reference_encode_block(original),
        [
            index
            for index, bit in enumerate(_reference_encode_block(other))
            if bit
        ],
    )
    yield "beyond-radius-miscorrection", received


class BCHTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        vector_path = Path(__file__).resolve().parent / "vectors" / "bch.json"
        with vector_path.open(encoding="utf-8") as stream:
            cls.vector_document = json.load(stream)
        cls.vectors = cls.vector_document["vectors"]
        cls.messages = [bytes.fromhex(item["message"]) for item in cls.vectors]

    def test_primitive_element_has_order_255(self):
        value = 1
        seen = set()
        for _ in range(255):
            self.assertNotIn(value, seen)
            seen.add(value)
            value = _reference_multiply(value, 2)
        self.assertEqual(value, 1)
        self.assertEqual(len(seen), 255)
        self.assertEqual(params.GF_POLYNOMIAL, 0x11D)

    def test_generator_degree_roots_cosets_and_dimension(self):
        generator = params.BCH_GENERATOR
        self.assertEqual(generator, 0x11BCB6CCE6906958AA17F2231050EB39)
        self.assertEqual(generator.bit_length() - 1, 124)
        self.assertEqual(255 - 124, params.BCH_K)
        self.assertEqual(
            (params.BCH_N, params.BCH_K, params.BCH_SHORTENED_N),
            (255, 131, 252),
        )
        self.assertEqual(params.BCH_MESSAGE_BITS, 128)
        self.assertEqual(params.BCH_PARITY_BITS, 124)
        self.assertEqual(params.BCH_T, 16)

        coefficients = [(generator >> degree) & 1 for degree in range(124, -1, -1)]
        for root in range(1, 33):
            with self.subTest(root=root):
                self.assertEqual(_reference_evaluate(coefficients, _reference_alpha(root)), 0)

        unseen = set(range(1, 33))
        cosets = []
        while unseen:
            root = min(unseen)
            coset = set()
            element = root
            while element not in coset:
                coset.add(element)
                element = (2 * element) % 255
            cosets.append(coset)
            unseen.difference_update(coset)
        self.assertTrue(set(range(1, 33)).issubset(set().union(*cosets)))
        self.assertEqual(sum(len(coset) for coset in cosets), 124)

    def test_generator_matches_independent_coset_product(self):
        unseen = set(range(1, 33))
        cosets = []
        while unseen:
            root = min(unseen)
            coset = []
            element = root
            while element not in coset:
                coset.append(element)
                element = (2 * element) % 255
            cosets.append(coset)
            unseen.difference_update(coset)

        generator = [1]
        for coset in cosets:
            minimal_polynomial = [1]
            for exponent in coset:
                minimal_polynomial = _reference_polynomial_multiply(
                    minimal_polynomial, [_reference_alpha(exponent), 1]
                )
            self.assertTrue(
                all(coefficient in (0, 1) for coefficient in minimal_polynomial)
            )
            generator = _reference_polynomial_multiply(generator, minimal_polynomial)

        self.assertEqual(len(generator), 125)
        generator_integer = sum(
            coefficient << degree for degree, coefficient in enumerate(generator)
        )
        self.assertEqual(generator_integer, params.BCH_GENERATOR)

    def test_project_generated_known_answers(self):
        self.assertEqual(self.vector_document["source"], "project-generated")
        self.assertGreaterEqual(len(self.vectors), 4)
        self.assertGreaterEqual(sum(any(message) for message in self.messages), 3)
        self.assertIn(bytes(16), self.messages)
        self.assertEqual(
            self.vector_document["generator"].lower(),
            "0x11bcb6cce6906958aa17f2231050eb39",
        )

        for item in self.vectors:
            with self.subTest(message=item["message"]):
                message = bytes.fromhex(item["message"])
                self.assertEqual(len(message), 16)
                self.assertEqual(len(item["codeword"]), 63)
                self.assertTrue(
                    all(character in "0123456789abcdef" for character in item["codeword"])
                )
                bits = _codeword_bits(item["codeword"])
                self.assertEqual(len(bits), 252)
                full = [0, 0, 0] + bits
                self.assertEqual(full[:131], [0, 0, 0] + _message_bits(message))
                for root in range(1, 33):
                    self.assertEqual(
                        _reference_evaluate(full, _reference_alpha(root)), 0,
                        msg=f"independent syndrome S_{root} is nonzero",
                    )
                self.assertEqual(bch.encode_block(message), bits)
                self.assertEqual(bch.decode_block(bits), (message, True))

        zero_item = self.vectors[self.messages.index(bytes(16))]
        self.assertEqual(zero_item["codeword"], "0" * 63)

    def test_all_codeword_syndromes_are_zero(self):
        for item in self.vectors:
            with self.subTest(message=item["message"]):
                full = [0, 0, 0] + _codeword_bits(item["codeword"])
                values = bch.syndromes(full)
                self.assertEqual(len(values), 32)
                self.assertEqual(values, [0] * 32)

    def test_systematic_layout_and_interface_types(self):
        for item in self.vectors:
            message = bytes.fromhex(item["message"])
            codeword = bch.encode_block(message)
            self.assertIsInstance(codeword, list)
            self.assertEqual(len(codeword), 252)
            self.assertTrue(all(type(bit) is int and bit in (0, 1) for bit in codeword))
            self.assertEqual(codeword[:128], _message_bits(message))
            self.assertEqual(item["codeword"][:32], item["message"])
            decoded, success = bch.decode_block(tuple(codeword))
            self.assertIsInstance(decoded, bytes)
            self.assertEqual(len(decoded), 16)
            self.assertIs(type(success), bool)
            self.assertTrue(success)
            self.assertEqual(decoded, message)

    def test_all_binary_basis_syndromes(self):
        # A linear map on binary codewords is determined by its 255 columns.
        powers = [1]
        for _ in range(254):
            powers.append(_reference_multiply(powers[-1], 2))
        for index in range(255):
            word = [0] * 255
            word[index] = 1
            expected = [powers[((254 - index) * i) % 255] for i in range(1, 33)]
            with self.subTest(index=index):
                self.assertEqual(bch.syndromes(word), expected)

    def test_syndromes_match_independent_evaluation(self):
        for error_position in (0, 127, 254):
            codeword = [0] * 255
            codeword[error_position] = 1
            expected = [
                _reference_evaluate(codeword, _reference_alpha(root))
                for root in range(1, 33)
            ]
            with self.subTest(error_position=error_position):
                self.assertEqual(bch.syndromes(tuple(codeword)), expected)
                self.assertTrue(all(expected))

    def test_corrects_zero_through_sixteen_errors(self):
        patterns = (
            "spread",
            "consecutive",
            "shortened-boundary",
            "message-parity-boundary",
            "end-boundary",
            "seeded",
        )
        nonzero_messages = [message for message in self.messages if any(message)]
        for weight in range(17):
            for pattern_index, pattern in enumerate(patterns):
                message = nonzero_messages[
                    (weight + pattern_index) % len(nonzero_messages)
                ]
                positions = _error_positions(weight, pattern)
                self.assertEqual(len(set(positions)), weight)
                received = _received_with_errors(bch.encode_block(message), positions)
                with self.subTest(weight=weight, pattern=pattern, positions=positions):
                    self.assertEqual(
                        bch.decode_block(received), (message, True)
                    )

    def test_radius_sixteen_windows_cover_every_wire_position(self):
        message = bytes.fromhex("0080ff010204081020408001020480ff")
        word = bch.encode_block(message)
        self.assertEqual(word, bch._encode_block_reference(message))
        for start in range(252):
            # 17 is coprime to 252. The last windows wrap from parity to data.
            positions = [(start + 17 * i) % 252 for i in range(16)]
            received = _received_with_errors(word, positions)
            with self.subTest(start=start):
                self.assertEqual(sum(a != b for a, b in zip(word, received)), 16)
                self.assertEqual(bch.decode_block(received), (message, True))
                if start in (0, 1, 126, 127, 128, 129, 250, 251):
                    self.assertEqual(bch._decode_block_reference(received), (message, True))

    def test_gf_arithmetic_matches_independent_reference(self):
        for left in range(256):
            for right in range(256):
                self.assertEqual(
                    bch._gf_multiply(left, right),
                    _reference_multiply(left, right),
                )
        numerators = (0, 1, 2, 3, 7, 15, 16, 31, 63, 127, 128, 254, 255)
        for numerator in numerators:
            for denominator in range(1, 256):
                with self.subTest(numerator=numerator, denominator=denominator):
                    self.assertEqual(
                        bch._gf_divide(numerator, denominator),
                        _reference_divide(numerator, denominator),
                    )
        with self.assertRaises(ZeroDivisionError):
            bch._gf_divide(1, 0)

    def test_encoder_matches_independent_reference(self):
        blocks = self.messages + [bytes(16), bytes([255]) * 16]
        blocks.extend(
            random.Random(0xE000 + seed).randbytes(16)
            for seed in range(64)
        )
        for index, block in enumerate(blocks):
            with self.subTest(index=index):
                self.assertEqual(
                    bch.encode_block(block), _reference_encode_block(block)
                )

    def test_decoder_matches_independent_reference_differential(self):
        for name, received in _differential_received_cases(self.messages):
            with self.subTest(name=name):
                self.assertEqual(
                    bch.decode_block(received),
                    _reference_decode_block(received),
                )

    def test_error_locator_and_roots_match_independent_reference(self):
        cases = [
            [0] * 32,
            [1] + [0] * 31,
            [0, 1] + [0] * 30,
            [0] * 15 + [1] + [0] * 16,
            [0] * 16 + [1] + [0] * 15,
            [0] * 31 + [1],
            [1] * 32,
            [255] * 32,
            list(range(32)),
            list(reversed(range(32))),
        ]
        cases.extend(
            list(random.Random(0xE100 + seed).randbytes(32))
            for seed in range(64)
        )
        degrees = set()
        for index, values in enumerate(cases):
            with self.subTest(index=index):
                expected_locator, degree = _reference_error_locator(values)
                self.assertEqual(bch._error_locator(values), (expected_locator, degree))
                expected_roots = _reference_locator_roots(expected_locator, degree)
                root_flags, root_count = bch._locator_roots(expected_locator, degree)
                self.assertEqual(root_count, len(expected_roots))
                self.assertEqual(len(root_flags), 255)
                self.assertEqual(
                    [location for location, flag in enumerate(root_flags) if flag],
                    expected_roots,
                )
                degrees.add(degree)
        self.assertIn(0, degrees)
        self.assertTrue(any(1 <= degree <= 16 for degree in degrees))
        self.assertTrue(any(degree > 16 for degree in degrees))

    def test_root_search_covers_every_degree_boundary(self):
        for degree in range(33):
            locator = list(random.Random(0xE200 + degree).randbytes(33))
            with self.subTest(degree=degree):
                expected_roots = _reference_locator_roots(locator, degree)
                root_flags, root_count = bch._locator_roots(locator, degree)
                self.assertEqual(root_count, len(expected_roots))
                self.assertEqual(
                    [location for location, flag in enumerate(root_flags) if flag],
                    expected_roots,
                )

    def test_python_reference_gf_multiply_work_is_path_independent(self):
        message = self.messages[-1]
        codeword = bch.encode_block(message)
        cases = [
            [0] * 252,
            [1] * 252,
            codeword,
            _received_with_errors(codeword, _error_positions(1, "seeded")),
            _received_with_errors(codeword, _error_positions(16, "seeded")),
            _received_with_errors(codeword, _error_positions(17, "seeded")),
            list(random.Random(0xE300).randbytes(252)),
        ]
        cases[-1] = [value & 1 for value in cases[-1]]
        real_multiply = bch._gf_multiply
        counts = []
        calls = 0

        def counted_multiply(left, right):
            nonlocal calls
            calls += 1
            return real_multiply(left, right)

        with patch.object(bch, "_gf_multiply", new=counted_multiply):
            for received in cases:
                calls = 0
                bch._decode_block_reference(received)
                counts.append(calls)
        self.assertEqual(counts, [27359] * len(cases))

    def test_native_decoder_matches_python_reference_on_controlled_paths(self):
        native = bch._native_module()
        self.assertTrue(Path(native.__file__).suffix in (".pyd", ".so"))
        message = self.messages[-1]
        codeword = bch.encode_block(message)
        cases = [
            [0] * 252,
            [1] * 252,
            codeword,
            _received_with_errors(codeword, _error_positions(1, "seeded")),
            _received_with_errors(codeword, _error_positions(16, "seeded")),
            _received_with_errors(codeword, _error_positions(17, "seeded")),
        ]
        for received in cases:
            with self.subTest(error_weight=sum(a != b for a, b in zip(codeword, received))):
                self.assertEqual(
                    bch.decode_block(received),
                    bch._decode_block_reference(received),
                )

    def test_public_bch_operations_do_not_fall_back_to_python_arithmetic(self):
        message = self.messages[-1]
        codeword = bch.encode_block(message)
        received = _received_with_errors(codeword, _error_positions(16, "seeded"))
        expected = bch.decode_block(received)

        def forbidden_python_arithmetic(*arguments):
            raise AssertionError("public BCH operation used the Python reference path")

        with (
            patch.object(bch, "_gf_multiply", new=forbidden_python_arithmetic),
            patch.object(bch, "_encode_block_reference", new=forbidden_python_arithmetic),
            patch.object(bch, "_decode_block_reference", new=forbidden_python_arithmetic),
            patch.object(bch, "_syndromes_reference", new=forbidden_python_arithmetic),
        ):
            self.assertEqual(bch.encode_block(message), codeword)
            self.assertEqual(bch.decode_block(received), expected)
            self.assertEqual(bch.syndromes([0, 0, 0] + codeword), [0] * 32)

    def test_missing_native_module_is_a_hard_error(self):
        error = RuntimeError("native BCH is required")
        with (
            patch.object(bch, "_NATIVE", None),
            patch.object(bch, "load_native", side_effect=error),
        ):
            with self.assertRaisesRegex(RuntimeError, "native BCH is required"):
                bch._native_module()

    def test_native_module_is_checked_by_the_common_build_contract(self):
        native = bch._native_module()
        with (
            patch.object(bch, "_NATIVE", None),
            patch.object(bch, "load_native", return_value=native) as load,
        ):
            loaded = bch._native_module()
        self.assertIs(loaded, native)
        load.assert_called_once_with("_bch_native")

    def test_invalid_lengths(self):
        for length in (0, 1, 251, 253, 255):
            with self.subTest(interface="decode_block", length=length):
                with self.assertRaises(ValueError):
                    bch.decode_block([0] * length)
        with self.assertRaises(ValueError):
            bch.decode_block(None)

        for length in (0, 1, 254, 256):
            with self.subTest(interface="syndromes", length=length):
                with self.assertRaises(ValueError):
                    bch.syndromes([0] * length)

        for length in (0, 1, 15, 17, 32):
            with self.subTest(interface="encode_block", length=length):
                with self.assertRaises(ValueError):
                    bch.encode_block(bytes(length))

    def test_invalid_bits_and_encode_input_type(self):
        for invalid_bit in (-1, 2, None, "0", 0.0, 1.0):
            received = [0] * 252
            received[117] = invalid_bit
            with self.subTest(interface="decode_block", value=invalid_bit):
                with self.assertRaises(ValueError):
                    bch.decode_block(received)

            full = [0] * 255
            full[117] = invalid_bit
            with self.subTest(interface="syndromes", value=invalid_bit):
                with self.assertRaises(ValueError):
                    bch.syndromes(full)

        for invalid_block in (bytearray(16), memoryview(bytes(16)), "00" * 16):
            with self.subTest(interface="encode_block", type=type(invalid_block)):
                with self.assertRaises(TypeError):
                    bch.encode_block(invalid_block)

    def test_decode_failure_returns_zero_block(self):
        received = _received_with_errors(
            bch.encode_block(bytes(range(16))), range(5, 37)
        )
        self.assertEqual(bch.decode_block(received), (bytes(16), False))

    def test_seventeen_and_more_errors_have_defined_behavior(self):
        cases = (
            (17, "consecutive"),
            (17, "seeded"),
            (18, "spread"),
            (24, "consecutive"),
            (32, "seeded"),
            (64, "spread"),
            (127, "consecutive"),
            (128, "seeded"),
            (251, "consecutive"),
            (252, "consecutive"),
        )
        message = bytes(range(16))
        codeword = bch.encode_block(message)
        for weight, pattern in cases:
            positions = _error_positions(weight, pattern)
            self.assertEqual(len(set(positions)), weight)
            received = _received_with_errors(codeword, positions)
            with self.subTest(weight=weight, pattern=pattern):
                result = bch.decode_block(received)
                self.assertEqual(bch.decode_block(received), result)
                decoded, success = result
                self.assertIsInstance(decoded, bytes)
                self.assertEqual(len(decoded), 16)
                self.assertIs(type(success), bool)
                if not success:
                    self.assertEqual(decoded, bytes(16))
                    continue
                decoded_codeword = bch.encode_block(decoded)
                self.assertLessEqual(
                    sum(
                        left != right
                        for left, right in zip(decoded_codeword, received)
                    ),
                    16,
                )
                self.assertEqual(
                    bch.syndromes([0, 0, 0] + decoded_codeword), [0] * 32
                )

    def test_more_than_sixteen_errors_can_reach_another_codeword(self):
        original = bytes(range(16))
        other = bytes.fromhex("0123456789abcdeffedcba9876543210")
        error_mask = bch.encode_block(other)
        self.assertGreater(sum(error_mask), 16)
        received = _received_with_errors(
            bch.encode_block(original),
            [index for index, bit in enumerate(error_mask) if bit],
        )
        other_message = bytes(
            left ^ right for left, right in zip(original, other)
        )
        self.assertNotEqual(other_message, original)
        self.assertEqual(bch.decode_block(received), (other_message, True))


if __name__ == "__main__":
    unittest.main()
