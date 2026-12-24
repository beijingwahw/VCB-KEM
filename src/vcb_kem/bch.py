from collections.abc import Sequence

from . import params
from ._native import load_native

__all__ = ["encode_block", "decode_block", "syndromes"]

_NATIVE = None


def _native_module():
    global _NATIVE
    if _NATIVE is None:
        _NATIVE = load_native("_bch_native")
    return _NATIVE

_N = params.BCH_N
_K = params.BCH_K
_SHORTENED_N = params.BCH_SHORTENED_N
_MESSAGE_BITS = params.BCH_MESSAGE_BITS
_PARITY_BITS = params.BCH_PARITY_BITS
_T = params.BCH_T
_GENERATOR = params.BCH_GENERATOR
_GENERATOR_BITS = tuple(
    (_GENERATOR >> degree) & 1
    for degree in range(_GENERATOR.bit_length() - 1, -1, -1)
)


def _build_gf_table() -> list[int]:
    if params.GF_POLYNOMIAL != 0x11D:
        raise RuntimeError("BCH requires the GF(256) polynomial 0x11d")

    exp = []
    seen = set()
    value = 1
    for power in range(255):
        if value == 0 or value > 255 or value in seen:
            raise RuntimeError("GF(256) primitive element does not have order 255")
        seen.add(value)
        exp.append(value)
        value <<= 1
        if value & 0x100:
            value ^= params.GF_POLYNOMIAL

    if value != 1 or len(seen) != 255:
        raise RuntimeError("GF(256) primitive element does not have order 255")
    exp.extend(exp[:])
    return exp


_GF_EXP = _build_gf_table()


def _gf_multiply(left: int, right: int) -> int:
    result = 0
    for _ in range(8):
        result ^= left & -(right & 1)
        right >>= 1
        left <<= 1
        left ^= params.GF_POLYNOMIAL & -((left >> 8) & 1)
    return result & 0xFF


def _gf_divide(numerator: int, denominator: int) -> int:
    if denominator == 0:
        raise ZeroDivisionError("GF(256) division by zero")
    inverse = 1
    base = denominator
    exponent = 254
    for _ in range(8):
        product = _gf_multiply(inverse, base)
        mask = -(exponent & 1)
        inverse = (product & mask) | (inverse & ~mask)
        base = _gf_multiply(base, base)
        exponent >>= 1
    return _gf_multiply(numerator, inverse)


def _evaluate_polynomial(coefficients: Sequence[int], point: int) -> int:
    value = 0
    for coefficient in coefficients:
        value = _gf_multiply(value, point) ^ coefficient
    return value


def _validate_parameters() -> None:
    if (
        _N,
        _K,
        _SHORTENED_N,
        _MESSAGE_BITS,
        _PARITY_BITS,
        _T,
    ) != (255, 131, 252, 128, 124, 16):
        raise RuntimeError("inconsistent BCH parameters")
    if _GENERATOR != 0x11BCB6CCE6906958AA17F2231050EB39:
        raise RuntimeError("unexpected BCH generator polynomial")
    if len(_GENERATOR_BITS) != _PARITY_BITS + 1 or not _GENERATOR & 1:
        raise RuntimeError("BCH generator polynomial must have degree 124")
    if _N - (_GENERATOR.bit_length() - 1) != _K:
        raise RuntimeError("inconsistent BCH code dimension")

    cosets = set()
    for root in range(1, 2 * _T + 1):
        if root in cosets:
            continue
        element = root
        while element not in cosets:
            cosets.add(element)
            element = (2 * element) % _N
    if len(cosets) != _PARITY_BITS:
        raise RuntimeError("inconsistent BCH cyclotomic coset dimension")

    for power in range(1, 2 * _T + 1):
        if _evaluate_polynomial(_GENERATOR_BITS, _GF_EXP[power]) != 0:
            raise RuntimeError("BCH generator polynomial has an invalid root")


_validate_parameters()


def _validate_bits(values: Sequence[int], expected_length: int) -> list[int]:
    try:
        if len(values) != expected_length:
            raise ValueError(f"expected exactly {expected_length} bits")
        bits = list(values)
    except TypeError as error:
        raise ValueError(f"expected exactly {expected_length} bits") from error

    if len(bits) != expected_length:
        raise ValueError(f"expected exactly {expected_length} bits")
    invalid_type = False
    for bit in bits:
        invalid_type |= type(bit) is not int
    if invalid_type:
        raise ValueError("bits must be integer 0 or 1")
    invalid_value = 0
    for bit in bits:
        invalid_value |= bit & ~1
    if invalid_value:
        raise ValueError("bits must be integer 0 or 1")
    return bits


def _encode_full(message: Sequence[int]) -> list[int]:
    work = list(message) + [0] * _PARITY_BITS
    for position in range(_K):
        mask = -work[position]
        for offset, coefficient in enumerate(_GENERATOR_BITS):
            work[position + offset] ^= coefficient & mask
    return list(message) + work[_K:]


def _encode_block_reference(block: bytes) -> list[int]:
    if not isinstance(block, bytes):
        raise TypeError("block must be bytes")
    if len(block) != _MESSAGE_BITS // 8:
        raise ValueError("block must contain exactly 16 bytes")

    message = [0, 0, 0]
    for byte in block:
        message.extend((byte >> shift) & 1 for shift in range(7, -1, -1))
    return _encode_full(message)[3:]


def _calculate_syndromes(codeword: Sequence[int]) -> list[int]:
    result = []
    for power in range(1, 2 * _T + 1):
        result.append(_evaluate_polynomial(codeword, _GF_EXP[power]))
    return result


def _syndromes_reference(codeword: Sequence[int]) -> list[int]:
    return _calculate_syndromes(_validate_bits(codeword, _N))


def _error_locator(values: Sequence[int]) -> tuple[list[int], int]:
    size = 2 * _T + 1
    locator = [1] + [0] * (size - 1)
    previous_locator = locator[:]
    degree = 0
    shift = 1
    previous_discrepancy = 1

    for step in range(2 * _T):
        discrepancy = values[step]
        for index in range(1, size):
            previous_value = values[step - index] if index <= step else 0
            degree_mask = -int(index <= degree)
            discrepancy ^= _gf_multiply(
                locator[index], previous_value
            ) & degree_mask

        nonzero_mask = -int(discrepancy != 0)
        old_locator = locator[:]
        scale = _gf_divide(discrepancy, previous_discrepancy)
        updates = [0] * size
        for index in range(size):
            product = _gf_multiply(scale, previous_locator[index])
            for destination in range(size):
                destination_mask = -int(destination == index + shift)
                updates[destination] ^= product & destination_mask
        for index in range(size):
            locator[index] ^= updates[index] & nonzero_mask

        update_mask = nonzero_mask & -int(2 * degree <= step)
        updated_degree = step + 1 - degree
        degree = (updated_degree & update_mask) | (degree & ~update_mask)
        for index in range(size):
            previous_locator[index] = (
                (old_locator[index] & update_mask)
                | (previous_locator[index] & ~update_mask)
            )
        previous_discrepancy = (
            (discrepancy & update_mask)
            | (previous_discrepancy & ~update_mask)
        )
        shift = (1 & update_mask) | ((shift + 1) & ~update_mask)

    return locator, degree


def _locator_roots(locator: Sequence[int], degree: int) -> tuple[list[int], int]:
    root_flags = [0] * _N
    root_count = 0
    for location in range(_N):
        inverse_location = _GF_EXP[-location % 255]
        value = 0
        for index in range(2 * _T, -1, -1):
            coefficient = locator[index] & -int(index <= degree)
            value = _gf_multiply(value, inverse_location) ^ coefficient
        root_flags[location] = int(value == 0)
        root_count += root_flags[location]
    return root_flags, root_count


def _pack_message(bits: Sequence[int]) -> bytes:
    return bytes(
        sum(bits[offset + index] << (7 - index) for index in range(8))
        for offset in range(0, _MESSAGE_BITS, 8)
    )


def _decode_block_reference(received: Sequence[int]) -> tuple[bytes, bool]:
    bits = _validate_bits(received, _SHORTENED_N)
    full = [0, 0, 0] + bits
    values = _calculate_syndromes(full)
    syndrome_bits = 0
    for value in values:
        syndrome_bits |= value
    has_error = int(syndrome_bits != 0)

    locator, degree = _error_locator(values)
    root_flags, root_count = _locator_roots(locator, degree)
    corrected = full[:]
    correction_mask = -has_error
    for location in range(_N):
        corrected[_N - 1 - location] ^= root_flags[location] & correction_mask

    corrected_values = _calculate_syndromes(corrected)
    corrected_syndrome_bits = 0
    for value in corrected_values:
        corrected_syndrome_bits |= value
    message = [0, 0, 0] + corrected[3:_K]
    encoded = _encode_full(message)
    difference = 0
    for index in range(_N):
        difference |= encoded[index] ^ corrected[index]

    degree_valid = int(1 <= degree <= _T)
    roots_valid = int(root_count == degree)
    path_valid = (1 - has_error) | (
        has_error & degree_valid & roots_valid
    )
    valid = (
        path_valid
        & int(corrected_syndrome_bits == 0)
        & int(difference == 0)
    )
    packed = _pack_message(corrected[3:_K])
    output_mask = -valid
    return bytes(value & output_mask for value in packed), bool(valid)


def encode_block(block: bytes) -> list[int]:
    if not isinstance(block, bytes):
        raise TypeError("block must be bytes")
    if len(block) != _MESSAGE_BITS // 8:
        raise ValueError("block must contain exactly 16 bytes")
    return list(_native_module().encode_block(block))


def syndromes(codeword: Sequence[int]) -> list[int]:
    bits = _validate_bits(codeword, _N)
    return list(_native_module().syndromes(bytes(bits)))


def decode_block(received: Sequence[int]) -> tuple[bytes, bool]:
    bits = _validate_bits(received, _SHORTENED_N)
    return _native_module().decode_block(bytes(bits))
