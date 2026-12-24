from collections.abc import Iterable, Sequence

from .params import Q


def compress(value: int, width: int) -> int:
    if not 1 <= width <= 16:
        raise ValueError("unsupported compression width")
    return (((value % Q) << width) + Q // 2) // Q % (1 << width)


def decompress(value: int, width: int) -> int:
    if not 1 <= width <= 16:
        raise ValueError("unsupported compression width")
    if not 0 <= value < 1 << width:
        raise ValueError("compressed value is out of range")
    return (Q * value + (1 << (width - 1))) >> width


def compress_poly(values: Sequence[int], width: int) -> list[int]:
    return [compress(value, width) for value in values]


def decompress_poly(values: Sequence[int], width: int) -> list[int]:
    return [decompress(value, width) for value in values]


def pack_coefficients(values: Iterable[int], width: int) -> bytes:
    if not 1 <= width <= 16:
        raise ValueError("unsupported coefficient width")
    accumulator = 0
    bit_count = 0
    total_bits = 0
    output = bytearray()
    for value in values:
        if not 0 <= value < 1 << width:
            raise ValueError("coefficient is out of range")
        accumulator |= value << bit_count
        bit_count += width
        total_bits += width
        while bit_count >= 8:
            output.append(accumulator & 0xFF)
            accumulator >>= 8
            bit_count -= 8
    if total_bits % 8:
        raise ValueError("packed coefficient count must be byte aligned")
    if bit_count:
        raise AssertionError("unaligned packed output")
    return bytes(output)


def unpack_coefficients(data: bytes, width: int, count: int) -> list[int]:
    if not 1 <= width <= 16:
        raise ValueError("unsupported coefficient width")
    if count < 0 or count * width % 8:
        raise ValueError("coefficient count must be byte aligned")
    if len(data) != count * width // 8:
        raise ValueError("incorrect packed coefficient length")
    accumulator = 0
    bit_count = 0
    offset = 0
    values = []
    for _ in range(count):
        while bit_count < width:
            accumulator |= data[offset] << bit_count
            offset += 1
            bit_count += 8
        values.append(accumulator & ((1 << width) - 1))
        accumulator >>= width
        bit_count -= width
    if offset != len(data) or accumulator or bit_count:
        raise AssertionError("non-canonical packed input")
    return values
