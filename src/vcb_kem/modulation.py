from collections.abc import Sequence

from .params import Q, SYMBOLS_PER_BLOCK

_BITS_PER_BLOCK = 3 * SYMBOLS_PER_BLOCK


def _gray_to_symbol(gray: int) -> int:
    symbol = gray
    symbol ^= symbol >> 1
    symbol ^= symbol >> 2
    return symbol


def _symbol_to_gray(symbol: int) -> int:
    return symbol ^ (symbol >> 1)


def _symbol_to_level(symbol: int) -> int:
    return (Q * symbol + 4) // 8


def _circular_distance(left: int, right: int) -> int:
    forward = (left - right) % Q
    backward = (right - left) % Q
    mask = -int(forward < backward)
    return (forward & mask) | (backward & ~mask)


def _check_bits(bits: Sequence[int]) -> list[int]:
    values = list(bits)
    if len(values) != _BITS_PER_BLOCK:
        raise ValueError("a code block must contain exactly 252 bits")
    if any(bit not in (0, 1) for bit in values):
        raise ValueError("code block entries must be bits")
    return values


def _check_symbols(symbols: Sequence[int]) -> list[int]:
    values = list(symbols)
    if len(values) != SYMBOLS_PER_BLOCK:
        raise ValueError("a code block must contain exactly 84 symbols")
    if any(symbol not in range(8) for symbol in values):
        raise ValueError("PAM symbols must be in the range 0..7")
    return values


def bits_to_symbols(bits: Sequence[int]) -> list[int]:
    values = _check_bits(bits)
    return [
        _gray_to_symbol(4 * values[i] + 2 * values[i + 1] + values[i + 2])
        for i in range(0, _BITS_PER_BLOCK, 3)
    ]


def symbols_to_bits(symbols: Sequence[int]) -> list[int]:
    values = _check_symbols(symbols)
    bits = []
    for symbol in values:
        gray = _symbol_to_gray(symbol)
        bits.extend((gray >> 2 & 1, gray >> 1 & 1, gray & 1))
    return bits


def symbols_to_levels(symbols: Sequence[int]) -> list[int]:
    return [_symbol_to_level(symbol) for symbol in _check_symbols(symbols)]


def demodulate(values: Sequence[int]) -> list[int]:
    if len(values) != SYMBOLS_PER_BLOCK:
        raise ValueError("a code block must contain exactly 84 coefficients")
    symbols = []
    for value in values:
        centered = value % Q
        symbol = 0
        best_distance = _circular_distance(centered, _symbol_to_level(0))
        for candidate in range(1, 8):
            distance = _circular_distance(
                centered, _symbol_to_level(candidate)
            )
            update_mask = -int(distance < best_distance)
            symbol = (candidate & update_mask) | (symbol & ~update_mask)
            best_distance = (
                (distance & update_mask) | (best_distance & ~update_mask)
            )
        symbols.append(symbol)
    return symbols


def decode_levels(values: Sequence[int]) -> list[int]:
    return symbols_to_bits(demodulate(values))
