from collections.abc import Sequence

from .params import N, Q


def _bit_reverse_7(value: int) -> int:
    result = 0
    for _ in range(7):
        result = (result << 1) | (value & 1)
        value >>= 1
    return result


ZETAS = tuple(pow(17, _bit_reverse_7(i), Q) for i in range(128))
INVERSE_N = pow(N // 2, -1, Q)


def _poly(values: Sequence[int]) -> list[int]:
    if len(values) != N:
        raise ValueError("a ring element must contain exactly 256 coefficients")
    return [value % Q for value in values]


def add(left: Sequence[int], right: Sequence[int]) -> list[int]:
    a = _poly(left)
    b = _poly(right)
    return [(x + y) % Q for x, y in zip(a, b)]


def subtract(left: Sequence[int], right: Sequence[int]) -> list[int]:
    a = _poly(left)
    b = _poly(right)
    return [(x - y) % Q for x, y in zip(a, b)]


def ntt(values: Sequence[int]) -> list[int]:
    output = _poly(values)
    k = 1
    length = 128
    while length >= 2:
        for start in range(0, N, 2 * length):
            zeta = ZETAS[k]
            k += 1
            for j in range(start, start + length):
                product = zeta * output[j + length] % Q
                output[j + length] = (output[j] - product) % Q
                output[j] = (output[j] + product) % Q
        length //= 2
    return output


def intt(values: Sequence[int]) -> list[int]:
    output = _poly(values)
    k = 127
    length = 2
    while length <= 128:
        for start in range(0, N, 2 * length):
            zeta = ZETAS[k]
            k -= 1
            for j in range(start, start + length):
                previous = output[j]
                output[j] = (previous + output[j + length]) % Q
                output[j + length] = zeta * (output[j + length] - previous) % Q
        length *= 2
    return [(INVERSE_N * value) % Q for value in output]


def multiply_ntt(left: Sequence[int], right: Sequence[int]) -> list[int]:
    a = _poly(left)
    b = _poly(right)
    output = [0] * N
    for i in range(N // 4):
        zeta = ZETAS[64 + i]
        for pair in (0, 1):
            index = 4 * i + 2 * pair
            factor = zeta if pair == 0 else -zeta
            a0, a1 = a[index:index + 2]
            b0, b1 = b[index:index + 2]
            output[index] = (a0 * b0 + factor * a1 * b1) % Q
            output[index + 1] = (a0 * b1 + a1 * b0) % Q
    return output


def multiply(left: Sequence[int], right: Sequence[int]) -> list[int]:
    return intt(multiply_ntt(ntt(left), ntt(right)))


def multiply_naive(left: Sequence[int], right: Sequence[int]) -> list[int]:
    a = _poly(left)
    b = _poly(right)
    output = [0] * N
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            index = i + j
            if index < N:
                output[index] += x * y
            else:
                output[index - N] -= x * y
    return [value % Q for value in output]
