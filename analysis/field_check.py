from __future__ import annotations

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def trim(poly: list[int], q: int) -> list[int]:
    output = [value % q for value in poly]
    while len(output) > 1 and output[-1] == 0:
        output.pop()
    return output


def multiply(left: list[int], right: list[int], q: int) -> list[int]:
    output = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                if b:
                    output[i + j] += a * b
    return trim(output, q)


def subtract(left: list[int], right: list[int], q: int) -> list[int]:
    size = max(len(left), len(right))
    return trim([(left[i] if i < len(left) else 0) - (right[i] if i < len(right) else 0) for i in range(size)], q)


def remainder(poly: list[int], modulus: list[int], q: int) -> list[int]:
    output = trim(poly, q)
    inverse = pow(modulus[-1], -1, q)
    while len(output) >= len(modulus) and output != [0]:
        degree = len(output) - len(modulus)
        factor = output[-1] * inverse % q
        for index, coefficient in enumerate(modulus):
            output[degree + index] -= factor * coefficient
        output = trim(output, q)
    return output


def multiply_mod(left: list[int], right: list[int], modulus: list[int], q: int) -> list[int]:
    return remainder(multiply(left, right, q), modulus, q)


def pow_mod(base: list[int], exponent: int, modulus: list[int], q: int) -> list[int]:
    result = [1]
    factor = remainder(base, modulus, q)
    while exponent:
        if exponent & 1:
            result = multiply_mod(result, factor, modulus, q)
        factor = multiply_mod(factor, factor, modulus, q)
        exponent >>= 1
    return result


def gcd(left: list[int], right: list[int], q: int) -> list[int]:
    a, b = trim(left, q), trim(right, q)
    while b != [0]:
        a, b = b, remainder(a, b, q)
    if a == [0]:
        return a
    inverse = pow(a[-1], -1, q)
    return [(inverse * value) % q for value in a]


def check_polynomial(modulus: list[int], q: int) -> dict[str, object]:
    degree = len(modulus) - 1
    x = [0, 1]
    divisors = []
    remaining = degree
    for prime in (2, 3, 5, 7, 11, 13):
        while remaining % prime == 0:
            divisors.append(prime)
            remaining //= prime
        if remaining == 1:
            break
    if remaining != 1:
        raise ValueError("degree has an unsupported prime factor")
    checks = []
    for prime in sorted(set(divisors)):
        exponent_degree = degree // prime
        value = pow_mod(x, q ** exponent_degree, modulus, q)
        divisor = gcd(subtract(value, x, q), modulus, q)
        checks.append({"prime": prime, "gcd_degree": len(divisor) - 1, "gcd": divisor})
        if len(divisor) != 1:
            return {"degree": degree, "q": q, "irreducible": False, "checks": checks}
    final = pow_mod(x, q ** degree, modulus, q)
    return {
        "degree": degree,
        "q": q,
        "irreducible": subtract(final, x, q) == [0],
        "checks": checks,
        "final_condition": subtract(final, x, q) == [0],
    }


def check_binomial(a: int, degree: int, q: int) -> dict[str, object]:
    modulus = [(-a) % q] + [0] * (degree - 1) + [1]
    result = check_polynomial(modulus, q)
    result["a"] = a
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--a", type=int, default=2)
    parser.add_argument("--degree", type=int, default=256)
    parser.add_argument("--q", type=int, default=3329)
    parser.add_argument("--output", type=Path, default=ROOT / "analysis" / "results" / "field-check.json")
    args = parser.parse_args()
    document = check_binomial(args.a, args.degree, args.q)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(document, indent=2))


if __name__ == "__main__":
    main()
