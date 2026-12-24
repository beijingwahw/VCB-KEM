from __future__ import annotations

import hashlib

from .params import DOMAIN, ETA1, ETA2, N, Q


def hash_h(*parts: bytes) -> bytes:
    return hashlib.sha3_256(DOMAIN + b"/H" + b"".join(parts)).digest()


def hash_g(data: bytes) -> bytes:
    return hashlib.sha3_256(DOMAIN + b"/G" + data).digest()


def derive_key(message: bytes, ciphertext: bytes) -> bytes:
    return hashlib.shake_256(DOMAIN + b"/KDF" + message + ciphertext).digest(32)


def implicit_reject(z: bytes, ciphertext: bytes) -> bytes:
    return hashlib.shake_256(DOMAIN + b"/J" + z + ciphertext).digest(32)


def _xof(seed: bytes, label: bytes, *indices: int) -> hashlib._Hash:
    if len(seed) != 32 or len(label) > 255:
        raise ValueError("invalid XOF seed or label")
    if any(not 0 <= index <= 255 for index in indices):
        raise ValueError("XOF index is out of range")
    return hashlib.shake_256(
        DOMAIN + b"/X" + bytes([len(label)]) + label + seed + bytes(indices)
    )


def sample_poly(seed: bytes, label: bytes, layer: int, index: int, eta: int) -> list[int]:
    if eta not in (ETA1, ETA2):
        raise ValueError("unsupported CBD parameter")
    required = N * 2 * eta // 8
    data = _xof(seed, label, layer, index).digest(required)
    stream = int.from_bytes(data, "little")
    output = []
    for coefficient in range(N):
        offset = coefficient * 2 * eta
        left = (stream >> offset) & ((1 << eta) - 1)
        right = (stream >> (offset + eta)) & ((1 << eta) - 1)
        output.append((left.bit_count() - right.bit_count()) % Q)
    return output


def sample_matrix(seed: bytes, rows: int, columns: int) -> list[list[list[int]]]:
    matrix = []
    for row in range(rows):
        matrix_row = []
        for column in range(columns):
            stream = _xof(seed, b"A", row, column)
            size = 768
            data = stream.digest(size)
            values = []
            offset = 0
            while len(values) < N:
                if offset + 3 > len(data):
                    size *= 2
                    data = stream.digest(size)
                    continue
                first = data[offset] | ((data[offset + 1] & 0x0F) << 8)
                second = (data[offset + 1] >> 4) | (data[offset + 2] << 4)
                offset += 3
                if first < Q:
                    values.append(first)
                if second < Q and len(values) < N:
                    values.append(second)
            matrix_row.append(values)
        matrix.append(matrix_row)
    return matrix
