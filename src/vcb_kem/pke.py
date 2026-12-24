from ._native import load_native
from .bch import decode_block, encode_block
from .codec import (
    compress,
    compress_poly,
    decompress,
    decompress_poly,
    pack_coefficients,
    unpack_coefficients,
)
from .modulation import bits_to_symbols, demodulate, symbols_to_bits, symbols_to_levels
from .params import (
    CIPHERTEXT_SIZE,
    CODE_BLOCKS,
    DU,
    DV,
    ETA1,
    ETA2,
    K,
    LAYERS,
    MESSAGE_BYTES,
    N,
    Q,
    SYMBOLS_PER_BLOCK,
)
from .randomness import hash_h, sample_matrix, sample_poly
from .ring import add, intt, multiply_ntt, ntt

POLY_VECTOR_BYTES = 12 * K * N * LAYERS // 8
U_BYTES = DU * K * N // 8
RHO_BYTES = 32


def _validate_seed(seed: bytes, name: str) -> None:
    if not isinstance(seed, bytes):
        raise TypeError(f"{name} must be bytes")
    if len(seed) != 32:
        raise ValueError(f"{name} must contain exactly 32 bytes")


def _pack_vector(vector: list[list[list[int]]]) -> bytes:
    flattened = [value for layer in vector for poly in layer for value in poly]
    return pack_coefficients(flattened, 12)


def _unpack_vector(data: bytes) -> list[list[list[int]]]:
    if len(data) != POLY_VECTOR_BYTES:
        raise ValueError("incorrect polynomial vector length")
    values = unpack_coefficients(data, 12, K * LAYERS * N)
    if any(value >= Q for value in values):
        raise ValueError("public or secret polynomial coefficient is out of range")
    return [
        [
            values[(layer * K + row) * N:(layer * K + row + 1) * N]
            for row in range(K)
        ]
        for layer in range(LAYERS)
    ]


def _ntt_vector(vector: list[list[int]]) -> list[list[int]]:
    return [ntt(poly) for poly in vector]


def _matrix_vector(
    matrix: list[list[list[int]]], vector: list[list[int]], transpose: bool = False
) -> list[list[int]]:
    output = []
    for row in range(K):
        accumulator = [0] * N
        for column in range(K):
            element = matrix[column][row] if transpose else matrix[row][column]
            product = multiply_ntt(element, vector[column])
            accumulator = add(accumulator, product)
        output.append(intt(accumulator))
    return output


def _dot_ntt(left: list[list[int]], right: list[list[int]]) -> list[int]:
    accumulator = [0] * N
    for row in range(K):
        accumulator = add(accumulator, multiply_ntt(left[row], right[row]))
    return intt(accumulator)


def _generate_key_reference(d: bytes) -> tuple[bytes, bytes]:
    _validate_seed(d, "d")
    rho = hash_h(b"rho", d)
    sigma = hash_h(b"sigma", d)
    matrix = [[ntt(poly) for poly in row] for row in sample_matrix(rho, K, K)]
    public_layers = []
    secret_layers = []
    for layer in range(LAYERS):
        secret = [sample_poly(sigma, b"s", layer, row, ETA1) for row in range(K)]
        error = [sample_poly(sigma, b"e", layer, row, ETA1) for row in range(K)]
        product = _matrix_vector(matrix, _ntt_vector(secret))
        public_layers.append([add(product[row], error[row]) for row in range(K)])
        secret_layers.append(secret)
    return _pack_vector(public_layers) + rho, _pack_vector(secret_layers)


def parse_encapsulation_key(ek: bytes) -> tuple[list[list[list[int]]], bytes]:
    if not isinstance(ek, bytes):
        raise TypeError("encapsulation key must be bytes")
    if len(ek) != POLY_VECTOR_BYTES + RHO_BYTES:
        raise ValueError("incorrect encapsulation key length")
    return _unpack_vector(ek[:POLY_VECTOR_BYTES]), ek[POLY_VECTOR_BYTES:]


def _message_levels(message: bytes) -> list[list[int]]:
    _validate_seed(message, "message")
    return [
        symbols_to_levels(bits_to_symbols(encode_block(message[:16]))),
        symbols_to_levels(bits_to_symbols(encode_block(message[16:]))),
    ]


def _encrypt_reference(ek: bytes, message: bytes, coins: bytes) -> bytes:
    _validate_seed(coins, "coins")
    public, rho = parse_encapsulation_key(ek)
    levels = _message_levels(message)
    matrix = [[ntt(poly) for poly in row] for row in sample_matrix(rho, K, K)]
    ephemeral = [sample_poly(coins, b"r", 0, row, ETA1) for row in range(K)]
    ephemeral_ntt = _ntt_vector(ephemeral)
    error1 = [sample_poly(coins, b"e1", 0, row, ETA2) for row in range(K)]
    first = _matrix_vector(matrix, ephemeral_ntt, transpose=True)
    u_values = [
        value
        for row in range(K)
        for value in compress_poly(add(first[row], error1[row]), DU)
    ]
    v_values = [0] * (CODE_BLOCKS * LAYERS)
    for layer in range(LAYERS):
        public_ntt = _ntt_vector(public[layer])
        value_poly = _dot_ntt(public_ntt, ephemeral_ntt)
        error2 = sample_poly(coins, b"e2", layer, 0, ETA2)
        for block in range(CODE_BLOCKS):
            value = (value_poly[block] + error2[block] + levels[block][layer]) % Q
            v_values[block * LAYERS + layer] = compress(value, DV)
    ciphertext = pack_coefficients(u_values, DU) + pack_coefficients(v_values, DV)
    if len(ciphertext) != CIPHERTEXT_SIZE:
        raise AssertionError("incorrect ciphertext size")
    return ciphertext


def _decrypt_reference(secret: bytes, ciphertext: bytes) -> bytes:
    if not isinstance(ciphertext, bytes):
        raise TypeError("ciphertext must be bytes")
    if len(ciphertext) != CIPHERTEXT_SIZE:
        raise ValueError("incorrect ciphertext length")
    secret_layers = _unpack_vector(secret)
    u_compressed = unpack_coefficients(ciphertext[:U_BYTES], DU, K * N)
    u = [
        decompress_poly(u_compressed[row * N:(row + 1) * N], DU)
        for row in range(K)
    ]
    u_ntt = _ntt_vector(u)
    v_values = unpack_coefficients(ciphertext[U_BYTES:], DV, CODE_BLOCKS * LAYERS)
    received = [[0] * LAYERS for _ in range(CODE_BLOCKS)]
    for layer in range(LAYERS):
        secret_ntt = _ntt_vector(secret_layers[layer])
        product = _dot_ntt(secret_ntt, u_ntt)
        for block in range(CODE_BLOCKS):
            v = decompress(v_values[block * LAYERS + layer], DV)
            received[block][layer] = (v - product[block]) % Q
    decoded_blocks = []
    all_valid = True
    for block in range(CODE_BLOCKS):
        bits = symbols_to_bits(demodulate(received[block]))
        decoded, valid = decode_block(bits)
        decoded_blocks.append(decoded)
        all_valid = all_valid and valid
    if not all_valid:
        return bytes(MESSAGE_BYTES)
    return b"".join(decoded_blocks)


_NATIVE = None


def _native_module():
    global _NATIVE
    if _NATIVE is None:
        _NATIVE = load_native("_pke_native")
    return _NATIVE


def generate_key(d: bytes) -> tuple[bytes, bytes]:
    _validate_seed(d, "d")
    return _native_module().generate_key(d)


def encrypt(ek: bytes, message: bytes, coins: bytes) -> bytes:
    _validate_seed(message, "message")
    _validate_seed(coins, "coins")
    if not isinstance(ek, bytes):
        raise TypeError("encapsulation key must be bytes")
    if len(ek) != POLY_VECTOR_BYTES + RHO_BYTES:
        raise ValueError("incorrect encapsulation key length")
    return _native_module().encrypt(ek, message, coins)


def decrypt(secret: bytes, ciphertext: bytes) -> bytes:
    if not isinstance(secret, bytes):
        raise TypeError("secret key must be bytes")
    if len(secret) != POLY_VECTOR_BYTES:
        raise ValueError("incorrect polynomial vector length")
    if not isinstance(ciphertext, bytes):
        raise TypeError("ciphertext must be bytes")
    if len(ciphertext) != CIPHERTEXT_SIZE:
        raise ValueError("incorrect ciphertext length")
    return _native_module().decrypt(secret, ciphertext)


def select_key(valid_key: bytes, reject_key: bytes, match: int) -> bytes:
    return _native_module().select(valid_key, reject_key, match)


def derive_coins(ek_hash: bytes, message: bytes) -> bytes:
    _validate_seed(ek_hash, "ek_hash")
    _validate_seed(message, "message")
    return _native_module().derive_coins(ek_hash, message)


def derive_key(message: bytes, ciphertext: bytes) -> bytes:
    _validate_seed(message, "message")
    if not isinstance(ciphertext, bytes):
        raise TypeError("ciphertext must be bytes")
    if len(ciphertext) != CIPHERTEXT_SIZE:
        raise ValueError("incorrect ciphertext length")
    return _native_module().derive_key(message, ciphertext)


def finish(message: bytes, ciphertext: bytes, z: bytes, match: int) -> bytes:
    _validate_seed(message, "message")
    _validate_seed(z, "z")
    if not isinstance(ciphertext, bytes):
        raise TypeError("ciphertext must be bytes")
    if len(ciphertext) != CIPHERTEXT_SIZE:
        raise ValueError("incorrect ciphertext length")
    return _native_module().finish(message, ciphertext, z, match)
