"""FIPS 203 deterministic reference operations on public test vectors only."""

from dataclasses import dataclass
import hashlib
import hmac

from vcb_kem import ring
from vcb_kem.codec import (
    compress_poly,
    decompress_poly,
    pack_coefficients,
    unpack_coefficients,
)

N = 256
Q = 3329
ETA2 = 2
POLY_BYTES = 32 * 12
SHARED_KEY_SIZE = 32


def _checked_bytes(value, name, size):
    if not isinstance(value, (bytes, bytearray, memoryview)):
        raise TypeError(f"{name} must be a bytes-like object")
    data = bytes(value)
    if len(data) != size:
        raise ValueError(f"{name} must be exactly {size} bytes")
    return data


def _g(data):
    digest = hashlib.sha3_512(data).digest()
    return digest[:32], digest[32:]


def _prf(seed, nonce, eta):
    return hashlib.shake_256(seed + bytes([nonce])).digest(64 * eta)


def _sample_ntt(seed):
    output_size = 672
    xof = hashlib.shake_128(seed)
    while True:
        stream = xof.digest(output_size)
        values = []
        for offset in range(0, len(stream), 3):
            first, second, third = stream[offset:offset + 3]
            d1 = first + 256 * (second & 15)
            d2 = (second >> 4) + 16 * third
            if d1 < Q:
                values.append(d1)
                if len(values) == N:
                    return values
            if d2 < Q:
                values.append(d2)
                if len(values) == N:
                    return values
        output_size += 336


def _sample_cbd(data, eta):
    if eta not in (2, 3) or len(data) != 64 * eta:
        raise ValueError("invalid CBD input length or eta")
    # FIPS 203 SamplePolyCBD consumes 2*eta bits per coefficient, LSB first.
    mask = (1 << eta) - 1
    stream = int.from_bytes(data, "little")
    values = []
    for _ in range(N):
        x = (stream & mask).bit_count()
        y = ((stream >> eta) & mask).bit_count()
        values.append((x - y) % Q)
        stream >>= 2 * eta
    return values


def _noise(seed, nonce, eta):
    return _sample_cbd(_prf(seed, nonce, eta), eta)


def _decode_poly(data, width):
    values = unpack_coefficients(data, width, N)
    if width == 12:
        return [value % Q for value in values]
    return values


def _encode_vector(polynomials, width):
    return b"".join(pack_coefficients(poly, width) for poly in polynomials)


def _decode_vector(data, width):
    poly_size = 32 * width
    return [
        _decode_poly(data[offset:offset + poly_size], width)
        for offset in range(0, len(data), poly_size)
    ]


def _dot_ntt(left, right):
    result = [0] * N
    for a, b in zip(left, right):
        product = ring.multiply_ntt(a, b)
        result = [(x + y) % Q for x, y in zip(result, product)]
    return result


@dataclass(frozen=True, slots=True)
class _MLKEM:
    name: str
    k: int
    eta1: int
    du: int
    dv: int

    @property
    def pke_dk_size(self):
        return POLY_BYTES * self.k

    @property
    def ek_size(self):
        return self.pke_dk_size + 32

    @property
    def dk_size(self):
        return self.pke_dk_size + self.ek_size + 64

    @property
    def u_bytes(self):
        return 32 * self.du * self.k

    @property
    def ciphertext_size(self):
        return self.u_bytes + 32 * self.dv

    def _decode_ek(self, ek, check_modulus):
        polynomials = []
        for offset in range(0, self.pke_dk_size, POLY_BYTES):
            packed = ek[offset:offset + POLY_BYTES]
            values = unpack_coefficients(packed, 12, N)
            if check_modulus and any(value >= Q for value in values):
                raise ValueError("encapsulation key contains a coefficient outside [0, q)")
            polynomials.append([value % Q for value in values])
        return polynomials, ek[self.pke_dk_size:]

    def _expand_matrix(self, rho):
        return [
            [_sample_ntt(rho + bytes([j, i])) for j in range(self.k)]
            for i in range(self.k)
        ]

    def _pke_keygen(self, d):
        rho, sigma = _g(d + bytes([self.k]))
        matrix = self._expand_matrix(rho)
        nonce = 0
        secret = []
        for _ in range(self.k):
            secret.append(_noise(sigma, nonce, self.eta1))
            nonce += 1
        error = []
        for _ in range(self.k):
            error.append(_noise(sigma, nonce, self.eta1))
            nonce += 1
        secret_ntt = [ring.ntt(poly) for poly in secret]
        error_ntt = [ring.ntt(poly) for poly in error]
        public = [
            ring.add(_dot_ntt(row, secret_ntt), noise)
            for row, noise in zip(matrix, error_ntt)
        ]
        return _encode_vector(public, 12) + rho, _encode_vector(secret_ntt, 12)

    def _pke_encrypt(self, public_ntt, rho, message, randomness):
        matrix = self._expand_matrix(rho)
        nonce = 0
        ephemeral = []
        for _ in range(self.k):
            ephemeral.append(_noise(randomness, nonce, self.eta1))
            nonce += 1
        error1 = []
        for _ in range(self.k):
            error1.append(_noise(randomness, nonce, ETA2))
            nonce += 1
        error2 = _noise(randomness, nonce, ETA2)
        ephemeral_ntt = [ring.ntt(poly) for poly in ephemeral]

        u = []
        for i in range(self.k):
            product = _dot_ntt([matrix[j][i] for j in range(self.k)], ephemeral_ntt)
            u.append(ring.add(ring.intt(product), error1[i]))

        message_poly = decompress_poly(unpack_coefficients(message, 1, N), 1)
        v = ring.intt(_dot_ntt(public_ntt, ephemeral_ntt))
        v = ring.add(ring.add(v, error2), message_poly)

        c1 = b"".join(pack_coefficients(compress_poly(poly, self.du), self.du) for poly in u)
        c2 = pack_coefficients(compress_poly(v, self.dv), self.dv)
        return c1 + c2

    def _pke_decrypt(self, dk_pke, ciphertext):
        u = [
            decompress_poly(_decode_poly(ciphertext[offset:offset + 32 * self.du], self.du), self.du)
            for offset in range(0, self.u_bytes, 32 * self.du)
        ]
        v = decompress_poly(_decode_poly(ciphertext[self.u_bytes:], self.dv), self.dv)
        secret_ntt = _decode_vector(dk_pke, 12)
        product = _dot_ntt(secret_ntt, [ring.ntt(poly) for poly in u])
        w = ring.subtract(v, ring.intt(product))
        return pack_coefficients(compress_poly(w, 1), 1)

    def keygen(self, d: bytes, z: bytes) -> tuple[bytes, bytes]:
        d = _checked_bytes(d, "d", 32)
        z = _checked_bytes(z, "z", 32)
        ek, dk_pke = self._pke_keygen(d)
        dk = dk_pke + ek + hashlib.sha3_256(ek).digest() + z
        return ek, dk

    def check_ek(self, ek: bytes) -> None:
        self._decode_ek(_checked_bytes(ek, "ek", self.ek_size), True)

    def encaps(self, ek: bytes, m: bytes) -> tuple[bytes, bytes]:
        ek = _checked_bytes(ek, "ek", self.ek_size)
        m = _checked_bytes(m, "m", 32)
        public_ntt, rho = self._decode_ek(ek, True)
        shared_key, randomness = _g(m + hashlib.sha3_256(ek).digest())
        ciphertext = self._pke_encrypt(public_ntt, rho, m, randomness)
        return ciphertext, shared_key

    def check_dk(self, dk: bytes) -> None:
        """FIPS 203 decapsulation input hash check on an expanded key."""
        dk = _checked_bytes(dk, "dk", self.dk_size)
        ek = dk[self.pke_dk_size:-64]
        if not hmac.compare_digest(hashlib.sha3_256(ek).digest(), dk[-64:-32]):
            raise ValueError("decapsulation key hash check failed")

    def decaps(self, dk: bytes, c: bytes) -> bytes:
        dk = _checked_bytes(dk, "dk", self.dk_size)
        c = _checked_bytes(c, "c", self.ciphertext_size)
        self.check_dk(dk)
        dk_pke = dk[:self.pke_dk_size]
        ek = dk[self.pke_dk_size:-64]
        ek_hash, z = dk[-64:-32], dk[-32:]

        message = self._pke_decrypt(dk_pke, c)
        shared_key, randomness = _g(message + ek_hash)
        fallback = hashlib.shake_256(z + c).digest(32)
        public_ntt, rho = self._decode_ek(ek, False)
        regenerated = self._pke_encrypt(public_ntt, rho, message, randomness)
        if hmac.compare_digest(c, regenerated):
            return shared_key
        return fallback


ML_KEM_512 = _MLKEM("ML-KEM-512", 2, 3, 10, 4)
ML_KEM_768 = _MLKEM("ML-KEM-768", 3, 2, 10, 4)
ML_KEM_1024 = _MLKEM("ML-KEM-1024", 4, 2, 11, 5)

# Preserve the original ML-KEM-1024 module API.
keygen = ML_KEM_1024.keygen
encaps = ML_KEM_1024.encaps
decaps = ML_KEM_1024.decaps
K, ETA1, DU, DV = ML_KEM_1024.k, ML_KEM_1024.eta1, ML_KEM_1024.du, ML_KEM_1024.dv
PKE_DK_SIZE = ML_KEM_1024.pke_dk_size
EK_SIZE = ML_KEM_1024.ek_size
DK_SIZE = ML_KEM_1024.dk_size
U_BYTES = ML_KEM_1024.u_bytes
CT_SIZE = CIPHERTEXT_SIZE = ML_KEM_1024.ciphertext_size
