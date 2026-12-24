#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(VCB_SOURCE_SHA256) || !defined(VCB_PYTHON_SHA256) || \
    !defined(VCB_BUILD_ABI) || !defined(VCB_POINTER_BITS) || \
    !defined(VCB_LITTLE_ENDIAN)
#error "VCB native sources require the official build builder and provenance macros"
#endif

_Static_assert(
    sizeof(void *) * CHAR_BIT == VCB_POINTER_BITS,
    "VCB_POINTER_BITS does not match the compiler target"
);
_Static_assert(
    VCB_LITTLE_ENDIAN == 0 || VCB_LITTLE_ENDIAN == 1,
    "VCB_LITTLE_ENDIAN must be 0 or 1"
);
_Static_assert(CHAR_BIT == 8, "VCB native arithmetic requires 8-bit bytes");
_Static_assert(
    sizeof(uint16_t) * CHAR_BIT == 16,
    "VCB native arithmetic requires 16-bit uint16_t"
);
_Static_assert(
    sizeof(uint32_t) * CHAR_BIT == 32,
    "VCB Barrett reduction requires 32-bit uint32_t"
);
_Static_assert(
    sizeof(uint64_t) * CHAR_BIT == 64,
    "VCB Barrett reduction requires 64-bit uint64_t"
);

#if defined(_MSC_VER)
#define VCB_NOINLINE __declspec(noinline)
#define VCB_NOOPTIMIZE __pragma(optimize("", off))
#define VCB_OPTIMIZE __pragma(optimize("", on))
#elif defined(__clang__)
#define VCB_NOINLINE __attribute__((noinline))
#define VCB_NOOPTIMIZE __attribute__((optnone))
#define VCB_OPTIMIZE
#elif defined(__GNUC__)
#define VCB_NOINLINE __attribute__((noinline))
#define VCB_NOOPTIMIZE __attribute__((optimize("O0")))
#define VCB_OPTIMIZE
#else
#error "VCB native sources require MSVC, Clang, or GCC"
#endif

#define N 256u
#define Q 3329u
#define Q_BARRETT_MU 1290167u
#define K 4u
#define LAYERS 84u
#define CODE_BLOCKS 2u
#define SYMBOLS_PER_BLOCK 84u
#define MESSAGE_BYTES 32u
#define POLY_BYTES 384u
#define POLY_VECTOR_BYTES 129024u
#define EK_SIZE 129056u
#define U_BYTES 1408u
#define CIPHERTEXT_SIZE 1576u
#define SHA3_RATE 136u

#define BCH_N 255u
#define BCH_K 131u
#define BCH_SHORTENED_N 252u
#define BCH_MESSAGE_BYTES 16u
#define BCH_PARITY_BITS 124u
#define BCH_T 16u
#define BCH_SYNDROMES 32u
#define BCH_LOCATOR_SIZE 33u
#define BCH_GENERATOR_SIZE 125u

typedef uint16_t Poly[N];
typedef Poly Vector[K];
typedef Poly Matrix[K][K];

typedef struct {
    uint64_t state[25];
    uint8_t buffer[SHA3_RATE];
    size_t used;
    size_t squeezed;
} Sponge;

static const uint64_t keccak_round_constants[24] = {
    UINT64_C(0x0000000000000001), UINT64_C(0x0000000000008082),
    UINT64_C(0x800000000000808a), UINT64_C(0x8000000080008000),
    UINT64_C(0x000000000000808b), UINT64_C(0x0000000080000001),
    UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008009),
    UINT64_C(0x000000000000008a), UINT64_C(0x0000000000000088),
    UINT64_C(0x0000000080008009), UINT64_C(0x000000008000000a),
    UINT64_C(0x000000008000808b), UINT64_C(0x800000000000008b),
    UINT64_C(0x8000000000008089), UINT64_C(0x8000000000008003),
    UINT64_C(0x8000000000008002), UINT64_C(0x8000000000000080),
    UINT64_C(0x000000000000800a), UINT64_C(0x800000008000000a),
    UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008080),
    UINT64_C(0x0000000080000001), UINT64_C(0x8000000080008008)
};

static const uint8_t keccak_rotations[24] = {
    1u, 3u, 6u, 10u, 15u, 21u, 28u, 36u,
    45u, 55u, 2u, 14u, 27u, 41u, 56u, 8u,
    25u, 43u, 62u, 18u, 39u, 61u, 20u, 44u
};

static const uint8_t keccak_permutation[24] = {
    10u, 7u, 11u, 17u, 18u, 3u, 5u, 16u,
    8u, 21u, 24u, 4u, 15u, 23u, 19u, 13u,
    12u, 2u, 20u, 14u, 22u, 9u, 6u, 1u
};

static const uint16_t zetas[128] = {
    1u, 1729u, 2580u, 3289u, 2642u, 630u, 1897u, 848u,
    1062u, 1919u, 193u, 797u, 2786u, 3260u, 569u, 1746u,
    296u, 2447u, 1339u, 1476u, 3046u, 56u, 2240u, 1333u,
    1426u, 2094u, 535u, 2882u, 2393u, 2879u, 1974u, 821u,
    289u, 331u, 3253u, 1756u, 1197u, 2304u, 2277u, 2055u,
    650u, 1977u, 2513u, 632u, 2865u, 33u, 1320u, 1915u,
    2319u, 1435u, 807u, 452u, 1438u, 2868u, 1534u, 2402u,
    2647u, 2617u, 1481u, 648u, 2474u, 3110u, 1227u, 910u,
    17u, 2761u, 583u, 2649u, 1637u, 723u, 2288u, 1100u,
    1409u, 2662u, 3281u, 233u, 756u, 2156u, 3015u, 3050u,
    1703u, 1651u, 2789u, 1789u, 1847u, 952u, 1461u, 2687u,
    939u, 2308u, 2437u, 2388u, 733u, 2337u, 268u, 641u,
    1584u, 2298u, 2037u, 3220u, 375u, 2549u, 2090u, 1645u,
    1063u, 319u, 2773u, 757u, 2099u, 561u, 2466u, 2594u,
    2804u, 1092u, 403u, 1026u, 1143u, 2150u, 2775u, 886u,
    1722u, 1212u, 1874u, 1029u, 2110u, 2935u, 885u, 2154u
};

static uint8_t gf_exp[510];
static uint8_t generator_bits[BCH_GENERATOR_SIZE];

static const uint8_t generator_bytes[BCH_MESSAGE_BYTES] = {
    0x11, 0xbc, 0xb6, 0xcc, 0xe6, 0x90, 0x69, 0x58,
    0xaa, 0x17, 0xf2, 0x23, 0x10, 0x50, 0xeb, 0x39
};

static void secure_zero(void *pointer, size_t length)
{
    volatile uint8_t *bytes = (volatile uint8_t *)pointer;

    while (length-- > 0u) {
        *bytes++ = 0;
    }
}

VCB_NOOPTIMIZE
VCB_NOINLINE static uint32_t ct_select32(
    uint32_t left,
    uint32_t right,
    uint32_t mask
)
{
    uint32_t result = (left & mask) | (right & ~mask);
    secure_zero(&left, sizeof(left));
    secure_zero(&right, sizeof(right));
    secure_zero(&mask, sizeof(mask));
    return result;
}

VCB_NOOPTIMIZE
VCB_NOINLINE static uint8_t ct_select8(uint8_t left, uint8_t right, uint32_t mask)
{
    uint8_t result = (uint8_t)((left & mask) | (right & ~mask));
    secure_zero(&left, sizeof(left));
    secure_zero(&right, sizeof(right));
    secure_zero(&mask, sizeof(mask));
    return result;
}

VCB_OPTIMIZE

static uint64_t rotate_left(uint64_t value, uint8_t shift)
{
    return (value << shift) | (value >> (64u - shift));
}

static void keccak_permute(uint64_t state[25])
{
    uint64_t columns[5];
    uint64_t temporary;
    uint64_t current;
    uint32_t round;
    uint32_t index;

    for (round = 0; round < 24u; ++round) {
        for (index = 0; index < 5u; ++index) {
            columns[index] = state[index] ^ state[index + 5u] ^
                state[index + 10u] ^ state[index + 15u] ^ state[index + 20u];
        }
        for (index = 0; index < 5u; ++index) {
            temporary = columns[(index + 4u) % 5u] ^
                rotate_left(columns[(index + 1u) % 5u], 1u);
            state[index] ^= temporary;
            state[index + 5u] ^= temporary;
            state[index + 10u] ^= temporary;
            state[index + 15u] ^= temporary;
            state[index + 20u] ^= temporary;
        }

        temporary = state[1];
        for (index = 0; index < 24u; ++index) {
            uint32_t destination = keccak_permutation[index];
            current = state[destination];
            state[destination] = rotate_left(temporary, keccak_rotations[index]);
            temporary = current;
        }

        for (index = 0; index < 5u; ++index) {
            uint32_t row = 5u * index;
            columns[0] = state[row];
            columns[1] = state[row + 1u];
            columns[2] = state[row + 2u];
            columns[3] = state[row + 3u];
            columns[4] = state[row + 4u];
            state[row] = columns[0] ^ ((~columns[1]) & columns[2]);
            state[row + 1u] = columns[1] ^ ((~columns[2]) & columns[3]);
            state[row + 2u] = columns[2] ^ ((~columns[3]) & columns[4]);
            state[row + 3u] = columns[3] ^ ((~columns[4]) & columns[0]);
            state[row + 4u] = columns[4] ^ ((~columns[0]) & columns[1]);
        }
        state[0] ^= keccak_round_constants[round];
    }
    secure_zero(columns, sizeof(columns));
    secure_zero(&temporary, sizeof(temporary));
    secure_zero(&current, sizeof(current));
}

static void sponge_absorb_block(Sponge *sponge, const uint8_t *block)
{
    uint32_t index;

    for (index = 0; index < SHA3_RATE; ++index) {
        sponge->state[index / 8u] ^=
            (uint64_t)block[index] << (8u * (index % 8u));
    }
    keccak_permute(sponge->state);
}

static void sponge_init(Sponge *sponge)
{
    memset(sponge, 0, sizeof(*sponge));
}

static void sponge_update(Sponge *sponge, const uint8_t *data, size_t length)
{
    size_t offset = 0;

    while (offset < length) {
        size_t available = SHA3_RATE - sponge->used;
        size_t remaining = length - offset;
        size_t take = remaining < available ? remaining : available;
        memcpy(sponge->buffer + sponge->used, data + offset, take);
        sponge->used += take;
        offset += take;
        if (sponge->used == SHA3_RATE) {
            sponge_absorb_block(sponge, sponge->buffer);
            sponge->used = 0;
        }
    }
}

static void sponge_final(Sponge *sponge, uint8_t domain)
{
    memset(sponge->buffer + sponge->used, 0, SHA3_RATE - sponge->used);
    sponge->buffer[sponge->used] ^= domain;
    sponge->buffer[SHA3_RATE - 1u] ^= 0x80u;
    sponge_absorb_block(sponge, sponge->buffer);
    sponge->squeezed = 0;
}

static void shake_read(Sponge *sponge, uint8_t *output, size_t length)
{
    size_t offset;

    for (offset = 0; offset < length; ++offset) {
        size_t position;
        if (sponge->squeezed == SHA3_RATE) {
            keccak_permute(sponge->state);
            sponge->squeezed = 0;
        }
        position = sponge->squeezed;
        output[offset] = (uint8_t)(sponge->state[position / 8u] >>
            (8u * (position % 8u)));
        sponge->squeezed++;
    }
}

static void sha3_256(Sponge *sponge, uint8_t output[32])
{
    sponge_final(sponge, 0x06u);
    shake_read(sponge, output, 32u);
    secure_zero(sponge, sizeof(*sponge));
}

static void derive_kdf(
    const uint8_t message[MESSAGE_BYTES],
    const uint8_t ciphertext[CIPHERTEXT_SIZE],
    uint8_t output[32]
)
{
    static const uint8_t prefix[] = "VCB-KEM-1024/v0.4/KDF";
    Sponge sponge;

    sponge_init(&sponge);
    sponge_update(&sponge, prefix, sizeof(prefix) - 1u);
    sponge_update(&sponge, message, MESSAGE_BYTES);
    sponge_update(&sponge, ciphertext, CIPHERTEXT_SIZE);
    sponge_final(&sponge, 0x1fu);
    shake_read(&sponge, output, 32u);
    secure_zero(&sponge, sizeof(sponge));
}

static void hash_h(
    const uint8_t *label,
    size_t label_length,
    const uint8_t input[32],
    uint8_t output[32]
)
{
    static const uint8_t prefix[] = "VCB-KEM-1024/v0.4/H";
    Sponge sponge;

    sponge_init(&sponge);
    sponge_update(&sponge, prefix, sizeof(prefix) - 1u);
    sponge_update(&sponge, label, label_length);
    sponge_update(&sponge, input, 32u);
    sha3_256(&sponge, output);
}

static void xof_init(
    Sponge *sponge,
    const uint8_t seed[32],
    const uint8_t *label,
    uint8_t label_length,
    uint8_t first_index,
    uint8_t second_index
)
{
    static const uint8_t prefix[] = "VCB-KEM-1024/v0.4/X";
    uint8_t indices[2];

    indices[0] = first_index;
    indices[1] = second_index;
    sponge_init(sponge);
    sponge_update(sponge, prefix, sizeof(prefix) - 1u);
    sponge_update(sponge, &label_length, 1u);
    sponge_update(sponge, label, label_length);
    sponge_update(sponge, seed, 32u);
    sponge_update(sponge, indices, 2u);
    sponge_final(sponge, 0x1fu);
    secure_zero(indices, sizeof(indices));
}

static uint32_t ct_nonzero(uint32_t value)
{
    return (value | (0u - value)) >> 31;
}

static uint32_t ct_equal(uint32_t left, uint32_t right)
{
    return 1u ^ ct_nonzero(left ^ right);
}

static uint32_t ct_lte(uint32_t left, uint32_t right)
{
    return (uint32_t)(left <= right);
}

static uint32_t ct_mask(uint32_t bit)
{
    return 0u - bit;
}

static uint8_t gf_multiply(uint8_t left_operand, uint8_t right_operand)
{
    uint32_t left = left_operand;
    uint32_t right = right_operand;
    uint32_t result = 0;
    uint32_t round;

    for (round = 0; round < 8u; ++round) {
        result = ct_select32(
            result ^ left, result, ct_mask(right & 1u)
        );
        right >>= 1;
        left <<= 1;
        left = ct_select32(
            left ^ 0x11du, left, ct_mask((left >> 8) & 1u)
        );
    }
    return (uint8_t)(result & 0xffu);
}

static uint8_t gf_divide(uint8_t numerator, uint8_t denominator)
{
    uint32_t inverse = 1;
    uint32_t base = denominator;
    uint32_t exponent = 254;
    uint32_t round;

    for (round = 0; round < 8u; ++round) {
        uint32_t product = gf_multiply((uint8_t)inverse, (uint8_t)base);
        uint32_t mask = ct_mask(exponent & 1u);
        inverse = (product & mask) | (inverse & ~mask);
        base = gf_multiply((uint8_t)base, (uint8_t)base);
        exponent >>= 1;
    }
    return gf_multiply(numerator, (uint8_t)inverse);
}

static void calculate_syndromes(
    const uint8_t codeword[BCH_N],
    uint8_t values[BCH_SYNDROMES]
)
{
    uint32_t power;

    /* Binary input, highest degree first. Only public loop indices select
     * powers of alpha. Every bit contributes through a full-width mask. */
    for (power = 1; power <= BCH_SYNDROMES; ++power) {
        uint32_t sum = 0;
        uint32_t index;
        for (index = 0; index < BCH_N; ++index) {
            uint32_t exponent = (BCH_N - 1u - index) * power;
            sum ^= gf_exp[exponent % BCH_N] & ct_mask(codeword[index]);
        }
        values[power - 1u] = (uint8_t)sum;
    }
}

static void encode_full(
    const uint8_t message[BCH_K],
    uint8_t encoded[BCH_N]
)
{
    uint8_t work[BCH_N];
    uint32_t position;
    uint32_t offset;

    memcpy(work, message, BCH_K);
    memset(work + BCH_K, 0, BCH_PARITY_BITS);
    for (position = 0; position < BCH_K; ++position) {
        uint32_t mask = ct_mask(work[position]);
        for (offset = 0; offset < BCH_GENERATOR_SIZE; ++offset) {
            work[position + offset] = ct_select8(
                (uint8_t)(work[position + offset] ^ generator_bits[offset]),
                work[position + offset], mask
            );
        }
    }
    memcpy(encoded, message, BCH_K);
    memcpy(encoded + BCH_K, work + BCH_K, BCH_PARITY_BITS);
    secure_zero(work, sizeof(work));
}

static uint32_t error_locator(
    const uint8_t values[BCH_SYNDROMES],
    uint8_t locator[BCH_LOCATOR_SIZE]
)
{
    uint8_t previous_locator[BCH_LOCATOR_SIZE];
    uint8_t old_locator[BCH_LOCATOR_SIZE];
    uint8_t updates[BCH_LOCATOR_SIZE];
    uint32_t degree = 0;
    uint32_t shift = 1;
    uint32_t previous_discrepancy = 1;
    uint32_t step;
    uint32_t index;

    memset(locator, 0, BCH_LOCATOR_SIZE);
    memset(previous_locator, 0, BCH_LOCATOR_SIZE);
    locator[0] = 1;
    previous_locator[0] = 1;

    for (step = 0; step < BCH_SYNDROMES; ++step) {
        uint32_t discrepancy = values[step];
        uint32_t nonzero_mask;
        uint32_t update_mask;
        uint32_t updated_degree;
        uint8_t scale;

        for (index = 1; index < BCH_LOCATOR_SIZE; ++index) {
            uint32_t previous_value;
            uint32_t public_index_valid = ct_lte(index, step);
            uint32_t previous_index = step - index;
            uint32_t degree_mask = ct_mask(ct_lte(index, degree));

            previous_value = values[previous_index & 31u] &
                ct_mask(public_index_valid);
            discrepancy = ct_select32(
                discrepancy ^ gf_multiply(locator[index], (uint8_t)previous_value),
                discrepancy, degree_mask
            );
        }

        nonzero_mask = ct_mask(ct_nonzero(discrepancy));
        memcpy(old_locator, locator, BCH_LOCATOR_SIZE);
        scale = gf_divide((uint8_t)discrepancy, (uint8_t)previous_discrepancy);
        memset(updates, 0, BCH_LOCATOR_SIZE);
        for (index = 0; index < BCH_LOCATOR_SIZE; ++index) {
            uint32_t product = gf_multiply(scale, previous_locator[index]);
            uint32_t destination;
            for (destination = 0; destination < BCH_LOCATOR_SIZE; ++destination) {
                uint32_t destination_mask = ct_mask(
                    ct_equal(destination, index + shift)
                );
                updates[destination] = ct_select8(
                    (uint8_t)(updates[destination] ^ product),
                    updates[destination], destination_mask
                );
            }
        }
        for (index = 0; index < BCH_LOCATOR_SIZE; ++index) {
            locator[index] = ct_select8(
                (uint8_t)(locator[index] ^ updates[index]),
                locator[index], nonzero_mask
            );
        }

        update_mask = nonzero_mask & ct_mask(ct_lte(2u * degree, step));
        updated_degree = step + 1u - degree;
        degree = ct_select32(updated_degree, degree, update_mask);
        for (index = 0; index < BCH_LOCATOR_SIZE; ++index) {
            previous_locator[index] = ct_select8(
                old_locator[index], previous_locator[index], update_mask
            );
        }
        previous_discrepancy = ct_select32(
            discrepancy, previous_discrepancy, update_mask
        );
        shift = ct_select32(1u, shift + 1u, update_mask);
    }
    secure_zero(previous_locator, sizeof(previous_locator));
    secure_zero(old_locator, sizeof(old_locator));
    secure_zero(updates, sizeof(updates));
    return degree;
}

static uint32_t locator_roots(
    const uint8_t locator[BCH_LOCATOR_SIZE],
    uint32_t degree,
    uint8_t root_flags[BCH_N]
)
{
    uint32_t root_count = 0;
    uint32_t location;
    uint32_t index;

    for (location = 0; location < BCH_N; ++location) {
        uint8_t inverse_location = gf_exp[
            location == 0u ? 0u : BCH_N - location
        ];
        uint32_t value = 0;

        for (index = BCH_LOCATOR_SIZE; index-- > 0;) {
            uint32_t coefficient = ct_select32(
                locator[index], 0u, ct_mask(ct_lte(index, degree))
            );
            value = gf_multiply((uint8_t)value, inverse_location) ^ coefficient;
        }
        root_flags[location] = (uint8_t)(1u ^ ct_nonzero(value));
        root_count += root_flags[location];
    }
    return root_count;
}

static void decode_validated(
    const uint8_t received[BCH_SHORTENED_N],
    uint8_t output[BCH_MESSAGE_BYTES],
    uint32_t *valid_output
)
{
    uint8_t full[BCH_N];
    uint8_t values[BCH_SYNDROMES];
    uint8_t locator[BCH_LOCATOR_SIZE];
    uint8_t root_flags[BCH_N];
    uint8_t corrected[BCH_N];
    uint8_t corrected_values[BCH_SYNDROMES];
    uint8_t message[BCH_K];
    uint8_t encoded[BCH_N];
    uint32_t degree;
    uint32_t root_count;
    uint32_t syndrome_bits = 0;
    uint32_t corrected_syndrome_bits = 0;
    uint32_t difference = 0;
    uint32_t has_error;
    uint32_t correction_mask;
    uint32_t degree_valid;
    uint32_t roots_valid;
    uint32_t path_valid;
    uint32_t valid;
    uint32_t index;

    memset(full, 0, 3);
    memcpy(full + 3, received, BCH_SHORTENED_N);
    calculate_syndromes(full, values);
    for (index = 0; index < BCH_SYNDROMES; ++index) {
        syndrome_bits |= values[index];
    }
    has_error = ct_nonzero(syndrome_bits);

    degree = error_locator(values, locator);
    root_count = locator_roots(locator, degree, root_flags);
    memcpy(corrected, full, BCH_N);
    correction_mask = ct_mask(has_error);
    for (index = 0; index < BCH_N; ++index) {
        corrected[BCH_N - 1u - index] = ct_select8(
            (uint8_t)(corrected[BCH_N - 1u - index] ^ root_flags[index]),
            corrected[BCH_N - 1u - index], correction_mask
        );
    }

    calculate_syndromes(corrected, corrected_values);
    for (index = 0; index < BCH_SYNDROMES; ++index) {
        corrected_syndrome_bits |= corrected_values[index];
    }
    memset(message, 0, 3);
    memcpy(message + 3, corrected + 3, BCH_K - 3u);
    encode_full(message, encoded);
    for (index = 0; index < BCH_N; ++index) {
        difference |= encoded[index] ^ corrected[index];
    }

    degree_valid = ct_lte(1u, degree) & ct_lte(degree, BCH_T);
    roots_valid = ct_equal(root_count, degree);
    path_valid = (1u - has_error) |
        (has_error & degree_valid & roots_valid);
    valid = path_valid & (1u ^ ct_nonzero(corrected_syndrome_bits)) &
        (1u ^ ct_nonzero(difference));

    for (index = 0; index < BCH_MESSAGE_BYTES; ++index) {
        uint32_t bit;
        uint32_t packed = 0;
        for (bit = 0; bit < 8u; ++bit) {
            packed |= (uint32_t)corrected[3u + index * 8u + bit] << (7u - bit);
        }
        output[index] = ct_select8((uint8_t)packed, 0u, ct_mask(valid));
    }
    *valid_output = valid;
    secure_zero(full, sizeof(full));
    secure_zero(values, sizeof(values));
    secure_zero(locator, sizeof(locator));
    secure_zero(root_flags, sizeof(root_flags));
    secure_zero(corrected, sizeof(corrected));
    secure_zero(corrected_values, sizeof(corrected_values));
    secure_zero(message, sizeof(message));
    secure_zero(encoded, sizeof(encoded));
}

static void encode_message_block(
    const uint8_t input[BCH_MESSAGE_BYTES],
    uint8_t encoded[BCH_SHORTENED_N]
)
{
    uint8_t message[BCH_K];
    uint8_t full[BCH_N];
    uint32_t index;

    memset(message, 0, 3);
    for (index = 0; index < BCH_MESSAGE_BYTES; ++index) {
        uint32_t bit;
        for (bit = 0; bit < 8u; ++bit) {
            message[3u + index * 8u + bit] =
                (input[index] >> (7u - bit)) & 1u;
        }
    }
    encode_full(message, full);
    memcpy(encoded, full + 3, BCH_SHORTENED_N);
    secure_zero(message, sizeof(message));
    secure_zero(full, sizeof(full));
}

_Static_assert(
    (uint64_t)Q_BARRETT_MU * Q <= UINT64_C(4294967296) &&
        (uint64_t)(Q_BARRETT_MU + 1u) * Q > UINT64_C(4294967296),
    "Q_BARRETT_MU must be floor(2^32 / Q)"
);
_Static_assert(
    Q <= UINT16_MAX && 2u * (Q - 1u) < UINT32_MAX &&
        2u * (uint32_t)(Q - 1u) * (Q - 1u) <= UINT32_MAX &&
        (((uint32_t)(Q - 1u) << 11) + Q / 2u) <= UINT32_MAX &&
        (uint64_t)UINT32_MAX * Q_BARRETT_MU <= UINT64_MAX,
    "PKE operands must fit the fixed-width reduction bounds"
);

static uint32_t reduce_once_q(uint32_t value)
{
    return value - (Q & ct_mask(ct_lte(Q, value)));
}

static uint16_t reduce_q(uint32_t value)
{
    uint32_t quotient = (uint32_t)(
        ((uint64_t)value * Q_BARRETT_MU) >> 32
    );
    uint32_t remainder = value - quotient * Q;
    return (uint16_t)reduce_once_q(remainder);
}

static uint32_t quotient_q(uint32_t value)
{
    uint32_t quotient = (uint32_t)(
        ((uint64_t)value * Q_BARRETT_MU) >> 32
    );
    uint32_t remainder = value - quotient * Q;
    return quotient + ct_lte(Q, remainder);
}

static uint16_t modular_add(uint16_t left, uint16_t right)
{
    return (uint16_t)reduce_once_q((uint32_t)left + right);
}

static uint16_t modular_subtract(uint16_t left, uint16_t right)
{
    return (uint16_t)reduce_once_q((uint32_t)left + Q - right);
}

static void poly_add(Poly output, const Poly left, const Poly right)
{
    uint32_t index;

    for (index = 0; index < N; ++index) {
        output[index] = modular_add(left[index], right[index]);
    }
}

static void ntt(Poly output, const Poly input)
{
    /* Keep the public running index explicit even under loop strength reduction. */
    volatile uint32_t zeta_index = 1;
    uint32_t length;
    uint32_t index;

    for (index = 0; index < N; ++index) {
        output[index] = input[index];
    }
    for (length = 128u; length >= 2u; length /= 2u) {
        uint32_t start;
        for (start = 0; start < N; start += 2u * length) {
            uint32_t zeta = zetas[zeta_index++];
            uint32_t offset;
            for (offset = start; offset < start + length; ++offset) {
                uint16_t product = reduce_q(zeta * output[offset + length]);
                output[offset + length] = modular_subtract(
                    output[offset], product
                );
                output[offset] = modular_add(output[offset], product);
            }
        }
    }
}

static void intt(Poly output, const Poly input)
{
    uint32_t zeta_index = 127;
    uint32_t length;
    uint32_t index;

    for (index = 0; index < N; ++index) {
        output[index] = input[index];
    }
    for (length = 2u; length <= 128u; length *= 2u) {
        uint32_t start;
        for (start = 0; start < N; start += 2u * length) {
            uint32_t zeta = zetas[zeta_index--];
            uint32_t offset;
            for (offset = start; offset < start + length; ++offset) {
                uint16_t previous = output[offset];
                uint16_t difference = modular_subtract(
                    output[offset + length], previous
                );
                output[offset] = modular_add(
                    previous, output[offset + length]
                );
                output[offset + length] = reduce_q(zeta * difference);
            }
        }
    }
    for (index = 0; index < N; ++index) {
        output[index] = reduce_q(3303u * output[index]);
    }
}

static void multiply_ntt(Poly output, const Poly left, const Poly right)
{
    uint32_t group;

    for (group = 0; group < N / 4u; ++group) {
        uint32_t pair;
        uint32_t zeta = zetas[64u + group];
        for (pair = 0; pair < 2u; ++pair) {
            uint32_t index = 4u * group + 2u * pair;
            uint32_t factor = pair == 0u ? zeta : Q - zeta;
            uint32_t a0 = left[index];
            uint32_t a1 = left[index + 1u];
            uint32_t b0 = right[index];
            uint32_t b1 = right[index + 1u];
            uint16_t first = reduce_q(a0 * b0);
            uint16_t second = reduce_q(reduce_q(factor * a1) * b1);
            output[index] = modular_add(first, second);
            output[index + 1u] = reduce_q(a0 * b1 + a1 * b0);
        }
    }
}

static void sample_poly(
    Poly output,
    const uint8_t seed[32],
    const uint8_t *label,
    uint8_t label_length,
    uint8_t layer,
    uint8_t index
)
{
    Sponge sponge;
    uint8_t data[N / 4u];
    uint32_t coefficient;

    xof_init(&sponge, seed, label, label_length, layer, index);
    shake_read(&sponge, data, sizeof(data));
    for (coefficient = 0; coefficient < N; ++coefficient) {
        uint32_t shift = 2u * (coefficient & 3u);
        uint32_t pair = data[coefficient >> 2] >> shift;
        uint16_t left = (uint16_t)(pair & 1u);
        uint16_t right = (uint16_t)((pair >> 1) & 1u);
        output[coefficient] = modular_subtract(left, right);
    }
    secure_zero(data, sizeof(data));
    secure_zero(&sponge, sizeof(sponge));
}

static void sample_matrix(Matrix matrix, const uint8_t seed[32])
{
    static const uint8_t label = 'A';
    uint32_t row;
    uint32_t column;

    for (row = 0; row < K; ++row) {
        for (column = 0; column < K; ++column) {
            Sponge sponge;
            uint32_t accepted = 0;
            xof_init(&sponge, seed, &label, 1u, (uint8_t)row, (uint8_t)column);
            while (accepted < N) {
                uint8_t data[3];
                uint32_t first;
                uint32_t second;
                shake_read(&sponge, data, sizeof(data));
                first = (uint32_t)data[0] | ((uint32_t)(data[1] & 0x0fu) << 8);
                second = (uint32_t)(data[1] >> 4) | ((uint32_t)data[2] << 4);
                if (first < Q) {
                    matrix[row][column][accepted++] = (uint16_t)first;
                }
                if (second < Q && accepted < N) {
                    matrix[row][column][accepted++] = (uint16_t)second;
                }
                secure_zero(data, sizeof(data));
            }
            secure_zero(&sponge, sizeof(sponge));
        }
    }
}

static void matrix_ntt(Matrix matrix)
{
    uint32_t row;
    uint32_t column;

    for (row = 0; row < K; ++row) {
        for (column = 0; column < K; ++column) {
            ntt(matrix[row][column], matrix[row][column]);
        }
    }
}

static void vector_ntt(Vector output, const Vector input)
{
    uint32_t row;

    for (row = 0; row < K; ++row) {
        ntt(output[row], input[row]);
    }
}

static void matrix_vector(
    Vector output,
    const Matrix matrix,
    const Vector vector,
    int transpose
)
{
    uint32_t row;
    uint32_t column;

    for (row = 0; row < K; ++row) {
        Poly accumulator;
        Poly product;
        memset(accumulator, 0, sizeof(accumulator));
        for (column = 0; column < K; ++column) {
            if (transpose) {
                multiply_ntt(product, matrix[column][row], vector[column]);
            } else {
                multiply_ntt(product, matrix[row][column], vector[column]);
            }
            poly_add(accumulator, accumulator, product);
        }
        intt(output[row], accumulator);
        secure_zero(accumulator, sizeof(accumulator));
        secure_zero(product, sizeof(product));
    }
}

/* v0.4 retains only coefficients 0 and 1 of the negacyclic dot product.
 * For i > b, X^i X^(N+b-i) = -X^b, so use (Q - left[i]) there.
 * Reduce each row separately. Both inputs are canonical residues. */
_Static_assert(CODE_BLOCKS == 2u, "dot_prefix requires coordinates 0 and 1");
_Static_assert(N <= UINT32_MAX / Q / (Q - 1u), "dot_prefix row overflow");

static void dot_prefix(uint16_t output[CODE_BLOCKS], const Vector left, const Vector right)
{
    uint32_t row;

    output[0] = 0;
    output[1] = 0;
    for (row = 0; row < K; ++row) {
        uint32_t i;
        uint32_t c0 = (uint32_t)left[row][0] * right[row][0]
                    + (Q - left[row][1]) * right[row][N - 1u];
        uint32_t c1 = (uint32_t)left[row][0] * right[row][1]
                    + (uint32_t)left[row][1] * right[row][0];
        for (i = 2; i < N; ++i) {
            uint32_t neg = Q - left[row][i];
            c0 += neg * right[row][N - i];
            c1 += neg * right[row][N + 1u - i];
        }
        output[0] = modular_add(output[0], reduce_q(c0));
        output[1] = modular_add(output[1], reduce_q(c1));
    }
}

static void pack_poly12(uint8_t output[POLY_BYTES], const Poly input)
{
    uint32_t index;

    for (index = 0; index < N; index += 2u) {
        uint32_t first = input[index];
        uint32_t second = input[index + 1u];
        output[(index / 2u) * 3u] = (uint8_t)first;
        output[(index / 2u) * 3u + 1u] =
            (uint8_t)((first >> 8) | ((second & 0x0fu) << 4));
        output[(index / 2u) * 3u + 2u] = (uint8_t)(second >> 4);
    }
}

static void unpack_poly12(Poly output, const uint8_t input[POLY_BYTES])
{
    uint32_t index;

    for (index = 0; index < N; index += 2u) {
        const uint8_t *packed = input + (index / 2u) * 3u;
        output[index] = (uint16_t)(
            (uint32_t)packed[0] | ((uint32_t)(packed[1] & 0x0fu) << 8)
        );
        output[index + 1u] = (uint16_t)(
            (uint32_t)(packed[1] >> 4) | ((uint32_t)packed[2] << 4)
        );
    }
}

static int validate_packed12(const uint8_t *input, uint32_t polynomial_count)
{
    uint32_t invalid = 0;
    uint32_t index;
    uint32_t count = polynomial_count * (N / 2u);

    for (index = 0; index < count; ++index) {
        const uint8_t *packed = input + (size_t)index * 3u;
        uint32_t first = (uint32_t)packed[0] |
            ((uint32_t)(packed[1] & 0x0fu) << 8);
        uint32_t second = (uint32_t)(packed[1] >> 4) |
            ((uint32_t)packed[2] << 4);
        invalid |= (uint32_t)(first >= Q) | (uint32_t)(second >= Q);
    }
    return invalid == 0u;
}

static void pack11(uint8_t output[U_BYTES], const uint16_t *input)
{
    uint64_t accumulator = 0;
    uint32_t bit_count = 0;
    uint32_t input_index;
    uint32_t output_index = 0;

    for (input_index = 0; input_index < K * N; ++input_index) {
        accumulator |= (uint64_t)input[input_index] << bit_count;
        bit_count += 11u;
        while (bit_count >= 8u) {
            output[output_index++] = (uint8_t)accumulator;
            accumulator >>= 8;
            bit_count -= 8u;
        }
    }
}

static void unpack11(uint16_t *output, const uint8_t input[U_BYTES])
{
    uint64_t accumulator = 0;
    uint32_t bit_count = 0;
    uint32_t input_index = 0;
    uint32_t output_index;

    for (output_index = 0; output_index < K * N; ++output_index) {
        while (bit_count < 11u) {
            accumulator |= (uint64_t)input[input_index++] << bit_count;
            bit_count += 8u;
        }
        output[output_index] = (uint16_t)(accumulator & 0x7ffu);
        accumulator >>= 11;
        bit_count -= 11u;
    }
}

static uint16_t decompress(uint16_t value, uint32_t width)
{
    return (uint16_t)((Q * value + (1u << (width - 1u))) >> width);
}

static uint16_t compress(uint16_t value, uint32_t width)
{
    uint32_t scaled = ((uint32_t)value << width) + Q / 2u;
    uint32_t compressed = quotient_q(scaled);
    return (uint16_t)(compressed & ((1u << width) - 1u));
}

static uint16_t symbol_level(uint32_t value)
{
    return (uint16_t)((Q * value + 4u) >> 3);
}

static void message_levels(
    const uint8_t message[MESSAGE_BYTES],
    uint16_t levels[CODE_BLOCKS][LAYERS]
)
{
    uint32_t block;

    for (block = 0; block < CODE_BLOCKS; ++block) {
        uint8_t encoded[BCH_SHORTENED_N];
        uint32_t symbol;
        encode_message_block(message + block * BCH_MESSAGE_BYTES, encoded);
        for (symbol = 0; symbol < SYMBOLS_PER_BLOCK; ++symbol) {
            uint32_t offset = 3u * symbol;
            uint32_t gray = 4u * encoded[offset] + 2u * encoded[offset + 1u] +
                encoded[offset + 2u];
            uint32_t value = gray ^ (gray >> 1);
            value ^= value >> 2;
            levels[block][symbol] = symbol_level(value);
        }
        secure_zero(encoded, sizeof(encoded));
    }
}

static uint32_t circular_distance(uint16_t left, uint16_t right)
{
    uint32_t forward = modular_subtract(left, right);
    uint32_t backward = modular_subtract(right, left);
    uint32_t mask = ct_mask((uint32_t)(forward < backward));
    return ct_select32(forward, backward, mask);
}

static void demodulate_block(
    const uint16_t values[LAYERS],
    uint8_t bits[BCH_SHORTENED_N]
)
{
    uint32_t index;

    for (index = 0; index < LAYERS; ++index) {
        uint32_t symbol = 0;
        uint32_t candidate;
        uint32_t best_distance = circular_distance(values[index], 0u);
        for (candidate = 1; candidate < 8u; ++candidate) {
            uint16_t level = symbol_level(candidate);
            uint32_t distance = circular_distance(values[index], level);
            uint32_t update_mask = ct_mask((uint32_t)(distance < best_distance));
            symbol = ct_select32(candidate, symbol, update_mask);
            best_distance = ct_select32(distance, best_distance, update_mask);
        }
        {
            uint32_t gray = symbol ^ (symbol >> 1);
            bits[3u * index] = (uint8_t)((gray >> 2) & 1u);
            bits[3u * index + 1u] = (uint8_t)((gray >> 1) & 1u);
            bits[3u * index + 2u] = (uint8_t)(gray & 1u);
        }
    }
}

static void generate_key_core(
    const uint8_t d[32],
    uint8_t encapsulation_key[EK_SIZE],
    uint8_t secret_key[POLY_VECTOR_BYTES]
)
{
    static const uint8_t rho_label[] = "rho";
    static const uint8_t sigma_label[] = "sigma";
    static const uint8_t secret_label = 's';
    static const uint8_t error_label = 'e';
    uint8_t rho[32];
    uint8_t sigma[32];
    Matrix matrix;
    uint32_t layer;
    uint32_t row;

    hash_h(rho_label, sizeof(rho_label) - 1u, d, rho);
    hash_h(sigma_label, sizeof(sigma_label) - 1u, d, sigma);
    sample_matrix(matrix, rho);
    matrix_ntt(matrix);
    for (layer = 0; layer < LAYERS; ++layer) {
        Vector secret;
        Vector error;
        Vector secret_ntt;
        Vector product;
        for (row = 0; row < K; ++row) {
            sample_poly(
                secret[row], sigma, &secret_label, 1u,
                (uint8_t)layer, (uint8_t)row
            );
            sample_poly(
                error[row], sigma, &error_label, 1u,
                (uint8_t)layer, (uint8_t)row
            );
        }
        vector_ntt(secret_ntt, secret);
        matrix_vector(product, matrix, secret_ntt, 0);
        for (row = 0; row < K; ++row) {
            Poly public_poly;
            size_t offset = ((size_t)layer * K + row) * POLY_BYTES;
            poly_add(public_poly, product[row], error[row]);
            pack_poly12(encapsulation_key + offset, public_poly);
            pack_poly12(secret_key + offset, secret[row]);
            secure_zero(public_poly, sizeof(public_poly));
        }
        secure_zero(secret, sizeof(secret));
        secure_zero(error, sizeof(error));
        secure_zero(secret_ntt, sizeof(secret_ntt));
        secure_zero(product, sizeof(product));
    }
    memcpy(encapsulation_key + POLY_VECTOR_BYTES, rho, 32u);
    secure_zero(rho, sizeof(rho));
    secure_zero(sigma, sizeof(sigma));
}

static void encrypt_core(
    const uint8_t encapsulation_key[EK_SIZE],
    const uint8_t message[MESSAGE_BYTES],
    const uint8_t coins[32],
    uint8_t ciphertext[CIPHERTEXT_SIZE]
)
{
    static const uint8_t ephemeral_label = 'r';
    static const uint8_t error1_label[] = "e1";
    static const uint8_t error2_label[] = "e2";
    Matrix matrix;
    Vector ephemeral;
    Vector ephemeral_ntt;
    Vector error1;
    Vector first;
    uint16_t levels[CODE_BLOCKS][LAYERS];
    uint16_t compressed_u[K * N];
    uint32_t row;
    uint32_t layer;

    message_levels(message, levels);
    sample_matrix(matrix, encapsulation_key + POLY_VECTOR_BYTES);
    matrix_ntt(matrix);
    for (row = 0; row < K; ++row) {
        sample_poly(ephemeral[row], coins, &ephemeral_label, 1u, 0u, (uint8_t)row);
        sample_poly(error1[row], coins, error1_label, 2u, 0u, (uint8_t)row);
    }
    vector_ntt(ephemeral_ntt, ephemeral);
    matrix_vector(first, matrix, ephemeral_ntt, 1);
    for (row = 0; row < K; ++row) {
        Poly sum;
        uint32_t index;
        poly_add(sum, first[row], error1[row]);
        for (index = 0; index < N; ++index) {
            compressed_u[row * N + index] = compress(sum[index], 11u);
        }
        secure_zero(sum, sizeof(sum));
    }
    pack11(ciphertext, compressed_u);

    for (layer = 0; layer < LAYERS; ++layer) {
        Vector public_vector;
        uint16_t value_poly[CODE_BLOCKS];
        Poly error2;
        uint32_t block;
        for (row = 0; row < K; ++row) {
            size_t offset = ((size_t)layer * K + row) * POLY_BYTES;
            unpack_poly12(public_vector[row], encapsulation_key + offset);
        }
        dot_prefix(value_poly, public_vector, ephemeral);
        sample_poly(error2, coins, error2_label, 2u, (uint8_t)layer, 0u);
        for (block = 0; block < CODE_BLOCKS; ++block) {
            uint32_t value = modular_add(
                modular_add(value_poly[block], error2[block]), levels[block][layer]
            );
            ciphertext[U_BYTES + block * LAYERS + layer] =
                (uint8_t)compress((uint16_t)value, 8u);
        }
        secure_zero(value_poly, sizeof(value_poly));
        secure_zero(error2, sizeof(error2));
    }
    secure_zero(ephemeral, sizeof(ephemeral));
    secure_zero(ephemeral_ntt, sizeof(ephemeral_ntt));
    secure_zero(error1, sizeof(error1));
    secure_zero(first, sizeof(first));
    secure_zero(levels, sizeof(levels));
    secure_zero(compressed_u, sizeof(compressed_u));
}

static void decrypt_core(
    const uint8_t secret_key[POLY_VECTOR_BYTES],
    const uint8_t ciphertext[CIPHERTEXT_SIZE],
    uint8_t message[MESSAGE_BYTES]
)
{
    uint16_t compressed_u[K * N];
    Vector u;
    uint16_t received[CODE_BLOCKS][LAYERS];
    uint32_t all_valid = 1;
    uint32_t row;
    uint32_t layer;
    uint32_t block;

    unpack11(compressed_u, ciphertext);
    for (row = 0; row < K; ++row) {
        uint32_t index;
        for (index = 0; index < N; ++index) {
            u[row][index] = decompress(compressed_u[row * N + index], 11u);
        }
    }
    for (layer = 0; layer < LAYERS; ++layer) {
        Vector secret;
        uint16_t product[CODE_BLOCKS];
        for (row = 0; row < K; ++row) {
            size_t offset = ((size_t)layer * K + row) * POLY_BYTES;
            unpack_poly12(secret[row], secret_key + offset);
        }
        dot_prefix(product, secret, u);
        for (block = 0; block < CODE_BLOCKS; ++block) {
            uint16_t v = decompress(ciphertext[U_BYTES + block * LAYERS + layer], 8u);
            received[block][layer] = modular_subtract(v, product[block]);
        }
        secure_zero(secret, sizeof(secret));
        secure_zero(product, sizeof(product));
    }
    for (block = 0; block < CODE_BLOCKS; ++block) {
        uint8_t bits[BCH_SHORTENED_N];
        uint32_t valid;
        demodulate_block(received[block], bits);
        decode_validated(bits, message + block * BCH_MESSAGE_BYTES, &valid);
        all_valid &= valid;
        secure_zero(bits, sizeof(bits));
        secure_zero(&valid, sizeof(valid));
    }
    for (block = 0; block < MESSAGE_BYTES; ++block) {
        message[block] = ct_select8(message[block], 0u, ct_mask(all_valid));
    }
    secure_zero(compressed_u, sizeof(compressed_u));
    secure_zero(u, sizeof(u));
    secure_zero(received, sizeof(received));
    secure_zero(&all_valid, sizeof(all_valid));
}

static int get_bytes(
    PyObject *argument,
    Py_ssize_t expected_length,
    const char *name,
    const uint8_t **output
)
{
    if (!PyBytes_Check(argument)) {
        PyErr_Format(PyExc_TypeError, "%s must be bytes", name);
        return -1;
    }
    if (PyBytes_GET_SIZE(argument) != expected_length) {
        PyErr_Format(
            PyExc_ValueError, "%s must contain exactly %zd bytes",
            name, expected_length
        );
        return -1;
    }
    *output = (const uint8_t *)PyBytes_AS_STRING(argument);
    return 0;
}

static int parse_match(PyObject *argument)
{
    long value;

    if (!PyLong_Check(argument)) {
        PyErr_SetString(PyExc_TypeError, "match must be int");
        return -1;
    }
    value = PyLong_AsLong(argument);
    if (value == -1 && PyErr_Occurred()) {
        return -1;
    }
    if (value != 0 && value != 1) {
        PyErr_SetString(PyExc_ValueError, "match must be 0 or 1");
        return -1;
    }
    return (int)value;
}

static PyObject *native_generate_key(PyObject *self, PyObject *argument)
{
    const uint8_t *d;
    PyObject *encapsulation_key;
    PyObject *secret_key;
    PyObject *result;

    (void)self;
    if (get_bytes(argument, 32, "d", &d) < 0) {
        return NULL;
    }
    encapsulation_key = PyBytes_FromStringAndSize(NULL, EK_SIZE);
    if (encapsulation_key == NULL) {
        return NULL;
    }
    secret_key = PyBytes_FromStringAndSize(NULL, POLY_VECTOR_BYTES);
    if (secret_key == NULL) {
        Py_DECREF(encapsulation_key);
        return NULL;
    }
    Py_BEGIN_ALLOW_THREADS
    generate_key_core(
        d,
        (uint8_t *)PyBytes_AS_STRING(encapsulation_key),
        (uint8_t *)PyBytes_AS_STRING(secret_key)
    );
    Py_END_ALLOW_THREADS
    result = PyTuple_Pack(2, encapsulation_key, secret_key);
    if (result == NULL) {
        secure_zero(PyBytes_AS_STRING(secret_key), POLY_VECTOR_BYTES);
    }
    Py_DECREF(encapsulation_key);
    Py_DECREF(secret_key);
    return result;
}

static PyObject *native_encrypt(PyObject *self, PyObject *arguments)
{
    PyObject *ek_object;
    PyObject *message_object;
    PyObject *coins_object;
    const uint8_t *encapsulation_key;
    const uint8_t *message;
    const uint8_t *coins;
    PyObject *result;

    (void)self;
    if (!PyArg_UnpackTuple(arguments, "encrypt", 3, 3,
            &ek_object, &message_object, &coins_object)) {
        return NULL;
    }
    if (get_bytes(coins_object, 32, "coins", &coins) < 0) {
        return NULL;
    }
    if (get_bytes(ek_object, EK_SIZE, "encapsulation key", &encapsulation_key) < 0) {
        return NULL;
    }
    if (!validate_packed12(encapsulation_key, K * LAYERS)) {
        PyErr_SetString(
            PyExc_ValueError,
            "public or secret polynomial coefficient is out of range"
        );
        return NULL;
    }
    if (get_bytes(message_object, MESSAGE_BYTES, "message", &message) < 0) {
        return NULL;
    }
    result = PyBytes_FromStringAndSize(NULL, CIPHERTEXT_SIZE);
    if (result == NULL) {
        return NULL;
    }
    Py_BEGIN_ALLOW_THREADS
    encrypt_core(
        encapsulation_key, message, coins,
        (uint8_t *)PyBytes_AS_STRING(result)
    );
    Py_END_ALLOW_THREADS
    return result;
}

static PyObject *native_decrypt(PyObject *self, PyObject *arguments)
{
    PyObject *secret_object;
    PyObject *ciphertext_object;
    const uint8_t *secret;
    const uint8_t *ciphertext;
    PyObject *result;

    (void)self;
    if (!PyArg_UnpackTuple(arguments, "decrypt", 2, 2,
            &secret_object, &ciphertext_object)) {
        return NULL;
    }
    if (get_bytes(ciphertext_object, CIPHERTEXT_SIZE, "ciphertext", &ciphertext) < 0) {
        return NULL;
    }
    if (get_bytes(secret_object, POLY_VECTOR_BYTES, "secret", &secret) < 0) {
        return NULL;
    }
    if (!validate_packed12(secret, K * LAYERS)) {
        PyErr_SetString(
            PyExc_ValueError,
            "public or secret polynomial coefficient is out of range"
        );
        return NULL;
    }
    result = PyBytes_FromStringAndSize(NULL, MESSAGE_BYTES);
    if (result == NULL) {
        return NULL;
    }
    Py_BEGIN_ALLOW_THREADS
    decrypt_core(secret, ciphertext, (uint8_t *)PyBytes_AS_STRING(result));
    Py_END_ALLOW_THREADS
    return result;
}

static PyObject *native_select(PyObject *self, PyObject *arguments)
{
    PyObject *valid_object;
    PyObject *reject_object;
    PyObject *match_object;
    const uint8_t *valid_key;
    const uint8_t *reject_key;
    uint8_t selected[32];
    uint32_t mask;
    uint32_t index;
    int match;
    PyObject *result;

    (void)self;
    if (!PyArg_UnpackTuple(arguments, "select", 3, 3,
            &valid_object, &reject_object, &match_object)) {
        return NULL;
    }
    if (get_bytes(valid_object, 32, "valid_key", &valid_key) < 0) {
        return NULL;
    }
    if (get_bytes(reject_object, 32, "reject_key", &reject_key) < 0) {
        return NULL;
    }
    match = parse_match(match_object);
    if (match < 0) {
        return NULL;
    }
    mask = ct_mask((uint32_t)match);
    for (index = 0; index < 32u; ++index) {
        selected[index] = ct_select8(valid_key[index], reject_key[index], mask);
    }
    result = PyBytes_FromStringAndSize((const char *)selected, 32);
    secure_zero(selected, sizeof(selected));
    secure_zero(&mask, sizeof(mask));
    secure_zero(&match, sizeof(match));
    return result;
}

static PyObject *native_derive_coins(PyObject *self, PyObject *arguments)
{
    static const uint8_t prefix[] = "VCB-KEM-1024/v0.4/G";
    PyObject *hash_object;
    PyObject *message_object;
    const uint8_t *ek_hash;
    const uint8_t *message;
    uint8_t output[32];
    Sponge sponge;
    PyObject *result;

    (void)self;
    if (!PyArg_UnpackTuple(arguments, "derive_coins", 2, 2,
            &hash_object, &message_object)) {
        return NULL;
    }
    if (get_bytes(hash_object, 32, "ek_hash", &ek_hash) < 0) {
        return NULL;
    }
    if (get_bytes(message_object, MESSAGE_BYTES, "message", &message) < 0) {
        return NULL;
    }
    sponge_init(&sponge);
    sponge_update(&sponge, prefix, sizeof(prefix) - 1u);
    sponge_update(&sponge, ek_hash, 32u);
    sponge_update(&sponge, message, MESSAGE_BYTES);
    sha3_256(&sponge, output);
    result = PyBytes_FromStringAndSize((const char *)output, 32);
    secure_zero(output, sizeof(output));
    return result;
}

static PyObject *native_derive_key(PyObject *self, PyObject *arguments)
{
    PyObject *message_object;
    PyObject *ciphertext_object;
    const uint8_t *message;
    const uint8_t *ciphertext;
    uint8_t output[32];
    PyObject *result;

    (void)self;
    if (!PyArg_UnpackTuple(arguments, "derive_key", 2, 2,
            &message_object, &ciphertext_object)) {
        return NULL;
    }
    if (get_bytes(message_object, MESSAGE_BYTES, "message", &message) < 0) {
        return NULL;
    }
    if (get_bytes(ciphertext_object, CIPHERTEXT_SIZE, "ciphertext", &ciphertext) < 0) {
        return NULL;
    }
    derive_kdf(message, ciphertext, output);
    result = PyBytes_FromStringAndSize((const char *)output, 32);
    secure_zero(output, sizeof(output));
    return result;
}

static PyObject *native_finish(PyObject *self, PyObject *arguments)
{
    static const uint8_t reject_prefix[] = "VCB-KEM-1024/v0.4/J";
    PyObject *message_object;
    PyObject *ciphertext_object;
    PyObject *z_object;
    PyObject *match_object;
    const uint8_t *message;
    const uint8_t *ciphertext;
    const uint8_t *z;
    uint8_t valid_key[32];
    uint8_t reject_key[32];
    uint8_t selected[32];
    uint32_t mask;
    uint32_t index;
    int match;
    Sponge sponge;
    PyObject *result;

    (void)self;
    if (!PyArg_UnpackTuple(arguments, "finish", 4, 4,
            &message_object, &ciphertext_object, &z_object, &match_object)) {
        return NULL;
    }
    if (get_bytes(message_object, MESSAGE_BYTES, "message", &message) < 0) {
        return NULL;
    }
    if (get_bytes(ciphertext_object, CIPHERTEXT_SIZE, "ciphertext", &ciphertext) < 0) {
        return NULL;
    }
    if (get_bytes(z_object, 32, "z", &z) < 0) {
        return NULL;
    }
    match = parse_match(match_object);
    if (match < 0) {
        return NULL;
    }

    derive_kdf(message, ciphertext, valid_key);

    sponge_init(&sponge);
    sponge_update(&sponge, reject_prefix, sizeof(reject_prefix) - 1u);
    sponge_update(&sponge, z, 32u);
    sponge_update(&sponge, ciphertext, CIPHERTEXT_SIZE);
    sponge_final(&sponge, 0x1fu);
    shake_read(&sponge, reject_key, 32u);
    secure_zero(&sponge, sizeof(sponge));

    mask = ct_mask((uint32_t)match);
    for (index = 0; index < 32u; ++index) {
        selected[index] = ct_select8(valid_key[index], reject_key[index], mask);
    }
    result = PyBytes_FromStringAndSize((const char *)selected, 32);
    secure_zero(valid_key, sizeof(valid_key));
    secure_zero(reject_key, sizeof(reject_key));
    secure_zero(selected, sizeof(selected));
    secure_zero(&mask, sizeof(mask));
    secure_zero(&match, sizeof(match));
    return result;
}

static PyObject *native_build_info(PyObject *self, PyObject *arguments)
{
    uint16_t endian = 1;
    const char *byteorder = *(const uint8_t *)&endian != 0 ? "little" : "big";

    (void)self;
    (void)arguments;
    return Py_BuildValue(
        "{s:s,s:s,s:s,s:i,s:s}",
        "source_sha256", VCB_SOURCE_SHA256,
        "python_sha256", VCB_PYTHON_SHA256,
        "abi", VCB_BUILD_ABI,
        "pointer_bits", (int)VCB_POINTER_BITS,
        "byteorder", byteorder
    );
}

static PyMethodDef module_methods[] = {
    {"generate_key", native_generate_key, METH_O, NULL},
    {"encrypt", native_encrypt, METH_VARARGS, NULL},
    {"decrypt", native_decrypt, METH_VARARGS, NULL},
    {"select", native_select, METH_VARARGS, NULL},
    {"derive_coins", native_derive_coins, METH_VARARGS, NULL},
    {"derive_key", native_derive_key, METH_VARARGS, NULL},
    {"finish", native_finish, METH_VARARGS, NULL},
    {"_vcb_build_info", native_build_info, METH_NOARGS, NULL},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef module_definition = {
    PyModuleDef_HEAD_INIT,
    "_pke_native",
    NULL,
    -1,
    module_methods,
    NULL,
    NULL,
    NULL,
    NULL
};

PyMODINIT_FUNC PyInit__pke_native(void)
{
    uint32_t value = 1;
    uint32_t power;
    uint32_t index;
    PyObject *module;

    for (power = 0; power < BCH_N; ++power) {
        gf_exp[power] = (uint8_t)value;
        value <<= 1;
        value ^= 0x11du & ct_mask((value >> 8) & 1u);
    }
    for (power = BCH_N; power < 2u * BCH_N; ++power) {
        gf_exp[power] = gf_exp[power - BCH_N];
    }
    for (index = 0; index < BCH_GENERATOR_SIZE; ++index) {
        uint32_t source_bit = index + 3u;
        generator_bits[index] =
            (generator_bytes[source_bit / 8u] >> (7u - source_bit % 8u)) & 1u;
    }
    module = PyModule_Create(&module_definition);
    if (module == NULL) {
        return NULL;
    }
#ifdef Py_GIL_DISABLED
    if (PyUnstable_Module_SetGIL(module, Py_MOD_GIL_NOT_USED) < 0) {
        Py_DECREF(module);
        return NULL;
    }
#endif
    return module;
}
