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

#define BCH_N 255u
#define BCH_K 131u
#define BCH_SHORTENED_N 252u
#define BCH_MESSAGE_BYTES 16u
#define BCH_PARITY_BITS 124u
#define BCH_T 16u
#define BCH_SYNDROMES 32u
#define BCH_LOCATOR_SIZE 33u
#define BCH_GENERATOR_SIZE 125u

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
            uint32_t previous_value = 0;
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

static int get_bytes(
    PyObject *argument,
    Py_ssize_t expected_length,
    const uint8_t **output
)
{
    if (!PyBytes_Check(argument)) {
        PyErr_SetString(PyExc_TypeError, "native BCH input must be bytes");
        return -1;
    }
    if (PyBytes_GET_SIZE(argument) != expected_length) {
        PyErr_SetString(PyExc_ValueError, "incorrect native BCH input length");
        return -1;
    }
    *output = (const uint8_t *)PyBytes_AS_STRING(argument);
    return 0;
}

static int validate_native_bits(const uint8_t *bits, uint32_t length)
{
    uint32_t invalid = 0;
    uint32_t index;

    for (index = 0; index < length; ++index) {
        invalid |= bits[index] & 0xfeu;
    }
    if (invalid != 0) {
        PyErr_SetString(PyExc_ValueError, "bits must be integer 0 or 1");
        return -1;
    }
    return 0;
}

static PyObject *native_encode_block(PyObject *self, PyObject *argument)
{
    const uint8_t *block;
    uint8_t message[BCH_K];
    uint8_t encoded[BCH_N];
    uint8_t shortened[BCH_SHORTENED_N];
    uint32_t index;
    PyObject *result;

    (void)self;
    if (get_bytes(argument, BCH_MESSAGE_BYTES, &block) < 0) {
        return NULL;
    }
    memset(message, 0, 3);
    for (index = 0; index < BCH_MESSAGE_BYTES; ++index) {
        uint32_t bit;
        for (bit = 0; bit < 8u; ++bit) {
            message[3u + index * 8u + bit] =
                (block[index] >> (7u - bit)) & 1u;
        }
    }
    encode_full(message, encoded);
    memcpy(shortened, encoded + 3, BCH_SHORTENED_N);
    result = PyBytes_FromStringAndSize(
        (const char *)shortened,
        (Py_ssize_t)BCH_SHORTENED_N
    );
    secure_zero(message, sizeof(message));
    secure_zero(encoded, sizeof(encoded));
    secure_zero(shortened, sizeof(shortened));
    return result;
}

static PyObject *native_decode_block(PyObject *self, PyObject *argument)
{
    const uint8_t *received;
    uint8_t output[BCH_MESSAGE_BYTES];
    uint32_t valid;
    PyObject *output_object;
    PyObject *valid_object;
    PyObject *result;

    (void)self;
    if (get_bytes(argument, BCH_SHORTENED_N, &received) < 0) {
        return NULL;
    }
    if (validate_native_bits(received, BCH_SHORTENED_N) < 0) {
        return NULL;
    }
    decode_validated(received, output, &valid);
    output_object = PyBytes_FromStringAndSize(
        (const char *)output,
        (Py_ssize_t)BCH_MESSAGE_BYTES
    );
    if (output_object == NULL) {
        secure_zero(output, sizeof(output));
        secure_zero(&valid, sizeof(valid));
        return NULL;
    }
    valid_object = PyBool_FromLong((long)valid);
    if (valid_object == NULL) {
        secure_zero(PyBytes_AS_STRING(output_object), BCH_MESSAGE_BYTES);
        Py_DECREF(output_object);
        secure_zero(output, sizeof(output));
        secure_zero(&valid, sizeof(valid));
        return NULL;
    }
    result = PyTuple_Pack(2, output_object, valid_object);
    if (result == NULL) {
        secure_zero(PyBytes_AS_STRING(output_object), BCH_MESSAGE_BYTES);
    }
    Py_DECREF(output_object);
    Py_DECREF(valid_object);
    secure_zero(output, sizeof(output));
    secure_zero(&valid, sizeof(valid));
    return result;
}

static PyObject *native_syndromes(PyObject *self, PyObject *argument)
{
    const uint8_t *codeword;
    uint8_t values[BCH_SYNDROMES];
    PyObject *result;

    (void)self;
    if (get_bytes(argument, BCH_N, &codeword) < 0) {
        return NULL;
    }
    if (validate_native_bits(codeword, BCH_N) < 0) {
        return NULL;
    }
    calculate_syndromes(codeword, values);
    result = PyBytes_FromStringAndSize(
        (const char *)values,
        (Py_ssize_t)BCH_SYNDROMES
    );
    secure_zero(values, sizeof(values));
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
    {"encode_block", native_encode_block, METH_O, NULL},
    {"decode_block", native_decode_block, METH_O, NULL},
    {"syndromes", native_syndromes, METH_O, NULL},
    {"_vcb_build_info", native_build_info, METH_NOARGS, NULL},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef module_definition = {
    PyModuleDef_HEAD_INIT,
    "_bch_native",
    NULL,
    -1,
    module_methods,
    NULL,
    NULL,
    NULL,
    NULL
};

PyMODINIT_FUNC PyInit__bch_native(void)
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
