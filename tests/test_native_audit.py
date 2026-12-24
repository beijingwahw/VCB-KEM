import io
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
import zipfile
from contextlib import redirect_stdout
from unittest.mock import patch

from analysis import native_audit


class SyntheticSourceAuditTests(unittest.TestCase):
    def audit(self, body: str, secret: str = "secret"):
        source = (
            "static void sensitive(const uint8_t *secret, uint8_t *output, uint32_t length) {\n"
            "    uint32_t index;\n"
            f"{body}\n"
            "}\n"
        )
        return native_audit.analyze_source(source, secret_inputs={"sensitive": (secret,)})

    def assertViolation(self, report, kind: str):
        self.assertFalse(report["passed"])
        self.assertIn(kind, {item["kind"] for item in report["violations"]}, report["violations"])

    def test_secret_if_is_rejected(self):
        report = self.audit("if (secret[0]) { output[0] = 1; }")
        self.assertViolation(report, "secret_condition")

    def test_secret_while_and_for_bounds_are_rejected(self):
        for body in (
            "while (secret[0]) { output[0] = 1; }",
            "for (index = 0; index < secret[0]; ++index) { output[index] = 1; }",
        ):
            with self.subTest(body=body):
                self.assertViolation(self.audit(body), "secret_condition")

    def test_secret_switch_and_ternary_conditions_are_rejected(self):
        for body in (
            "switch (secret[0]) { case 0: output[0] = 1; break; default: break; }",
            "output[0] = secret[0] ? 1u : 0u;",
        ):
            with self.subTest(body=body):
                self.assertViolation(self.audit(body), "secret_condition")

    def test_secret_array_index_is_rejected(self):
        self.assertViolation(self.audit("output[secret[0]] = 1;"), "secret_index")

    def test_secret_pointer_base_is_tracked_through_alias_and_memory_calls(self):
        for body in (
            "const uint8_t *alias = output + secret[0];\nalias[0] = 1u;",
            "const uint8_t *alias = output + secret[0];\noutput[0] = *alias;",
            "const uint8_t *alias = (const uint8_t *)(uintptr_t)secret[0];\noutput[0] = *alias;",
            "memcpy(output, secret + secret[0], 1u);",
            "memset(output + secret[0], 0, 1u);",
        ):
            with self.subTest(body=body):
                self.assertViolation(self.audit(body), "secret_effective_address")

    def test_secret_address_taint_survives_branch_merge(self):
        report = self.audit(
            "const uint8_t *alias = output;\n"
            "if (length) { alias = output + secret[0]; }\n"
            "memcpy(alias, secret, 1u);"
        )
        self.assertViolation(report, "secret_effective_address")

    def test_division_evidence_separates_public_indices_from_secret_operands(self):
        public = self.audit("output[0] = secret[index / 8u];")
        self.assertTrue(public["passed"], public["violations"])
        function = public["functions"]["sensitive"]
        self.assertTrue(function["public_division_lines"])
        self.assertFalse(function["secret_division_lines"])
        secret = self.audit("output[0] = secret[0] / 3u;")
        function = secret["functions"]["sensitive"]
        self.assertTrue(function["secret_division_lines"])
        self.assertFalse(function["public_division_lines"])

    def test_fixed_public_loop_and_mask_are_accepted(self):
        report = self.audit(
            "uint32_t mask = 0u - secret[0];\n"
            "for (index = 0; index < 32u; ++index) {\n"
            "    output[index] = secret[index] & mask;\n"
            "}"
        )
        self.assertTrue(report["passed"], report["violations"])
        controls = report["functions"]["sensitive"]["controls"]
        self.assertTrue(controls)
        self.assertTrue(all(item["public"] for item in controls))

    def test_interprocedural_output_taint_requires_local_cleanup(self):
        source = """
static void derive(const uint8_t *secret, uint8_t *output) {
    output[0] = secret[0];
}
static void sensitive(const uint8_t *secret) {
    uint8_t temporary[32];
    derive(secret, temporary);
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
        self.assertViolation(report, "missing_secure_zero")
        cleaned = source.replace("    derive(secret, temporary);", "    derive(secret, temporary);\n    secure_zero(temporary, sizeof(temporary));")
        report = native_audit.analyze_source(cleaned, secret_inputs={"sensitive": ("secret",)})
        self.assertTrue(report["passed"], report["violations"])

    def test_error_return_also_requires_cleanup(self):
        source = """
static void sensitive(const uint8_t *secret, uint32_t length) {
    uint8_t temporary[32];
    temporary[0] = secret[0];
    if (length == 0u) {
        return;
    }
    secure_zero(temporary, sizeof(temporary));
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
        self.assertViolation(report, "missing_secure_zero")

    def test_loop_taint_reaches_fixpoint_before_condition_check(self):
        report = self.audit(
            "output[0] = 0;\n"
            "for (index = 0; index < 32u; ++index) {\n"
            "    output[0] ^= secret[index];\n"
            "}\n"
            "if (output[0]) { output[1] = 1; }"
        )
        self.assertViolation(report, "secret_condition")

    def test_caller_owned_output_does_not_require_cleanup(self):
        report = self.audit("output[0] = secret[0];")
        self.assertTrue(report["passed"], report["violations"])

    def test_intended_python_bytes_output_does_not_require_handle_cleanup(self):
        source = """
static void derive(const uint8_t *message, uint8_t *output) {
    output[0] = message[0];
}
static PyObject *native_derive_key(PyObject *self, PyObject *message_object) {
    const uint8_t *message;
    uint8_t output[32];
    PyObject *result;
    if (get_bytes(message_object, 32, "message", &message) < 0) {
        return NULL;
    }
    derive(message, output);
    result = PyBytes_FromStringAndSize((const char *)output, 32);
    secure_zero(output, sizeof(output));
    return result;
}
"""
        report = native_audit.analyze_source(source)
        self.assertTrue(report["passed"], report["violations"])

    def test_explicit_public_rho_boundary_is_narrow_and_effective(self):
        source = """
static void hash_h(const uint8_t *input, uint8_t *output) {
    output[0] = input[0];
}
static void generate_key_core(const uint8_t *d) {
    uint8_t rho[32];
    hash_h(d, rho);
    if (rho[0]) {
        return;
    }
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"generate_key_core": ("d",)})
        self.assertTrue(report["passed"], report["violations"])

    def test_public_matrix_seed_is_checked_at_call_site(self):
        source = """
static void sample_matrix(uint8_t *matrix, const uint8_t *seed) {
    matrix[0] = seed[0];
}
static void sensitive(const uint8_t *secret) {
    uint8_t matrix[32];
    sample_matrix(matrix, secret);
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
        self.assertViolation(report, "public_boundary_violation")

    def test_public_validation_branch_is_explicitly_allowed(self):
        source = """
static int validate_native_bits(const uint8_t *bits, uint32_t length) {
    uint32_t invalid = 0;
    uint32_t index;
    for (index = 0; index < length; ++index) {
        invalid |= bits[index] & 0xfeu;
    }
    if (invalid != 0) {
        return -1;
    }
    return 0;
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"validate_native_bits": ("bits",)})
        self.assertTrue(report["passed"], report["violations"])
        control = next(item for item in report["functions"]["validate_native_bits"]["controls"] if item["construct"] == "if")
        self.assertTrue(control["explicitly_allowed"])

    def test_forbidden_truth_conversion_is_rejected(self):
        source = """
static int native_select(PyObject *match_object) {
    int match;
    match = PyObject_IsTrue(match_object);
    return match;
}
"""
        self.assertViolation(native_audit.analyze_source(source), "forbidden_python_api")

    def test_parse_match_error_branch_is_public_but_match_use_is_secret(self):
        source = """
static int native_select(PyObject *match_object) {
    int match;
    match = parse_match(match_object);
    if (match < 0) {
        return -1;
    }
    if (match) {
        return 1;
    }
    return 0;
}
"""
        report = native_audit.analyze_source(source)
        self.assertViolation(report, "secret_condition")
        controls = report["functions"]["native_select"]["controls"]
        self.assertTrue(controls[0]["explicitly_allowed"])
        self.assertFalse(controls[1]["public"])

    def test_unknown_calls_and_unmodeled_control_flow_fail_closed(self):
        for source, kind in (
            ("static void sensitive(const uint8_t *secret) { unknown(secret); }", "unknown_internal_call"),
            ("static void sensitive(const uint8_t *secret) { goto done; done: return; }", "unsupported_control_flow"),
            ("static void sensitive(const uint8_t *secret) { PyUnknown(secret); }", "unknown_python_api"),
        ):
            with self.subTest(kind=kind):
                report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                self.assertViolation(report, kind)

    def test_secret_secure_zero_length_is_rejected(self):
        source = """
static void sensitive(const uint8_t *secret) {
    uint8_t temporary[32];
    temporary[0] = secret[0];
    secure_zero(temporary, secret[0]);
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
        self.assertViolation(report, "secret_zero_length")

    def test_secure_zero_rejects_zero_short_oversized_and_unknown_lengths(self):
        for length in ("0u", "1u", "31u", "33u", "length"):
            with self.subTest(length=length):
                source = f"""
static void sensitive(const uint8_t *secret, uint32_t length) {{
    uint8_t temporary[32];
    temporary[0] = secret[0];
    secure_zero(temporary, {length});
}}
"""
                report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                self.assertViolation(report, "invalid_secure_zero_length")
                call = report["functions"]["sensitive"]["secure_zero_calls"][0]
                self.assertFalse(call["complete"])
                evidence = call["length_evidence"]
                self.assertFalse(evidence["passed"])
                self.assertEqual(evidence["expected_bytes"], 32)
                if length != "length":
                    self.assertEqual(evidence["length_bytes"], int(length[:-1]))
                    self.assertIn("32 bytes", evidence["detail"])
                self.assertIn("missing_secure_zero", {item["kind"] for item in report["violations"]})

    def test_secure_zero_accepts_sizeof_and_proven_array_constants(self):
        for target in ("temporary", "&temporary", "(void *)temporary"):
            for length in ("sizeof(temporary)", "sizeof temporary", "32u", "2u * 16u", "(size_t)32u"):
                with self.subTest(target=target, length=length):
                    source = f"""
static void sensitive(const uint8_t *secret) {{
    uint8_t temporary[32];
    temporary[0] = secret[0];
    secure_zero({target}, {length});
}}
"""
                    report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                    self.assertTrue(report["passed"], report["violations"])
                    call = report["functions"]["sensitive"]["secure_zero_calls"][0]
                    self.assertTrue(call["complete"])
                    self.assertTrue(call["required"])
                    self.assertTrue(call["length_evidence"]["passed"])
                    self.assertEqual(call["length_evidence"]["expected_bytes"], 32)

    def test_secure_zero_handles_typedef_multi_arrays_and_constant_expressions(self):
        for length in ("sizeof(matrix)", "sizeof(Matrix)", "12u", "ROWS * COLS * sizeof(uint16_t)"):
            with self.subTest(length=length):
                source = f"""
#define ROWS 2u
#define COLS 3u
typedef uint16_t Row[COLS];
typedef Row Matrix[ROWS];
static void sensitive(const uint8_t *secret) {{
    Matrix matrix;
    matrix[0][0] = secret[0];
    secure_zero(matrix, {length});
}}
"""
                report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                self.assertTrue(report["passed"], report["violations"])
                call = report["functions"]["sensitive"]["secure_zero_calls"][0]
                self.assertTrue(call["complete"])
                self.assertEqual(call["length_evidence"]["expected_bytes"], 12)

    def test_secure_zero_struct_pointer_sizeof_cleans_the_complete_caller_object(self):
        source = """
typedef struct {
    uint8_t bytes[32];
    uint32_t mask;
} Secret;
static void wipe(Secret *secret) {
    secret->bytes[1] = 0u;
    secure_zero(secret, sizeof(*secret));
}
static void sensitive(const uint8_t *input) {
    Secret secret;
    secret.bytes[0] = input[0];
    wipe(&secret);
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("input",)})
        self.assertTrue(report["passed"], report["violations"])
        call = report["functions"]["wipe"]["secure_zero_calls"][0]
        self.assertTrue(call["complete"])
        self.assertEqual(call["length_evidence"]["target_form"], "pointee")
        self.assertEqual(report["functions"]["wipe"]["summary"]["cleaned"], ["secret"])
        broken = native_audit.analyze_source(
            source.replace("sizeof(*secret)", "1u"),
            secret_inputs={"sensitive": ("input",)},
        )
        self.assertViolation(broken, "invalid_secure_zero_length")
        self.assertEqual(broken["functions"]["wipe"]["summary"]["cleaned"], [])
        self.assertIn("missing_secure_zero", {
            item["kind"] for item in broken["violations"] if item["function"] == "sensitive"
        })

    def test_struct_cleanup_size_uses_target_layout_and_rejects_packed_layouts(self):
        source = """
#define RATE 136u
typedef struct {
    uint64_t state[25];
    uint8_t buffer[RATE];
    size_t used;
    size_t squeezed;
} Sponge;
static void sensitive(const uint8_t *secret) {
    Sponge sponge;
    sponge.state[0] = secret[0];
    secure_zero(&sponge, sizeof(sponge));
}
"""
        for bits, expected in ((None, None), (32, 344), (64, 352)):
            with self.subTest(pointer_bits=bits):
                report = native_audit.analyze_source(
                    source, secret_inputs={"sensitive": ("secret",)}, pointer_bits=bits,
                )
                self.assertTrue(report["passed"], report["violations"])
                call = report["functions"]["sensitive"]["secure_zero_calls"][0]
                self.assertTrue(call["complete"])
                self.assertEqual(call["length_evidence"]["expected_bytes"], expected)
        packed = native_audit.analyze_source(
            "#pragma pack(push, 1)\n" + source + "\n#pragma pack(pop)\n",
            secret_inputs={"sensitive": ("secret",)}, pointer_bits=64,
        )
        call = packed["functions"]["sensitive"]["secure_zero_calls"][0]
        self.assertIsNone(call["length_evidence"]["expected_bytes"])

    def test_secure_zero_rejects_partial_targets_and_element_sizeof(self):
        for target, length, kind in (
            ("temporary + 1", "31u", "invalid_secure_zero_target"),
            ("&temporary[1]", "31u", "invalid_secure_zero_target"),
            ("temporary", "sizeof(*temporary)", "invalid_secure_zero_length"),
            ("temporary", "sizeof(uint8_t)", "invalid_secure_zero_length"),
        ):
            with self.subTest(target=target, length=length):
                source = f"""
static void sensitive(const uint8_t *secret) {{
    uint8_t temporary[32];
    temporary[0] = secret[0];
    secure_zero({target}, {length});
}}
"""
                report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                self.assertViolation(report, kind)
                self.assertFalse(report["functions"]["sensitive"]["secure_zero_calls"][0]["complete"])
                self.assertIn("missing_secure_zero", {item["kind"] for item in report["violations"]})

    def test_secure_zero_rejects_unknown_pointer_and_target_sizes(self):
        source = """
static void sensitive(const uint8_t *secret) {
    const uint8_t *alias = secret;
    secure_zero(alias, sizeof(*alias));
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
        self.assertViolation(report, "invalid_secure_zero_target")
        self.assertFalse(report["functions"]["sensitive"]["secure_zero_calls"][0]["complete"])
        source = "static void sensitive(void) { secure_zero(unknown, 32u); }"
        report = native_audit.analyze_source(source)
        self.assertViolation(report, "unknown_zero_target")
        self.assertFalse(report["functions"]["sensitive"]["secure_zero_calls"][0]["complete"])

    def test_secure_zero_scalar_sizeof_must_match_the_declared_type(self):
        for length in ("sizeof(mask)", "sizeof(uint32_t)", "4u"):
            with self.subTest(valid=length):
                source = f"""
static void sensitive(const uint8_t *secret) {{
    uint32_t mask = secret[0];
    secure_zero(&mask, {length});
}}
"""
                report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                self.assertTrue(report["passed"], report["violations"])
        for length in ("sizeof(uint64_t)", "sizeof(int32_t)", "1u"):
            with self.subTest(invalid=length):
                source = f"""
static void sensitive(const uint8_t *secret) {{
    uint32_t mask = secret[0];
    secure_zero(&mask, {length});
}}
"""
                report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                self.assertViolation(report, "invalid_secure_zero_length")
                self.assertFalse(report["functions"]["sensitive"]["secure_zero_calls"][0]["complete"])

    def test_secure_zero_python_bytes_uses_the_creation_length(self):
        for length in ("0u", "1u", "31u", "32u"):
            with self.subTest(length=length):
                source = f"""
static PyObject *sensitive(const uint8_t *secret) {{
    PyObject *output_object;
    output_object = PyBytes_FromStringAndSize((const char *)secret, 32u);
    if (output_object == NULL) {{
        return NULL;
    }}
    secure_zero(PyBytes_AS_STRING(output_object), {length});
    return output_object;
}}
"""
                report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
                call = report["functions"]["sensitive"]["secure_zero_calls"][0]
                self.assertEqual(call["complete"], length == "32u")
                self.assertEqual(call["length_evidence"]["expected_bytes"], 32)
                if length == "32u":
                    self.assertTrue(report["passed"], report["violations"])
                else:
                    self.assertViolation(report, "invalid_secure_zero_length")


class CurrentSourceSmokeTests(unittest.TestCase):
    def test_current_native_sources_satisfy_source_model(self):
        for module in native_audit.MODULES:
            with self.subTest(module=module):
                path = native_audit.ROOT / "src" / "vcb_kem" / f"{module}.c"
                report = native_audit.analyze_source(path.read_text(encoding="utf-8"), module)
                self.assertTrue(report["passed"], report["violations"])
                if module == "_bch_native":
                    self.assertIn("#valid", report["functions"]["native_decode_block"]["local_dependencies"]["valid"])
                else:
                    self.assertTrue(all(check["passed"] for check in report["focused_checks"]))
                for name in ("ct_select32", "ct_select8"):
                    calls = report["functions"][name]["secure_zero_calls"]
                    self.assertEqual(
                        {call["target"] for call in calls},
                        {"left", "right", "mask"},
                    )

    def test_explicit_cleanup_targets_are_mandatory(self):
        expected_targets = dict(native_audit.REQUIRED_ZERO_TARGETS)
        expected_targets["keccak_permute"] = {"temporary", "current"}
        expected_targets["decrypt_core"] = {"valid", "all_valid"}
        for module in native_audit.MODULES:
            path = native_audit.ROOT / "src" / "vcb_kem" / f"{module}.c"
            source = path.read_text(encoding="utf-8")
            original = native_audit.analyze_source(source, module)
            for name, targets in expected_targets.items():
                if name not in original["functions"]:
                    continue
                for target in sorted(targets):
                    with self.subTest(module=module, function=name, target=target):
                        calls = [
                            call
                            for call in original["functions"][name]["secure_zero_calls"]
                            if call["target"] == target
                        ]
                        self.assertTrue(calls, (module, name, target))
                        removed_lines = {call["line"] for call in calls}
                        broken = "".join(
                            line
                            for number, line in enumerate(source.splitlines(keepends=True), 1)
                            if number not in removed_lines
                        )
                        report = native_audit.analyze_source(broken, module)
                        self.assertFalse(report["passed"])
                        self.assertIn(
                            {
                                "kind": "missing_required_secure_zero",
                                "function": name,
                                "line": report["functions"][name]["line"],
                                "detail": target,
                            },
                            report["violations"],
                        )

    def test_base_report_binds_the_running_audit_tool(self):
        report = native_audit._base_report(Path("unused-application.pyz"))
        self.assertEqual(report["tool"]["path"], "analysis/native_audit.py")
        self.assertEqual(
            report["tool"]["sha256"],
            native_audit.sha256(Path(native_audit.__file__).read_bytes()),
        )


class FailClosedModelTests(unittest.TestCase):
    def test_nonliteral_macro_cannot_hide_secret_expression(self):
        source = """
#define HIDDEN (secret[0])
static void sensitive(const uint8_t *secret) {
    if (HIDDEN) {
        return;
    }
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
        self.assertFalse(report["passed"])
        self.assertIn("unsupported_macro_value", {item["kind"] for item in report["violations"]})

    def test_global_secret_write_is_not_silently_ignored(self):
        source = """
static uint8_t global[1];
static void sensitive(const uint8_t *secret) {
    global[0] = secret[0];
}
"""
        report = native_audit.analyze_source(source, secret_inputs={"sensitive": ("secret",)})
        self.assertIn("unsupported_global_secret_write", {item["kind"] for item in report["violations"]})

    def test_switch_body_fallthrough_is_explicitly_unsupported(self):
        source = """
static void sensitive(uint32_t value) {
    switch (value) {
        case 0: value = 1; break;
        default: break;
    }
}
"""
        report = native_audit.analyze_source(source)
        self.assertIn("unsupported_switch_body", {item["kind"] for item in report["violations"]})


class DisassemblyParserTests(unittest.TestCase):
    def test_dumpbin_symbols_branches_imports_and_zero_store(self):
        text = """
  8664 machine (x64)
native_select:
  0000000180001000: cmp         rax,rdx
  0000000180001003: ja          0000000180001000
secure_zero:
  0000000180002000: mov         byte ptr [rcx],0
  0000000180002003: ret
                          CF PyObject_IsTrue
"""
        parsed = native_audit._parse_dumpbin(text)
        self.assertEqual(parsed.architecture, "8664:x64")
        self.assertEqual(parsed.resolve("native_select"), 0x180001000)
        self.assertIn("PyObject_IsTrue", parsed.imports)
        branch = parsed.instructions[1]
        self.assertTrue(native_audit._conditional(branch, "win-amd64"))
        self.assertEqual(native_audit._branch_target(branch), 0x180001000)
        self.assertTrue(native_audit._zero_store(parsed.instructions[2], "win-amd64"))

    def test_objdump_persistent_lines_dynamic_imports_and_at_and_t_zero(self):
        text = """
architecture: i386:x86-64, flags 0x0
0000000000001000 <native_finish>:
/tmp/_pke_native.c:1463
    1000: movb   $0,(%rcx)
    1002: jne    1000 <native_finish>
    1004: ret
"""
        symbols = "0000000000000000  w   D  *UND* 0000000000000000 PyObject_IsTrue\n"
        parsed = native_audit._parse_objdump(text, symbols)
        self.assertEqual(parsed.architecture, "i386:x86-64")
        self.assertEqual([item.line for item in parsed.instructions], [1463, 1463, 1463])
        self.assertIn("PyObject_IsTrue", parsed.imports)
        self.assertTrue(native_audit._zero_store(parsed.instructions[0], "linux-x86_64"))

    def test_zero_register_requires_unmodified_zero_origin(self):
        instructions = [
            native_audit.Instruction(0x1000, "xor", "r13d,r13d", "f", ""),
            native_audit.Instruction(0x1002, "mov", "byte ptr [rcx],r13b", "f", ""),
        ]
        parsed = native_audit.Disassembly(instructions, {"f": 0x1000}, set(), "8664:x64")
        self.assertTrue(native_audit._context_zero_store(parsed, instructions[1], "win-amd64")[0])
        overwritten = [instructions[0], native_audit.Instruction(0x1001, "mov", "r13d,1", "f", ""), instructions[1]]
        parsed = native_audit.Disassembly(overwritten, {"f": 0x1000}, set(), "8664:x64")
        self.assertFalse(native_audit._context_zero_store(parsed, instructions[1], "win-amd64")[0])

    def test_zero_register_from_one_branch_is_rejected_at_join(self):
        branch = native_audit.Instruction(0x1000, "jne", "0000000000001008", "f", "")
        origin = native_audit.Instruction(0x1004, "xor", "r13d,r13d", "f", "")
        store = native_audit.Instruction(0x1008, "mov", "byte ptr [rcx],r13b", "f", "")
        parsed = native_audit.Disassembly([branch, origin, store], {"f": 0x1000}, set(), "8664:x64")
        self.assertFalse(native_audit._context_zero_store(parsed, store, "win-amd64")[0])
        interrupted = [origin, branch, store]
        parsed = native_audit.Disassembly(interrupted, {"f": 0x1000}, set(), "8664:x64")
        self.assertFalse(native_audit._context_zero_store(parsed, store, "win-amd64")[0])

    def test_pe_optional_magic_and_architecture_are_checked(self):
        target = {"platform": "win-amd64", "pointer_bits": 64, "byteorder": "little"}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "native.pyd"
            content = bytearray(512)
            content[:2] = b"MZ"
            struct.pack_into("<I", content, 0x3C, 0x80)
            content[0x80:0x84] = b"PE\0\0"
            struct.pack_into("<H", content, 0x84, 0x8664)
            struct.pack_into("<H", content, 0x98, 0x20B)
            path.write_bytes(content)
            self.assertEqual(native_audit._binary_header(path, target)["optional_magic"], 0x20B)
            struct.pack_into("<H", content, 0x84, 0x14C)
            path.write_bytes(content)
            with self.assertRaisesRegex(RuntimeError, "mismatch"):
                native_audit._binary_header(path, target)


class X86DisassemblyTests(unittest.TestCase):
    def test_dumpbin_x86_symbols_and_immediate_zero_store(self):
        text = """
  14c machine (x86)
secure_zero:
  00401000: mov         byte ptr [eax],0
  00401003: ret
"""
        parsed = native_audit._parse_dumpbin(text)
        self.assertEqual(parsed.architecture, "014c:x86")
        self.assertTrue(native_audit._zero_store(parsed.instructions[0], "win32"))
        self.assertTrue(native_audit._context_zero_store(parsed, parsed.instructions[0], "win32")[0])

    def test_windows_nonvolatile_zero_register_is_tracked_by_target(self):
        for platform, address_register in (("win32", "eax"), ("win-amd64", "rcx")):
            with self.subTest(platform=platform):
                instructions = [
                    native_audit.Instruction(0x1000, "xor", "edi,edi", "f", ""),
                    native_audit.Instruction(0x1002, "mov", f"byte ptr [{address_register}],dil", "f", ""),
                ]
                parsed = native_audit.Disassembly(instructions, {"f": 0x1000}, set(), "014c:x86")
                self.assertTrue(native_audit._context_zero_store(parsed, instructions[1], platform)[0])
                overwritten = [
                    instructions[0],
                    native_audit.Instruction(0x1001, "mov", "edi,1", "f", ""),
                    instructions[1],
                ]
                parsed = native_audit.Disassembly(overwritten, {"f": 0x1000}, set(), "014c:x86")
                self.assertFalse(native_audit._context_zero_store(parsed, instructions[1], platform)[0])

    def test_pe32_optional_magic_and_architecture_are_checked(self):
        target = {"platform": "win32", "pointer_bits": 32, "byteorder": "little"}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "native.pyd"
            content = bytearray(512)
            content[:2] = b"MZ"
            struct.pack_into("<I", content, 0x3C, 0x80)
            content[0x80:0x84] = b"PE\0\0"
            struct.pack_into("<H", content, 0x84, 0x14C)
            struct.pack_into("<H", content, 0x98, 0x10B)
            path.write_bytes(content)
            header = native_audit._binary_header(path, target)
            self.assertEqual(header["machine"], 0x14C)
            self.assertEqual(header["optional_magic"], 0x10B)
            struct.pack_into("<H", content, 0x84, 0x8664)
            path.write_bytes(content)
            with self.assertRaisesRegex(RuntimeError, "mismatch"):
                native_audit._binary_header(path, target)


class Addr2lineTests(unittest.TestCase):
    def test_argv_inline_frames_and_output_hashes(self):
        instructions = [
            native_audit.Instruction(0x1000, "movb", "$0x0,(%rdx)", "native_encode_block", ""),
            native_audit.Instruction(0x2000, "ret", "", "native_encode_block", ""),
        ]
        parsed = native_audit.Disassembly(instructions, {"native_encode_block": 0x1000}, set(), "i386:x86-64")
        output = (
            "0x0000000000001000\n"
            "secure_zero\n"
            "/work/src/vcb_kem/_bch_native.c:47\n"
            "encode_full\n"
            "/work/src/vcb_kem/_bch_native.c:150 (discriminator 1)\n"
            "0x0000000000002000\n"
            "??\n"
            "??:?\n"
        ).encode()
        calls = []

        def run(argv, environment, cwd):
            calls.append(argv)
            return {"argv": argv, "cwd": str(cwd), "returncode": 0, "stdout": output, "stderr": b""}

        with tempfile.TemporaryDirectory() as directory, patch.object(native_audit, "_run_command", side_effect=run):
            binary = Path(directory) / "native.so"
            binary.write_bytes(b"fixture")
            diagnostic = Path(directory) / "addr2line.txt"
            records, saved, stats = native_audit._apply_addr2line(
                parsed, Path("/usr/bin/addr2line"), {}, binary, diagnostic, [], batch_size=2,
            )
            self.assertEqual(calls, [[
                str(Path("/usr/bin/addr2line")), "--addresses", "--functions", "--inlines", "--exe",
                str(binary), "0x1000", "0x2000",
            ]])
            self.assertEqual(saved["sha256"], native_audit.sha256(diagnostic.read_bytes()))
            self.assertEqual(native_audit._brief_command(records[0])["stdout_sha256"], native_audit.sha256(output))
        first, second = instructions
        self.assertEqual([frame.function for frame in first.frames], ["secure_zero", "encode_full"])
        self.assertEqual((first.file, first.line), ("/work/src/vcb_kem/_bch_native.c", 47))
        self.assertEqual((first.call_file, first.call_line), ("/work/src/vcb_kem/_bch_native.c", 150))
        self.assertIsNone(second.line)
        self.assertEqual(stats["mapped"], 1)
        self.assertEqual(stats["unmapped"], 1)
        self.assertEqual(stats["inline_addresses"], 1)

    def test_addr2line_failure_and_malformed_output_fail_closed(self):
        parsed = native_audit.Disassembly([
            native_audit.Instruction(0x1000, "ret", "", "f", ""),
        ], {"f": 0x1000}, set(), "i386:x86-64")
        with tempfile.TemporaryDirectory() as directory:
            binary = Path(directory) / "native.so"
            binary.write_bytes(b"fixture")
            record = {"argv": ["/addr2line"], "cwd": directory, "returncode": 1, "stdout": b"", "stderr": b"failed"}
            with patch.object(native_audit, "_run_command", return_value=record):
                with self.assertRaisesRegex(RuntimeError, "addr2line failed"):
                    native_audit._apply_addr2line(parsed, Path("/addr2line"), {}, binary, Path(directory) / "failure.txt", [])
            self.assertTrue((Path(directory) / "failure.txt").is_file())
        with self.assertRaisesRegex(RuntimeError, "address set mismatch"):
            native_audit._parse_addr2line("0x1000\nf\n/work/f.c:1\n", [0x1000, 0x2000])
        with self.assertRaisesRegex(RuntimeError, "precedes"):
            native_audit._parse_addr2line("not-an-address\n", [0x1000])

    def test_missing_addr2line_is_an_error(self):
        metadata = {"compiler": {"path": "/definitely/missing/gcc"}}
        with patch.object(native_audit.shutil, "which", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "addr2line.*missing"):
                native_audit._addr2line_tool(metadata, Path("/definitely/missing/objdump"), {})


class MachineDivisionAuditTests(unittest.TestCase):
    def audit(self, instruction):
        functions = {
            "sensitive": {
                "secret_lines": [10, 11],
                "public_division_lines": [10],
                "secret_division_lines": [11],
            }
        }
        disassembly = native_audit.Disassembly(
            [instruction], {"sensitive": 0x1000, "__udivsi3": 0x2000}, set(), "i386:x86-64",
        )
        return native_audit._audit_divisions(
            disassembly, functions, {"sensitive"}, "synthetic.c", "linux-x86_64",
        )

    def instruction(self, mnemonic, operands, line, call_line=None):
        return native_audit.Instruction(
            0x1000, mnemonic, operands, "sensitive", "raw",
            "synthetic.c", line, "synthetic.c", call_line if call_line is not None else line,
        )

    def test_public_division_exception_is_exact(self):
        evidence, violations = self.audit(self.instruction("div", "%ecx", 10))
        self.assertTrue(evidence[0]["passed"])
        self.assertTrue(evidence[0]["explicit_public_exception"])
        self.assertFalse(violations)
        evidence, violations = self.audit(self.instruction("call", "2000 <__udivsi3>", 10))
        self.assertTrue(evidence[0]["passed"])
        self.assertEqual(evidence[0]["kind"], "helper")
        self.assertFalse(violations)

    def test_secret_direct_and_helper_division_fail(self):
        for mnemonic, operands in (
            ("div", "%ecx"), ("idiv", "%ecx"), ("udiv", "x0, x1, x2"),
            ("sdiv", "x0, x1, x2"), ("bl", "2000 <__udivsi3>"),
        ):
            with self.subTest(mnemonic=mnemonic):
                evidence, violations = self.audit(self.instruction(mnemonic, operands, 11))
                self.assertFalse(evidence[0]["passed"])
                self.assertEqual(violations[0]["kind"], "machine_secret_division")

    def test_public_exception_does_not_spread_across_inline_or_caller_lines(self):
        for line, call_line in ((10, 11), (11, 10)):
            with self.subTest(line=line, call_line=call_line):
                evidence, violations = self.audit(self.instruction("div", "%ecx", line, call_line))
                self.assertFalse(evidence[0]["passed"])
                self.assertEqual(violations[0]["kind"], "machine_secret_division")

    def test_unmapped_and_unproven_public_division_fail_closed(self):
        for line in (None, 12):
            with self.subTest(line=line):
                evidence, violations = self.audit(self.instruction("div", "%ecx", line))
                self.assertFalse(evidence[0]["passed"])
                self.assertEqual(violations[0]["kind"], "unclassified_machine_division")
        evidence, violations = self.audit(self.instruction("call", "2000 <__udivsi3_extra>", 11))
        self.assertFalse(evidence)
        self.assertFalse(violations)


class LinuxMachineEvidenceTests(unittest.TestCase):
    def test_public_constant_backedge_vs_secret_forward_mask(self):
        loop = {
            "condition_line": 179, "body_start": 180, "body_end": 189,
            "condition": "index < 32u", "public_constants": [32],
        }
        target = native_audit.Instruction(0x1000, "movdqa", "%xmm1,%xmm0", "decode_validated", "", "/work/_bch_native.c", 63)
        body = native_audit.Instruction(0x1010, "pxor", "%xmm2,%xmm7", "decode_validated", "", "/work/_bch_native.c", 183)
        update = native_audit.Instruction(0x101C, "add", "$0x4,%rcx", "decode_validated", "", "/work/_bch_native.c", 187)
        previous = native_audit.Instruction(0x1020, "cmp", "$0x20,%rcx", "decode_validated", "", "/work/_bch_native.c", 187)
        branch = native_audit.Instruction(0x1024, "jne", "1000 <decode_validated>", "decode_validated", "", "/work/_bch_native.c", 187)
        parsed = native_audit.Disassembly([target, body, update, previous, branch], {"decode_validated": 0x1000}, set(), "i386:x86-64")
        classification, _ = native_audit._linux_branch_classification(
            branch, target, previous, [update, previous], [loop], parsed, "_bch_native.c", True,
        )
        self.assertEqual(classification, "fixed_public_loop_backedge")

        forward_target = native_audit.Instruction(0x1028, "pxor", "%xmm5,%xmm5", "decode_validated", "", "/work/_bch_native.c", 206)
        forward = native_audit.Instruction(0x1024, "jne", "1028 <decode_validated>", "decode_validated", "", "/work/_bch_native.c", 206)
        parsed = native_audit.Disassembly([target, body, update, previous, forward, forward_target], {"decode_validated": 0x1000}, set(), "i386:x86-64")
        classification, _ = native_audit._linux_branch_classification(
            forward, forward_target, previous, [update, previous], [loop], parsed, "_bch_native.c", True,
        )
        self.assertEqual(classification, "branch_on_secret_data_line")

        secret_previous = native_audit.Instruction(0x1020, "test", "%r13d,%r13d", "decode_validated", "", "/work/_bch_native.c", 215)
        backward = native_audit.Instruction(0x1024, "jne", "1000 <decode_validated>", "decode_validated", "", "/work/_bch_native.c", 215)
        parsed = native_audit.Disassembly([target, body, update, secret_previous, backward], {"decode_validated": 0x1000}, set(), "i386:x86-64")
        classification, _ = native_audit._linux_branch_classification(
            backward, target, secret_previous, [update, secret_previous], [loop], parsed, "_bch_native.c", True,
        )
        self.assertEqual(classification, "branch_on_secret_data_line")

    def test_inline_zero_requires_frames_and_real_zero_store(self):
        functions = {"secure_zero": {"line": 42, "end_line": 49}}
        frames = (
            native_audit.InlineFrame("secure_zero", "/work/_bch_native.c", 47, "/work/_bch_native.c:47"),
            native_audit.InlineFrame("encode_full", "/work/_bch_native.c", 150, "/work/_bch_native.c:150"),
        )
        instruction = native_audit.Instruction(0x1000, "movb", "$0x0,(%rdx)", "native_encode_block", "", frames=frames)
        parsed = native_audit.Disassembly([instruction], {"native_encode_block": 0x1000}, set(), "i386:x86-64")
        method = native_audit._inline_zero_method(parsed, instruction, "encode_full", 150, functions, "_bch_native.c", "linux-x86_64")
        self.assertIn("immediate-zero-store", method)
        self.assertIn("caller=encode_full@150", method)
        self.assertIsNone(native_audit._inline_zero_method(parsed, instruction, "decode_validated", 150, functions, "_bch_native.c", "linux-x86_64"))
        wrong_value = native_audit.Instruction(0x1000, "movb", "$0x1,(%rdx)", "native_encode_block", "", frames=frames)
        parsed = native_audit.Disassembly([wrong_value], {"native_encode_block": 0x1000}, set(), "i386:x86-64")
        self.assertIsNone(native_audit._inline_zero_method(parsed, wrong_value, "encode_full", 150, functions, "_bch_native.c", "linux-x86_64"))
        no_caller = native_audit.Instruction(0x1000, "movb", "$0x0,(%rdx)", "native_encode_block", "", frames=frames[:1])
        parsed = native_audit.Disassembly([no_caller], {"native_encode_block": 0x1000}, set(), "i386:x86-64")
        self.assertIsNone(native_audit._inline_zero_method(parsed, no_caller, "encode_full", 150, functions, "_bch_native.c", "linux-x86_64"))

    def test_scalar_mask_requires_unmodified_match_return(self):
        instructions = [
            native_audit.Instruction(0x1000, "call", "2000 <parse_match>", "native_select", ""),
            native_audit.Instruction(0x1004, "test", "%eax,%eax", "native_select", ""),
            native_audit.Instruction(0x1006, "js", "3000 <native_select+0x200>", "native_select", ""),
            native_audit.Instruction(0x1008, "mov", "(%r8),%rdi", "native_select", ""),
            native_audit.Instruction(0x100A, "neg", "%eax", "native_select", "", "/work/_pke_native.c", 1350),
        ]
        parsed = native_audit.Disassembly(instructions, {"native_select": 0x1000, "parse_match": 0x2000}, set(), "i386:x86-64")
        proof = native_audit._mask_arithmetic_proof(parsed, instructions[-1], 0, "native_select", 1347, "_pke_native.c", "linux-x86_64")
        self.assertEqual(proof["pattern"], "scalar-neg-from-match-return")
        overwritten = instructions[:-1] + [
            native_audit.Instruction(0x1009, "xor", "%eax,%eax", "native_select", ""),
            instructions[-1],
        ]
        parsed = native_audit.Disassembly(overwritten, {"native_select": 0x1000, "parse_match": 0x2000}, set(), "i386:x86-64")
        self.assertIsNone(native_audit._mask_arithmetic_proof(parsed, instructions[-1], 0, "native_select", 1347, "_pke_native.c", "linux-x86_64"))

    def test_simd_mask_requires_broadcast_zero_and_source_bracket(self):
        instructions = [
            native_audit.Instruction(0x1100, "call", "4000 <PyLong_AsLong@plt>", "native_select", "", "/work/_pke_native.c", 1196),
            native_audit.Instruction(0x1104, "cmp", "$0x2,%rax", "native_select", "", "/work/_pke_native.c", 1196),
            native_audit.Instruction(0x1106, "movd", "%eax,%xmm0", "native_select", "", "/work/_pke_native.c", 1196),
            native_audit.Instruction(0x1108, "pshufd", "$0x50,%xmm0,%xmm1", "native_select", "", "/work/_pke_native.c", 1196),
            native_audit.Instruction(0x110C, "pxor", "%xmm3,%xmm3", "native_select", "", "/work/_pke_native.c", 1196),
            native_audit.Instruction(0x110E, "psubd", "%xmm1,%xmm3", "native_select", ""),
            native_audit.Instruction(0x1110, "lea", "-0x60(%rbp),%rax", "native_select", "", "/work/_pke_native.c", 1348),
        ]
        parsed = native_audit.Disassembly(instructions, {"native_select": 0x1100, "PyLong_AsLong": 0x4000}, set(), "i386:x86-64")
        proof = native_audit._mask_arithmetic_proof(parsed, instructions[5], 0, "native_select", 1347, "_pke_native.c", "linux-x86_64")
        self.assertEqual(proof["pattern"], "simd-zero-minus-broadcast-match")
        self.assertEqual(proof["source_mapping"]["kind"], "caller-line-bracket")
        overwritten = instructions[:4] + [
            native_audit.Instruction(0x110A, "pshufd", "$0x00,%xmm2,%xmm1", "native_select", "", "/work/_pke_native.c", 1196),
            *instructions[4:],
        ]
        parsed = native_audit.Disassembly(overwritten, {"native_select": 0x1100, "PyLong_AsLong": 0x4000}, set(), "i386:x86-64")
        self.assertIsNone(native_audit._mask_arithmetic_proof(parsed, instructions[5], 0, "native_select", 1347, "_pke_native.c", "linux-x86_64"))

    def test_cpython_assert_requires_bounded_assert_call(self):
        branch = native_audit.Instruction(0x1000, "je", "2000 <f+0x1000>", "f", "", "/opt/python/include/python3.14/object.h", 284)
        target = native_audit.Instruction(0x2000, "lea", "0x10(%rip),%rdi", "f", "")
        assertion = native_audit.Instruction(0x2004, "call", "1070 <__assert_fail@plt>", "f", "")
        parsed = native_audit.Disassembly([branch, target, assertion], {"f": 0x1000}, set(), "i386:x86-64")
        self.assertTrue(native_audit._public_cpython_assert(branch, target, parsed))
        parsed = native_audit.Disassembly([branch, target], {"f": 0x1000}, set(), "i386:x86-64")
        self.assertFalse(native_audit._public_cpython_assert(branch, target, parsed))

        arm_branch = native_audit.Instruction(0x1000, "b.eq", "2000 <f+0x1000>", "f", "", "/opt/python/include/python3.14/cpython/bytesobject.h", 25)
        arm_target = native_audit.Instruction(0x2000, "adrp", "x0, 1000 <f>", "f", "")
        arm_assertion = native_audit.Instruction(0x2004, "bl", "1070 <__assert_fail@plt>", "f", "")
        parsed = native_audit.Disassembly([arm_branch, arm_target, arm_assertion], {"f": 0x1000}, {"__assert_fail"}, "aarch64")
        self.assertTrue(native_audit._public_cpython_assert(arm_branch, arm_target, parsed))
        direct_arm_branch = native_audit.Instruction(0x1000, "b.eq", "2004 <f+0x1004>", "f", "", "/opt/python/include/python3.14/cpython/bytesobject.h", 25)
        self.assertTrue(native_audit._public_cpython_assert(direct_arm_branch, arm_assertion, parsed))
        self.assertFalse(native_audit._public_cpython_assert(arm_branch, arm_assertion, parsed))
        for case, replacement in (
            ("wrong-call", native_audit.Instruction(0x2004, "bl", "1070 <memcpy@plt>", "f", "")),
            ("lookalike-call", native_audit.Instruction(0x2004, "bl", "1070 <__assert_fail_extra@plt>", "f", "")),
            ("early-return", native_audit.Instruction(0x2000, "ret", "", "f", "")),
            ("unexpected-call", native_audit.Instruction(0x2000, "bl", "1070 <memcpy@plt>", "f", "")),
            ("unexpected-jump", native_audit.Instruction(0x2000, "b", "2004 <f+0x1004>", "f", "")),
        ):
            with self.subTest(case=case):
                changed = [arm_branch, arm_target, arm_assertion]
                changed[1 if replacement.address == 0x2000 else 2] = replacement
                candidate = native_audit.Disassembly(changed, parsed.functions, parsed.imports, "aarch64")
                self.assertFalse(native_audit._public_cpython_assert(arm_branch, changed[1], candidate))
        outside = [arm_branch, *[
            native_audit.Instruction(0x2000 + index * 4, "mov", "x0, x0", "f", "")
            for index in range(8)
        ], native_audit.Instruction(0x2020, "bl", "1070 <__assert_fail@plt>", "f", "")]
        parsed = native_audit.Disassembly(outside, {"f": 0x1000}, {"__assert_fail"}, "aarch64")
        self.assertFalse(native_audit._public_cpython_assert(arm_branch, outside[1], parsed))
        wrong_header = native_audit.Instruction(0x1000, "b.eq", "2004 <f+0x1004>", "f", "", "/work/_bch_native.c", 25)
        self.assertFalse(native_audit._public_cpython_assert(wrong_header, arm_assertion, parsed))

    def test_aarch64_vector_zero_requires_unmodified_origin_for_every_source(self):
        def instruction(address, mnemonic, operands):
            return native_audit.Instruction(address, mnemonic, operands, "f", "")

        instructions = [
            instruction(0x1000, "movi", "v0.2d, #0x0"),
            instruction(0x1004, "movi", "v1.16b, #0"),
            instruction(0x1008, "str", "q0, [sp, #16]"),
            instruction(0x100C, "stur", "d1, [x29, #-16]"),
            instruction(0x1010, "stp", "q0, q1, [x29, #-32]"),
        ]

        def accepted(sequence, index):
            parsed = native_audit.Disassembly(sequence, {"f": 0x1000}, set(), "aarch64")
            return native_audit._context_zero_store(parsed, sequence[index], "linux-aarch64")[0]

        for index in (2, 3, 4):
            with self.subTest(valid_store=index):
                self.assertTrue(accepted(instructions, index))
        self.assertFalse(accepted(instructions[2:], 0))
        scalar = [
            instruction(0x1000, "sturb", "wzr, [x29, #-40]"),
            instruction(0x1004, "stp", "xzr, xzr, [sp]"),
            instruction(0x1008, "stp", "xzr, w8, [sp]"),
        ]
        self.assertTrue(accepted(scalar, 0))
        self.assertTrue(accepted(scalar, 1))
        self.assertFalse(accepted(scalar, 2))
        self.assertEqual(native_audit._att_immediates("$0x20, #0x100, #-4"), {32, 256, -4})
        self.assertEqual(native_audit._att_immediates("#0x1 // #2"), {1})

        nonzero = list(instructions)
        nonzero[1] = instruction(0x1004, "movi", "v1.16b, #0x1")
        self.assertTrue(accepted(nonzero, 2))
        self.assertFalse(accepted(nonzero, 3))
        self.assertFalse(accepted(nonzero, 4))
        for case, overwrite in (
            ("nonzero-overwrite", instruction(0x1006, "movi", "v0.2d, #1")),
            ("vector-load", instruction(0x1006, "ldr", "q0, [x8]")),
            ("pair-load", instruction(0x1006, "ldp", "q0, q1, [x8]")),
            ("call", instruction(0x1006, "bl", "900 <memset@plt>")),
            ("early-return", instruction(0x1006, "ret", "")),
            ("branch", instruction(0x1006, "b.eq", "1010 <f+0x10>")),
        ):
            with self.subTest(case=case):
                changed = [*instructions[:2], overwrite, *instructions[2:]]
                self.assertFalse(accepted(changed, 3))
                self.assertFalse(accepted(changed, 5))
        far = [instructions[0], *[
            instruction(0x1004 + index * 4, "mov", "w2, w3") for index in range(64)
        ], instruction(0x1104, "str", "q0, [sp]")]
        self.assertFalse(accepted(far, len(far) - 1))

    def test_aarch64_loop_requires_mapped_backedge_immediate_and_counter(self):
        loop = {
            "condition_line": 890, "body_start": 890, "body_end": 897,
            "condition": "index < N", "public_constants": [256],
        }

        def instruction(address, mnemonic, operands, line=890):
            return native_audit.Instruction(address, mnemonic, operands, "native_generate_key", "", "/work/_pke_native.c", line)

        instructions = [
            instruction(0x1000, "mov", "x1, x18", 891),
            instruction(0x1010, "add", "x0, x0, #0x30"),
            instruction(0x1014, "cmp", "x0, #0x1a0"),
            instruction(0x1018, "b.ne", "1000 <native_generate_key>", 896),
        ]

        def classify(sequence):
            parsed = native_audit.Disassembly(sequence, {"native_generate_key": 0x1000}, set(), "aarch64")
            target = next((item for item in sequence if item.address == native_audit._branch_target(sequence[-1])), None)
            nearby = sequence[1:-1]
            previous = native_audit._branch_previous(nearby, "linux-aarch64")
            return native_audit._linux_branch_classification(
                sequence[-1], target, previous, nearby, [loop], parsed,
                "_pke_native.c", True, "linux-aarch64",
            )[0]

        self.assertEqual(classify(instructions), "fixed_public_loop_backedge")
        post_compare = [
            *instructions[:3],
            instruction(0x1016, "and", "v3.16b, v1.16b, v18.16b", 895),
            instruction(0x1018, "add", "x17, x17, #0x10"),
            instruction(0x101C, "b.ne", "1000 <native_generate_key>", 896),
        ]
        self.assertEqual(classify(post_compare), "fixed_public_loop_backedge")
        for mnemonic, operands in (("bl", "900 <memcpy@plt>"), ("ands", "x1, x1, #0x1")):
            with self.subTest(flags_after_compare=mnemonic):
                changed = [
                    *instructions[:3],
                    instruction(0x1016, mnemonic, operands, 895),
                    instruction(0x1018, "b.ne", "1000 <native_generate_key>", 896),
                ]
                self.assertEqual(classify(changed), "branch_on_secret_data_line")
        for case, index, mnemonic, operands in (
            ("wrong-update-register", 1, "add", "x1, x1, #0x30"),
            ("variable-update", 1, "add", "x0, x0, x1"),
            ("register-bound", 2, "cmp", "x0, x1"),
            ("wrong-target", 3, "b.ne", "1020 <native_generate_key+0x20>"),
        ):
            with self.subTest(case=case):
                changed = list(instructions)
                changed[index] = instruction(changed[index].address, mnemonic, operands, changed[index].line)
                self.assertEqual(classify(changed), "branch_on_secret_data_line")
        overwritten = [*instructions[:2], instruction(0x1012, "mov", "x0, x1"), *instructions[2:]]
        self.assertEqual(classify(overwritten), "branch_on_secret_data_line")
        called = [*instructions[:2], instruction(0x1012, "bl", "900 <memcpy@plt>"), *instructions[2:]]
        self.assertEqual(classify(called), "branch_on_secret_data_line")
        unmapped = list(instructions)
        unmapped[0] = instruction(0x1000, "mov", "x1, x18", 100)
        self.assertEqual(classify(unmapped), "branch_on_secret_data_line")

        stale_counter = [instructions[1], *[
            instruction(0x1100 + index * 4, "mov", "w2, w3") for index in range(64)
        ], instructions[2]]
        self.assertFalse(native_audit._counter_updated(instructions[2], stale_counter, "linux-aarch64"))
        decrement = instruction(0x1020, "subs", "w8, w8, #0x1", 133)
        self.assertTrue(native_audit._counter_updated(decrement, [decrement], "linux-aarch64"))
        long_body = [decrement, *[
            instruction(0x1024 + index * 4, "and", "v3.16b, v1.16b, v18.16b") for index in range(40)
        ], instruction(0x10CC, "add", "x17, x17, #0x10")]
        self.assertTrue(native_audit._counter_updated(decrement, long_body, "linux-aarch64"))
        wrong_decrement = instruction(0x1020, "subs", "w8, w9, #0x1", 133)
        self.assertFalse(native_audit._counter_updated(wrong_decrement, [wrong_decrement], "linux-aarch64"))

    def test_free_threaded_refcount_requires_complete_public_handle_sequence(self):
        header = "/opt/python/include/python3.14t/refcount.h"

        def instruction(address, mnemonic, operands, line=None):
            return native_audit.Instruction(
                address,
                mnemonic,
                operands,
                "native_decode_block",
                "",
                header if line is not None else None,
                line,
            )

        instructions = [
            instruction(0x1000, "cmp", "$0xffffffff,%ecx"),
            instruction(0x1004, "je", "4000 <native_decode_block+0x3000>", 366),
            instruction(0x1008, "mov", "%fs:0x0,%rdx"),
            instruction(0x100C, "cmp", "%rdx,(%r14)"),
            instruction(0x1010, "jne", "3000 <native_decode_block+0x2000>", 371),
            instruction(0x1014, "dec", "%ecx"),
            instruction(0x1018, "mov", "%ecx,0xc(%r14)"),
            instruction(0x101C, "jne", "4000 <native_decode_block+0x3000>", 374),
            instruction(0x1020, "mov", "%r14,%rdi"),
            instruction(0x1024, "mov", "%rax,%r14"),
            instruction(0x1028, "call", "1030 <_Py_MergeZeroLocalRefcount@plt>"),
            instruction(0x102C, "jmp", "4000 <native_decode_block+0x3000>"),
            instruction(0x3000, "mov", "%r14,%rdi"),
            instruction(0x3004, "mov", "%rax,%r14"),
            instruction(0x3008, "call", "10b0 <_Py_DecRefShared@plt>"),
            instruction(0x4000, "mov", "0xc(%rbx),%ecx"),
        ]
        parsed = native_audit.Disassembly(
            instructions,
            {"native_decode_block": 0x1000},
            {"_Py_MergeZeroLocalRefcount", "_Py_DecRefShared"},
            "i386:x86-64",
        )
        report = {"public_machine_lines": [491, 492]}
        for index in (1, 4, 7):
            with self.subTest(valid_branch=index):
                self.assertTrue(native_audit._public_cpython_refcount(
                    instructions[index], parsed, report, True
                ))
        self.assertFalse(native_audit._public_cpython_refcount(
            instructions[1], parsed, report, False
        ))
        self.assertFalse(native_audit._public_cpython_refcount(
            instructions[1], parsed, {}, True
        ))
        cases = (
            ("wrong-immortal-constant", 0, "operands", "$0x0,%ecx"),
            ("missing-owner-check", 3, "mnemonic", "test"),
            ("wrong-local-branch", 7, "mnemonic", "je"),
            ("wrong-merge-call", 10, "operands", "1030 <memcpy@plt>"),
            ("wrong-shared-call", 14, "operands", "10b0 <memcpy@plt>"),
            ("wrong-common-exit", 1, "operands", "3000 <native_decode_block+0x2000>"),
        )
        for case, index, attribute, value in cases:
            changed = list(instructions)
            changed[index] = native_audit.Instruction(
                changed[index].address,
                value if attribute == "mnemonic" else changed[index].mnemonic,
                value if attribute == "operands" else changed[index].operands,
                changed[index].function,
                "",
                changed[index].file,
                changed[index].line,
            )
            candidate = native_audit.Disassembly(
                changed, parsed.functions, parsed.imports, parsed.architecture
            )
            for branch in (1, 4, 7):
                with self.subTest(case=case, branch=branch):
                    self.assertFalse(native_audit._public_cpython_refcount(
                        changed[branch], candidate, report, True
                    ))

    def test_aarch64_stack_protector_requires_complete_guard_sequence(self):
        def instruction(address, mnemonic, operands):
            return native_audit.Instruction(address, mnemonic, operands, "native_finish", "")

        instructions = [
            instruction(0x1000, "adrp", "x1, 1f000 <__FRAME_END__>"),
            instruction(0x1004, "ldr", "x1, [x1, #4040]"),
            instruction(0x1008, "ldr", "x3, [sp, #40]"),
            instruction(0x100C, "ldr", "x2, [x1]"),
            instruction(0x1010, "subs", "x3, x3, x2"),
            instruction(0x1014, "b.ne", "1020 <native_finish+0x20>"),
            instruction(0x1018, "str", "x19, [sp, #64]"),
            instruction(0x101C, "ldp", "x29, x30, [sp, #48]"),
            instruction(0x1020, "bl", "900 <__stack_chk_fail@plt>"),
        ]

        def nearby(sequence):
            branch = next(index for index, item in enumerate(sequence) if item.address == 0x1014)
            return sequence[:branch]

        direct = native_audit.Disassembly(
            instructions, {"native_finish": 0x1000},
            {"__stack_chk_guard", "__stack_chk_fail"}, "aarch64",
        )
        self.assertTrue(native_audit._aarch64_stack_protector_branch(
            instructions[5], instructions[8], nearby(direct.instructions), direct
        ))
        def checked(sequence, target_index, mnemonic="b.ne", candidate=None):
            candidate = candidate or native_audit.Disassembly(sequence, direct.functions, direct.imports, "aarch64")
            target = sequence[target_index]
            branch = instruction(0x1014, mnemonic, f"{target.address:x} <native_finish+{target.address - 0x1000:x}>")
            return native_audit._aarch64_stack_protector_branch(branch, target, nearby(sequence), candidate)

        self.assertTrue(checked(instructions, 6, candidate=direct))
        cases = (
            ("missing-guard-import", 8, None, None),
            ("wrong-failure-call", 8, "operands", "900 <memcpy@plt>"),
            ("lookalike-failure-call", 8, "operands", "900 <__stack_chk_fail_extra@plt>"),
            ("missing-global-load", 3, "operands", "x2, [sp, #40]"),
            ("missing-stack-load", 2, "operands", "x3, [x1]"),
            ("wrong-frame-register", 2, "operands", "x3, [x28, #40]"),
            ("wrong-comparison", 4, "operands", "x3, x3, x4"),
            ("wrong-condition", 5, "mnemonic", "b.eq"),
            ("early-return", 6, "mnemonic", "ret"),
            ("unexpected-restore-call", 6, "mnemonic", "bl"),
            ("wrong-pointer-load", 1, "operands", "x1, [sp, #4040]"),
            ("wrong-page", 0, "operands", "x2, 1f000 <__FRAME_END__>"),
        )
        for case, index, attribute, value in cases:
            changed = list(instructions)
            imports = set(direct.imports)
            if case == "missing-guard-import":
                imports.remove("__stack_chk_guard")
            else:
                changed[index] = native_audit.Instruction(
                    changed[index].address,
                    value if attribute == "mnemonic" else changed[index].mnemonic,
                    value if attribute == "operands" else changed[index].operands,
                    changed[index].function,
                    "",
                )
            candidate = native_audit.Disassembly(changed, direct.functions, imports, "aarch64")
            with self.subTest(case=case):
                self.assertEqual(
                    checked(changed, 8, changed[5].mnemonic, candidate),
                    case in {"early-return", "unexpected-restore-call"},
                )
                self.assertFalse(checked(changed, 6, changed[5].mnemonic, candidate))
        for case, added in (
            ("overwritten-page", [instruction(0x1002, "mov", "x1, #0")]),
            ("overwritten-pointer", [instruction(0x1008, "mov", "x1, #0")]),
            ("overwritten-expected", [instruction(0x100E, "mov", "x2, #0")]),
            ("call-after-comparison", [instruction(0x1012, "bl", "900 <memcpy@plt>")]),
            ("flags-after-comparison", [instruction(0x1012, "ands", "x1, x1, #0x1")]),
            ("restore-out-of-window", [
                instruction(0x101C, "ldr", "x4, [sp, #64]"),
                instruction(0x1020, "ldr", "x5, [sp, #72]"),
                instruction(0x1024, "ldr", "x6, [sp, #80]"),
                instruction(0x1028, "ldr", "x7, [sp, #88]"),
                instruction(0x102C, "ldr", "x8, [sp, #96]"),
                instruction(0x1030, "ldr", "x9, [sp, #104]"),
                instruction(0x1034, "ldr", "x10, [sp, #112]"),
                instruction(0x1038, "ldr", "x11, [sp, #120]"),
            ]),
        ):
            if case == "overwritten-page":
                changed = instructions[:1] + added + instructions[1:]
            elif case == "overwritten-pointer":
                changed = instructions[:2] + added + instructions[2:]
            elif case == "overwritten-expected":
                changed = instructions[:4] + added + instructions[4:]
            elif case in {"call-after-comparison", "flags-after-comparison"}:
                changed = instructions[:5] + added + instructions[5:]
            else:
                changed = instructions[:8] + added + instructions[8:]
            candidate = native_audit.Disassembly(changed, direct.functions, direct.imports, "aarch64")
            with self.subTest(case=case):
                self.assertFalse(checked(changed, 6, candidate=candidate))
        spaced = instructions[:1] + [instruction(0x1002, "strb", "wzr, [sp, #64]")] + instructions[1:]
        self.assertTrue(checked(spaced, 8))
        wrong_branch = instruction(0x1014, "b.ne", "1018 <native_finish+0x18>")
        self.assertFalse(native_audit._aarch64_stack_protector_branch(
            wrong_branch, instructions[8], nearby(instructions), direct
        ))

        framed = [
            instruction(0x1000, "adrp", "x9, 1f000 <__FRAME_END__>"),
            instruction(0x1004, "ldr", "x9, [x9, #4040]"),
            instruction(0x1008, "ldur", "x8, [x29, #-40]"),
            instruction(0x100C, "ldr", "x9, [x9]"),
            instruction(0x1010, "subs", "x8, x9, x8"),
            instruction(0x1014, "b.ne", "1020 <native_finish+0x20>"),
            instruction(0x1018, "ldur", "x19, [sp, #64]"),
            instruction(0x101C, "ldp", "x29, x30, [sp, #48]"),
            instruction(0x1020, "bl", "900 <__stack_chk_fail@plt>"),
        ]
        candidate = native_audit.Disassembly(framed, direct.functions, direct.imports, "aarch64")
        self.assertTrue(checked(framed, 8, candidate=candidate))
        self.assertTrue(checked(framed, 6, candidate=candidate))
        compared = list(instructions)
        compared[4] = instruction(0x1010, "cmp", "x2, x3")
        self.assertTrue(checked(compared, 8))

    def test_stack_probe_and_canary_need_machine_patterns(self):
        target = native_audit.Instruction(0x1000, "sub", "$0x1000,%rsp", "generate_key_core", "")
        touch = native_audit.Instruction(0x1004, "orq", "$0x0,(%rsp)", "generate_key_core", "")
        previous = native_audit.Instruction(0x1008, "cmp", "%r11,%rsp", "generate_key_core", "")
        branch = native_audit.Instruction(0x100C, "jne", "1000 <generate_key_core>", "generate_key_core", "", "/work/_pke_native.c", 110)
        parsed = native_audit.Disassembly([target, touch, previous, branch], {"generate_key_core": 0x1000}, set(), "i386:x86-64")
        report = {"line": 100, "end_line": 200}
        self.assertTrue(native_audit._stack_probe_branch(branch, target, previous, report, parsed))
        self.assertFalse(native_audit._stack_probe_branch(branch, touch, previous, report, parsed))
        canary_target = native_audit.Instruction(0x2000, "call", "1170 <__stack_chk_fail@plt>", "f", "")
        nearby = [
            native_audit.Instruction(0x1000, "mov", "%fs:0x28,%rcx", "f", ""),
            native_audit.Instruction(0x1004, "cmp", "-0x10(%rbp),%rcx", "f", ""),
        ]
        self.assertTrue(native_audit._stack_protector_branch(branch, canary_target, nearby))
        self.assertFalse(native_audit._stack_protector_branch(branch, canary_target, nearby[:1]))


class LoadedCopyAuditTests(unittest.TestCase):
    def run_with_protected_copies(self, case="valid"):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            release = root / "release"
            protected = root / "protected"
            release.mkdir()
            archive = release / "vcb-kem.pyz"
            target = {
                "implementation": "cpython",
                "python_version": [3, 14, 0],
                "cache_tag": "cpython-314",
                "soabi": "test-abi",
                "ext_suffix": ".pyd",
                "platform": "win-amd64",
                "machine": "amd64",
                "pointer_bits": 64,
                "byteorder": "little",
                "debug": False,
                "gil_disabled": False,
            }
            documents = {}
            expected_paths = {}
            for module in native_audit.MODULES:
                filename = f"{module}.pyd"
                binary = protected / module / filename
                binary.parent.mkdir(parents=True)
                content = f"verified-copy:{module}".encode()
                binary.write_bytes(content)
                source_path = native_audit.ROOT / "src" / "vcb_kem" / f"{module}.c"
                metadata = {
                    "module": module,
                    "target": dict(target),
                    "source": {
                        "path": f"src/vcb_kem/{module}.c",
                        "name": f"{module}.c",
                        "sha256": native_audit.sha256(source_path.read_bytes()),
                    },
                    "binary": {"filename": filename, "sha256": native_audit.sha256(content)},
                    "loaded_binary": {
                        "path": str(binary.resolve()),
                        "sha256": native_audit.sha256(content),
                        "source": "verified-per-user-copy",
                    },
                }
                loaded_file = binary
                if module == "_bch_native":
                    if case == "module-file":
                        loaded_file = protected / "elsewhere" / filename
                    elif case == "source-marker":
                        metadata["loaded_binary"]["source"] = "release-directory"
                    elif case == "loaded-hash":
                        metadata["loaded_binary"]["sha256"] = "0" * 64
                    elif case == "target":
                        metadata["target"]["machine"] = "wrong-target"
                    elif case == "filename":
                        metadata["binary"]["filename"] = "wrong.pyd"
                    elif case == "source-hash":
                        metadata["source"]["sha256"] = "0" * 64
                    elif case == "binary-change":
                        binary.write_bytes(b"changed-after-metadata")
                documents[module] = metadata
                expected_paths[module] = (loaded_file, binary)
            package = {
                "__init__.py": "",
                "_native.py": (
                    "import json\n"
                    f"TARGET = json.loads({json.dumps(target)!r})\n"
                    "def runtime_target():\n"
                    "    return json.loads(json.dumps(TARGET))\n"
                    "def native_metadata(loaded):\n"
                    "    return json.loads(loaded.metadata)\n"
                ),
            }
            for module, wrapper in (("_bch_native", "bch"), ("_pke_native", "pke")):
                loaded_file, _ = expected_paths[module]
                package[f"{wrapper}.py"] = (
                    "import types\n"
                    f"loaded = types.SimpleNamespace(__name__='vcb_kem.{module}', "
                    f"__file__={str(loaded_file.resolve())!r}, metadata={json.dumps(documents[module])!r})\n"
                    "def _native_module():\n"
                    "    return loaded\n"
                )
            with zipfile.ZipFile(archive, "w") as bundle:
                for name, content in package.items():
                    bundle.writestr(f"vcb_kem/{name}", content)
            machine_paths = []

            def machine(module, metadata, source, archive, directory):
                machine_paths.append((module, Path(metadata["loaded_binary"]["path"])))
                return {"module": module, "passed": True, "violations": []}

            with (
                patch.dict(sys.modules, {}, clear=False),
                patch.object(sys, "path", list(sys.path)),
                patch.object(native_audit, "_audit_machine_safe", side_effect=machine),
            ):
                for name in list(sys.modules):
                    if name == "vcb_kem" or name.startswith("vcb_kem."):
                        sys.modules.pop(name)
                report = native_audit.run_audit(archive, root / "disassembly")
            return report, machine_paths, archive, expected_paths

    def test_run_audit_binds_real_protected_copy_paths_and_rejects_mismatches(self):
        report, paths, archive, expected = self.run_with_protected_copies()
        self.assertTrue(report["passed"], report["provenance"]["violations"])
        self.assertEqual(len(paths), 2)
        for module, path in paths:
            self.assertEqual(path, expected[module][1].resolve())
            self.assertNotEqual(path.parent, archive.parent)
        for case in ("module-file", "source-marker", "loaded-hash", "target", "filename", "binary-change", "source-hash"):
            with self.subTest(case=case):
                report, _, _, _ = self.run_with_protected_copies(case)
                self.assertFalse(report["passed"])
                if case == "source-hash":
                    self.assertIn("workspace_source_hash_mismatch", {
                        item["kind"] for item in report["source_analysis"]["_bch_native"]["violations"]
                    })
                else:
                    self.assertFalse(report["provenance"]["passed"])


class MsvcInlineZeroLoopTests(unittest.TestCase):
    def proof(self, counter=4, zero=0, extra_entry=False, update="rax,[rax+1]", update_line=5):
        sequence = [
            (0x1000, "mov", f"r14d,{counter}", 1),
            (0x1004, "xor" if zero == 0 else "mov", "r13d,r13d" if zero == 0 else f"r13d,{zero}", 1),
            (0x1008, "jne" if extra_entry else "nop", "0000000000001010" if extra_entry else "", 1),
            (0x100C, "lea", "rax,[rsp+20h]", 5),
            (0x1010, "mov", "byte ptr [rax],r13b", 5),
            (0x1014, "lea", update, update_line),
            (0x1018, "sub", "r14,1", 5),
            (0x101C, "jne", "0000000000001010", 5),
            (0x1020, "ret", "", 1),
        ]
        instructions = [
            native_audit.Instruction(address, mnemonic, operands, "sensitive", "raw", "synthetic.c", line)
            for address, mnemonic, operands, line in sequence
        ]
        parsed = native_audit.Disassembly(instructions, {"sensitive": 0x1000}, set(), "8664:x64")
        call = {"line": 5, "target": "temporary", "length_evidence": {"expected_bytes": 4}}
        return native_audit._msvc_inline_zero_loop(parsed, instructions[4], "sensitive", call, "synthetic.c")

    def test_fixed_count_loop_requires_exact_cfg_and_values(self):
        evidence = self.proof()
        self.assertTrue(evidence["passed"], evidence)
        self.assertEqual(evidence["iterations"], 4)
        self.assertEqual(evidence["counter"]["value"], ("const", 4))
        self.assertEqual(evidence["zero_source"]["value"], ("const", 0))

    def test_wrong_count_nonzero_source_and_extra_entry_fail(self):
        for case, kwargs in (
            ("count", {"counter": 3}),
            ("zero", {"zero": 1}),
            ("extra-entry", {"extra_entry": True}),
            ("step", {"update": "rax,[rax+2]"}),
            ("mapping", {"update_line": 6}),
        ):
            with self.subTest(case=case):
                evidence = self.proof(**kwargs)
                self.assertIsNotNone(evidence)
                self.assertFalse(evidence["passed"], evidence)

    def test_win64_calls_preserve_rdi_but_not_rcx(self):
        instructions = [
            native_audit.Instruction(0x1000, "mov", "edi,160h", "sensitive", "raw"),
            native_audit.Instruction(0x1005, "mov", "ecx,160h", "sensitive", "raw"),
            native_audit.Instruction(0x100A, "call", "2000 <other>", "sensitive", "raw"),
            native_audit.Instruction(0x100F, "nop", "", "sensitive", "raw"),
        ]
        parsed = native_audit.Disassembly(instructions, {"sensitive": 0x1000}, set(), "8664:x64")
        states, _, valid = native_audit._msvc_register_dataflow(parsed, "sensitive")
        self.assertTrue(valid)
        self.assertEqual(states[0x100F]["rdi"], ("const", 352))
        self.assertIsNone(states[0x100F]["rcx"])


class DirectZeroArgumentTests(unittest.TestCase):
    def test_supported_calling_conventions_require_traceable_arguments(self):
        cases = {
            "linux-x86_64": [
                ("lea", "-0x4(%rbp),%rdi"),
                ("mov", "$0x4,%esi"),
                ("call", "2000 <secure_zero>"),
            ],
            "linux-aarch64": [
                ("add", "x0, sp, #0x10"),
                ("mov", "w1, #0x4"),
                ("bl", "2000 <secure_zero>"),
            ],
            "win-amd64": [
                ("lea", "rcx,[rsp+40h]"),
                ("mov", "edx,4"),
                ("call", "2000 <secure_zero>"),
            ],
            "win32": [
                ("push", "4"),
                ("lea", "eax,[ebp-4]"),
                ("push", "eax"),
                ("call", "2000 <secure_zero>"),
            ],
        }
        for platform, sequence in cases.items():
            with self.subTest(platform=platform):
                instructions = [
                    native_audit.Instruction(0x1000 + index * 4, mnemonic, operands, "caller", "raw")
                    for index, (mnemonic, operands) in enumerate(sequence)
                ]
                parsed = native_audit.Disassembly(instructions, {"caller": 0x1000}, set(), "architecture")
                evidence = native_audit._direct_call_arguments(parsed, instructions[-1], platform, 4)
                self.assertTrue(evidence["passed"], evidence)

    def test_empty_independent_zero_body_fails_closed(self):
        parsed = native_audit.Disassembly([], {"secure_zero": 0x2000}, set(), "architecture")
        evidence = native_audit._secure_zero_body_proof(parsed, "linux-x86_64", "synthetic.c", {})
        self.assertFalse(evidence["passed"])
        self.assertEqual(evidence["instruction_count"], 0)
        self.assertFalse(evidence["normal_return_addresses"])

    def zero_length_body(self, first="rdx,rdx", extra_bypass=False):
        sequence = [
            (0x2000, "test", first),
            (0x2003, "je", "0000000000002020"),
        ]
        if extra_bypass:
            sequence.extend([
                (0x2005, "test", "rcx,rcx"),
                (0x2008, "je", "0000000000002010"),
                (0x200B, "jmp", "0000000000002030"),
            ])
        else:
            sequence.append((0x2005, "nop", "word ptr [rax+rax]"))
        sequence.extend([
            (0x2010, "mov", "byte ptr [rcx],0"),
            (0x2013, "lea", "rcx,[rcx+1]"),
            (0x2017, "sub", "rdx,1"),
            (0x201B, "jne", "0000000000002010"),
            (0x2020, "ret", ""),
        ])
        if extra_bypass:
            sequence.append((0x2030, "ret", ""))
        instructions = [
            native_audit.Instruction(address, mnemonic, operands, "secure_zero", "raw", "synthetic.c", 2)
            for address, mnemonic, operands in sequence
        ]
        parsed = native_audit.Disassembly(instructions, {"secure_zero": 0x2000}, set(), "8664:x64")
        return native_audit._secure_zero_body_proof(parsed, "win-amd64", "synthetic.c", {"line": 1, "end_line": 10})

    def test_entry_zero_length_exit_is_explicitly_proven(self):
        evidence = self.zero_length_body()
        self.assertTrue(evidence["passed"], evidence)
        self.assertEqual(evidence["zero_length_exit"]["length_register"], "rdx")
        self.assertEqual(evidence["uncovered_return_addresses"], [])
        self.assertEqual(len(evidence["zero_store_uncovered_return_addresses"]), 1)

    def test_zero_length_exit_never_hides_wrong_register_or_another_bypass(self):
        self.assertFalse(self.zero_length_body(first="rcx,rcx")["passed"])
        evidence = self.zero_length_body(extra_bypass=True)
        self.assertFalse(evidence["passed"])
        self.assertEqual(evidence["uncovered_return_addresses"], ["0x2020", "0x2030"])


@unittest.skipUnless(native_audit.os.name == "nt", "requires the Windows machine audit path")
class WindowsMachineCleanupLengthTests(unittest.TestCase):
    def audit_cleanup(self, length, mode, change_binary=False, argument_mode="valid", body_mode="valid"):
        c_source = f"""
static void secure_zero(void *pointer, size_t length) {{ }}
static uint32_t ct_select32(uint32_t left, uint32_t right, uint32_t mask) {{
    uint32_t result = (left & mask) | (right & ~mask);
    secure_zero(&left, {length});
    secure_zero(&right, sizeof(right));
    secure_zero(&mask, sizeof(mask));
    return result;
}}
"""
        source = native_audit.analyze_source(c_source, "synthetic")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            release = root / "release"
            protected = root / "protected"
            release.mkdir()
            protected.mkdir()
            binary = protected / "synthetic.pyd"
            binary.write_bytes(b"protected-native")
            pdb = release / "synthetic.pdb"
            pdb.write_bytes(b"pdb")
            digest = native_audit.sha256(binary.read_bytes())
            header = {"format": "PE", "machine": 0x8664, "optional_magic": 0x20B}
            metadata = {
                "module": "synthetic",
                "loaded_binary": {
                    "path": str(binary), "sha256": digest, "source": "verified-per-user-copy",
                },
                "binary": {"filename": binary.name, "sha256": digest, **header},
                "target": {"platform": "win-amd64", "pointer_bits": 64, "byteorder": "little"},
                "source": {"name": "synthetic.c"},
                "compiler": {
                    "family": "msvc", "path": "cl.exe", "argv": ["cl.exe", "synthetic.c"],
                    "returncode": 0, "version": {},
                },
            }
            instructions = []
            for index, call in enumerate(source["functions"]["ct_select32"]["secure_zero_calls"]):
                address = 0x1000 + index * 0x10
                if mode == "direct":
                    pointer_operands = "rcx,0" if argument_mode == "wrong-pointer" else "rcx,[rbp+rcx]" if argument_mode == "indexed-pointer" else "rcx,[rbp-4]"
                    setup = [
                        (address, "mov" if argument_mode == "wrong-pointer" else "lea", pointer_operands),
                    ]
                    if argument_mode != "missing-length":
                        setup.append((address + 4, "mov", "edx,1" if argument_mode == "wrong-length" else "edx,4"))
                    setup.append((address + 8, "call", "2000 <secure_zero>"))
                else:
                    setup = [(address, "mov", "byte ptr [rcx],0")]
                for instruction_address, mnemonic, operands in setup:
                    instructions.append(native_audit.Instruction(
                        instruction_address, mnemonic, operands, "<before-functions>", "",
                        "synthetic.c", call["line"], "synthetic.c", call["line"],
                    ))
            secure_line = source["functions"]["secure_zero"]["line"]
            if body_mode == "bypass-return":
                body = [
                    (0x2000, "jne", "0000000000002010"),
                    (0x2004, "mov", "byte ptr [rcx],0"),
                    (0x2008, "ret", ""),
                    (0x2010, "ret", ""),
                ]
            else:
                body = [
                    (0x2000, "mov", "byte ptr [rcx],0"),
                    (0x2004, "ret", ""),
                ]
            instructions.extend(native_audit.Instruction(
                address, mnemonic, operands, "<before-functions>", "",
                "synthetic.c", secure_line, "synthetic.c", secure_line,
            ) for address, mnemonic, operands in body)
            disassembly = native_audit.Disassembly(instructions, {}, set(), "8664:x64")

            def run(argv, environment, cwd):
                output = b"COFF/PE Dumper Version" if argv[-1] == "/?" else b"disassembly"
                return {"argv": argv, "cwd": str(cwd), "returncode": 0, "stdout": output, "stderr": b""}

            def parse(_text):
                if change_binary:
                    binary.write_bytes(b"changed-during-disassembly")
                return disassembly

            with (
                patch.object(native_audit, "_binary_header", return_value=header),
                patch.object(native_audit, "_msvc_tool", return_value=(Path("dumpbin.exe"), {})),
                patch.object(native_audit, "_run_command", side_effect=run),
                patch.object(native_audit, "_parse_dumpbin", side_effect=parse),
                patch.object(native_audit, "_validate_pdb", return_value=pdb),
                patch.object(native_audit, "DbgHelpMapper") as mapper,
            ):
                mapper.return_value.line.return_value = None
                mapper.return_value.inline_line.return_value = None
                return native_audit._audit_machine("synthetic", metadata, source, release / "app.pyz", root / "disassembly")

    def test_direct_and_inline_cannot_backfill_incomplete_source_lengths(self):
        for mode in ("direct", "inline"):
            for length in ("0u", "1u"):
                with self.subTest(mode=mode, length=length):
                    report = self.audit_cleanup(length, mode)
                    evidence = next(item for item in report["secure_zero_evidence"] if item["target"] == "left")
                    self.assertFalse(evidence["source_cleanup_complete"])
                    self.assertFalse(evidence["direct_call_to_verified_zero_body"])
                    self.assertFalse(evidence["inline_zero_store"])
                    self.assertFalse(evidence["passed"])
                    self.assertFalse(report["passed"])
                    self.assertIn("secure_zero_source_length_unproven", {item["kind"] for item in report["violations"]})
            with self.subTest(mode=mode, valid=True):
                report = self.audit_cleanup("sizeof(left)", mode)
                evidence = next(item for item in report["secure_zero_evidence"] if item["target"] == "left")
                self.assertTrue(evidence["source_cleanup_complete"])
                self.assertTrue(evidence["passed"])
                self.assertTrue(report["passed"], report["violations"])

    def test_loaded_binary_change_during_machine_audit_fails(self):
        report = self.audit_cleanup("sizeof(left)", "direct", change_binary=True)
        self.assertFalse(report["passed"])
        self.assertIn("binary_changed_during_audit", {item["kind"] for item in report["violations"]})

    def test_direct_zero_rejects_wrong_or_missing_machine_arguments(self):
        for argument_mode in ("wrong-pointer", "indexed-pointer", "wrong-length", "missing-length"):
            with self.subTest(argument_mode=argument_mode):
                report = self.audit_cleanup("sizeof(left)", "direct", argument_mode=argument_mode)
                evidence = next(item for item in report["secure_zero_evidence"] if item["target"] == "left")
                self.assertFalse(evidence["direct_argument_evidence"][0]["passed"])
                self.assertFalse(evidence["direct_call_to_verified_zero_body"])
                self.assertFalse(report["passed"])
                self.assertIn("secure_zero_not_confirmed", {item["kind"] for item in report["violations"]})

    def test_independent_zero_body_rejects_normal_return_bypass(self):
        report = self.audit_cleanup("sizeof(left)", "direct", body_mode="bypass-return")
        self.assertFalse(report["secure_zero_body_evidence"]["passed"])
        self.assertTrue(report["secure_zero_body_evidence"]["uncovered_return_addresses"])
        self.assertFalse(report["passed"])
        self.assertIn("secure_zero_normal_exit_coverage_unproven", {item["kind"] for item in report["violations"]})


@unittest.skipUnless(
    os.environ.get("VCB_NATIVE_AUDIT_RUN_INTEGRATION") == "1",
    "set VCB_NATIVE_AUDIT_RUN_INTEGRATION=1 to run the real compiler/objdump integration",
)
class RealCompilerIntegrationTests(unittest.TestCase):
    def test_compiled_secret_and_public_divisions_are_distinguished(self):
        if os.name == "nt":
            self.skipTest("requires an ELF compiler and objdump")
        compiler = shutil.which("cc")
        objdump = shutil.which("objdump")
        if not compiler or not objdump:
            self.skipTest("cc and objdump are required")
        # GCC can lower division by 3 to multiply/shift even at -O0.
        # A public runtime divisor keeps both machine divisions observable.
        source_text = (
            "void sensitive(const unsigned int *secret, unsigned int *output, unsigned int length, unsigned int width) {\n"
            "    output[0] = secret[0] / width;\n"
            "    output[1] = length / width;\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source_path = root / "synthetic.c"
            binary = root / "synthetic.so"
            source_path.write_text(source_text, encoding="utf-8")
            subprocess.run(
                [compiler, "-O0", "-g", "-fno-inline", "-fPIC", "-shared", str(source_path), "-o", str(binary)],
                check=True, capture_output=True,
            )
            disassembled = subprocess.run(
                [objdump, "--file-headers", "--disassemble", "--line-numbers", "--no-show-raw-insn", "--wide", str(binary)],
                check=True, capture_output=True, text=True,
            ).stdout
        parsed = native_audit._parse_objdump(disassembled, "")
        report = native_audit.analyze_source(source_text, secret_inputs={"sensitive": ("secret",)})
        platform = "linux-aarch64" if parsed.architecture == "aarch64" else "linux-x86_64"
        evidence, violations = native_audit._audit_divisions(
            parsed, report["functions"], {"sensitive"}, source_path.name, platform,
        )
        self.assertGreaterEqual(len(evidence), 2, disassembled)
        self.assertTrue(any(item["passed"] for item in evidence), evidence)
        self.assertTrue(any(not item["passed"] and item["secret_mapped"] for item in evidence), evidence)
        self.assertIn("machine_secret_division", {item["kind"] for item in violations})


class CommandContractTests(unittest.TestCase):
    def test_script_import_binds_the_same_audit_module(self):
        code = (
            "import runpy, sys, types\n"
            "namespace = runpy.run_path('analysis/native_audit.py', run_name='audit_import_probe')\n"
            "module = types.ModuleType('audit_import_probe')\n"
            "module.__dict__.update(namespace)\n"
            "sys.modules['audit_import_probe'] = module\n"
            "helper = namespace['_load_dwarf']()\n"
            "assert helper.audit is sys.modules['audit_import_probe']\n"
            "print(helper.__name__)\n"
        )
        completed = subprocess.run(
            [sys.executable, "-c", code],
            cwd=native_audit.ROOT,
            capture_output=True,
            text=True,
        )
        self.assertEqual(completed.returncode, 0, completed.stderr)
        self.assertEqual(completed.stdout.strip(), "analysis.native_dwarf")

    def test_output_is_atomically_written_only_after_run_audit_returns(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            output = root / "native-audit.json"
            report = native_audit._base_report(root / "vcb-kem.pyz")
            report["passed"] = True

            def completed(*args):
                self.assertFalse(output.exists())
                return report

            with patch.object(native_audit, "run_audit", side_effect=completed) as run, redirect_stdout(io.StringIO()):
                native_audit.main([
                    "--archive", str(root / "vcb-kem.pyz"),
                    "--output", str(output),
                    "--disassembly-dir", str(root / "disassembly"),
                ])
            run.assert_called_once()
            written = json.loads(output.read_text(encoding="utf-8"))
            self.assertTrue(written["passed"])
            for key in ("artifacts", "source_analysis", "machine_code", "provenance", "limitations"):
                self.assertIn(key, written)
            self.assertFalse(list(root.glob(".native-audit.json-*")))


if __name__ == "__main__":
    unittest.main()
