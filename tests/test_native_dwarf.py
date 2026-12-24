import copy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from analysis import native_audit as audit
from analysis import native_dwarf as dwarf


def die(offset, depth, tag, **attrs):
    lines = [f" <{depth}><{offset:x}>: Abbrev Number: 1 ({tag})"]
    for key, value in attrs.items():
        if key == "name":
            value = f"(strx1) (offset: 0x0): {value}"
        elif key in {"decl_line", "byte_size", "count"}:
            value = f"(data2) {value}"
        elif key in {"type", "abstract_origin"}:
            value = f"(ref4) <0x{value:x}>"
        elif key == "low_pc":
            value = f"(addrx) (index: 0x0): 0x{value:x}"
        elif key == "high_pc":
            value = f"(data4) 0x{value:x}"
        elif key == "location" and isinstance(value, int):
            value = f"(loclistx) (index: 0x0): 0x{value:x} (location list)"
        elif key == "location":
            value = f"(exprloc) ({value})"
        lines.append(f"    <{offset + 1:x}> DW_AT_{key}: {value}")
    return "\n".join(lines) + "\n"


def instruction(address, mnemonic, operands, function, source, line=None, frames=()):
    return audit.Instruction(address, mnemonic, operands, function, "", source, line, source, line, tuple(frames))


def call(target, line):
    return {"line": line, "target": target, "target_kind": "var", "required": True, "length": f"sizeof ( {target} )"}


def debug_fixture(module):
    source = f"{module}.c"
    lines = [die(0, 0, "DW_TAG_compile_unit", name=f"/work/src/vcb_kem/{source}")]
    lines.extend([
        die(0x10, 1, "DW_TAG_base_type", name="unsigned char", byte_size=1),
        die(0x20, 1, "DW_TAG_base_type", name="unsigned short", byte_size=2),
        die(0x30, 1, "DW_TAG_base_type", name="unsigned int", byte_size=4),
        die(0x40, 1, "DW_TAG_array_type", type=0x10),
        die(0x41, 2, "DW_TAG_subrange_type", count=33),
        die(0x50, 1, "DW_TAG_array_type", type=0x10),
        die(0x51, 2, "DW_TAG_subrange_type", count=16),
        die(0x60, 1, "DW_TAG_array_type", type=0x20),
        die(0x61, 2, "DW_TAG_subrange_type", count=256),
    ])
    functions = {"secure_zero": {"line": 58 if module == "_bch_native" else 129, "end_line": 66 if module == "_bch_native" else 136}}
    needed = []
    locations = []
    instructions = []
    if module == "_bch_native":
        lines.extend([
            die(0x100, 1, "DW_TAG_subprogram", name="native_decode_block", decl_line=460, low_pc=0x1240, high_pc=0x1324),
            die(0x110, 2, "DW_TAG_variable", name="output", decl_line=463, type=0x50, location="DW_OP_fbreg: -304"),
            die(0x120, 2, "DW_TAG_variable", name="valid", decl_line=464, type=0x30, location=0x525),
        ])
        functions["native_decode_block"] = {
            "line": 460, "end_line": 496,
            "controls": [{"line": 481, "public": True, "expression": "output_object == NULL"}],
        }
        needed = [("native_decode_block", call("output", 482)), ("native_decode_block", call("valid", 483)), ("native_decode_block", call("output", 493)), ("native_decode_block", call("valid", 494))]
        frames = [audit.InlineFrame("secure_zero", source, 63, f"{source}:63"), audit.InlineFrame("native_decode_block", None, None, f"{source}:?")]
        instructions.extend([
            instruction(0x23E4, "add", "x0, sp, #0x5a0", "native_decode_block", source, 477),
            instruction(0x23E8, "mov", "w1, #0x10", "native_decode_block", source, 477),
            instruction(0x23EC, "bl", "970 <PyBytes_FromStringAndSize@plt>", "native_decode_block", source, 477),
            instruction(0x23F0, "cbz", "x0, 24ac <native_decode_block+0x126c>", "native_decode_block", source, 481),
            instruction(0x23F4, "mov", "x20, x0", "native_decode_block", source, 486),
            instruction(0x23F8, "bl", "a00 <PyTuple_Pack@plt>", "native_decode_block", source, 487),
            instruction(0x23FC, "mov", "x20, x0", "native_decode_block", source, 488),
            instruction(0x2400, "b", "24ac <native_decode_block+0x126c>", "native_decode_block", source, 492),
        ])
        for index in range(16):
            instructions.append(instruction(0x24AC + index * 4, "strb", f"wzr, [sp, #{1440 + index}]", "native_decode_block", source, 63, frames))
        for index, offset in enumerate((156, 152, 148, 144)):
            instructions.append(instruction(0x24EC + index * 4, "strb", f"wzr, [sp, #{offset}]", "native_decode_block", source, 63, frames))
        instructions.extend([
            instruction(0x24FC, "b", "1424 <native_decode_block+0x1e4>", "native_decode_block", source, 496),
            instruction(0x1424, "ret", "", "native_decode_block", source, 496),
        ])
        locations.append("00000525 00000000000021f0 0000000000002564 (DW_OP_breg31 (sp): 156; DW_OP_piece: 1; DW_OP_breg31 (sp): 152; DW_OP_piece: 1; DW_OP_breg31 (sp): 148; DW_OP_piece: 1; DW_OP_breg31 (sp): 144; DW_OP_piece: 1)")
    else:
        lines.extend([
            die(0x70, 1, "DW_TAG_variable", name="previous_locator", decl_line=460, type=0x40),
            die(0x80, 1, "DW_TAG_variable", name="updates", decl_line=462, type=0x40),
            die(0x90, 1, "DW_TAG_variable", name="sum", decl_line=1122, type=0x60),
            die(0xA0, 1, "DW_TAG_subprogram", name="error_locator", decl_line=455),
            die(0xB0, 1, "DW_TAG_subprogram", name="encrypt_core", decl_line=1092),
            die(0xC0, 1, "DW_TAG_subprogram", name="decode_validated", decl_line=564),
            die(0xD0, 1, "DW_TAG_subprogram", name="decrypt_core", decl_line=1163),
            die(0x100, 1, "DW_TAG_subprogram", name="native_decrypt", low_pc=0x3714, high_pc=0x21A4),
            die(0x110, 2, "DW_TAG_inlined_subroutine", abstract_origin=0xC0),
            die(0x120, 3, "DW_TAG_inlined_subroutine", abstract_origin=0xD0),
            die(0x130, 4, "DW_TAG_inlined_subroutine", abstract_origin=0xA0),
            die(0x140, 5, "DW_TAG_lexical_block", low_pc=0x4534, high_pc=0x1258),
            die(0x150, 6, "DW_TAG_variable", abstract_origin=0x70, location=0x17CD),
            die(0x160, 6, "DW_TAG_variable", abstract_origin=0x80, location=0x23D6),
            die(0x170, 1, "DW_TAG_subprogram", name="native_encrypt", low_pc=0x1988, high_pc=0x1D8C),
            die(0x180, 2, "DW_TAG_inlined_subroutine", abstract_origin=0xB0),
            die(0x190, 3, "DW_TAG_lexical_block", low_pc=0x2DA4, high_pc=0x420),
            die(0x1A0, 4, "DW_TAG_variable", abstract_origin=0x90, location="DW_OP_breg31 (sp): 3600"),
        ])
        functions.update({"error_locator": {"line": 455, "end_line": 536}, "encrypt_core": {"line": 1092, "end_line": 1161}})
        needed = [("error_locator", call("previous_locator", 532)), ("error_locator", call("updates", 534)), ("encrypt_core", call("sum", 1128))]
        instructions.append(instruction(0x4B2C, "sub", "x11, x29, #0xc4", "native_decrypt", source, 595))
        previous_addresses = [0x4B44, 0x4B48, 0x4B4C, 0x4B54, 0x4B5C] + [0x4B60 + index * 4 for index in range(28)]
        for index, address in enumerate(previous_addresses):
            instructions.append(instruction(address, "strb", f"wzr, [sp, #{3296 + index}]", "native_decrypt", source, 134))
        instructions.append(instruction(0x4B50, "orr", "w9, w9, w10", "native_decrypt", source, 595))
        instructions.append(instruction(0x4B58, "orr", "w8, w8, w9", "native_decrypt", source, 595))
        for index in range(33):
            line = 595 if index == 32 else 134
            instructions.append(instruction(0x4C54 + index * 4, "strb", f"wzr, [x11, #{68 + index}]", "native_decrypt", source, line))
        for base in (0x30A0, 0x31B4):
            instructions.extend([
                instruction(base - 8, "mov", "x9, xzr", "native_encrypt", source),
                instruction(base - 4, "add", "x10, sp, #0xe10", "native_encrypt", source),
                instruction(base, "strb", "wzr, [x10, x9]", "native_encrypt", source, 134),
                instruction(base + 4, "add", "x9, x9, #0x1", "native_encrypt", source, 133),
                instruction(base + 8, "cmp", "x9, #0x200", "native_encrypt", source, 133),
                instruction(base + 12, "b.ne", f"{base:x} <native_encrypt>", "native_encrypt", source, 133),
            ])
        locations.extend([
            "000017cd 00000000000047d4 0000000000004b48 (DW_OP_lit0; DW_OP_stack_value; DW_OP_piece: 1; DW_OP_breg31 (sp): 3296; DW_OP_plus_uconst: 1; DW_OP_piece: 32)",
            "000017de 0000000000004b48 0000000000004b4c (DW_OP_breg31 (sp): 3296; DW_OP_piece: 1; DW_OP_breg31 (sp): 3296; DW_OP_plus_uconst: 1; DW_OP_piece: 32)",
            "000017f0 0000000000004b4c 0000000000004d00 (DW_OP_breg31 (sp): 3296; DW_OP_piece: 33)",
            "00001809 <End of list>",
            "000023d6 00000000000049fc 0000000000004c58 (DW_OP_breg29 (x29): -128)",
            "000023df 0000000000004c58 0000000000004d00 (DW_OP_breg29 (x29): -128; DW_OP_piece: 16; DW_OP_breg29 (x29): -128; DW_OP_plus_uconst: 16; DW_OP_piece: 17)",
            "000023f1 <End of list>",
        ])
    instructions.sort(key=lambda item: (item.function, item.address))
    return {
        "disassembly": audit.Disassembly(instructions, {name: min(item.address for item in instructions if item.function == name) for name in {item.function for item in instructions}}, set(), "aarch64"),
        "functions": functions,
        "source_name": source,
        "needed": needed,
        "info": "\n".join(lines),
        "loc": "\n".join(locations),
    }


def proofs(fixture):
    return dwarf.build_proofs(fixture["disassembly"], fixture["functions"], fixture["source_name"], fixture["needed"], fixture["info"], fixture["loc"])


class DwarfStackCleanupTests(unittest.TestCase):
    def test_shared_null_and_normal_paths_and_piecewise_valid(self):
        fixture = debug_fixture("_bch_native")
        result = proofs(fixture)
        self.assertEqual(len(result), 4)
        for key, proof in result.items():
            self.assertEqual(proof["methods"][0]["kind"], "unrolled-stores")
            self.assertEqual(proof["shared_path"]["control_line"], 481)
            self.assertEqual(proof["shared_path"]["cleanup_block"], "0x24ac")
            self.assertTrue(proof["shared_path"]["normal_return_paths_reach_cleanup"])
        self.assertEqual(result[("native_decode_block", 482, "output")]["methods"][0]["covered_bytes"], 16)
        self.assertEqual(result[("native_decode_block", 483, "valid")]["methods"][0]["covered_bytes"], 4)
        self.assertEqual(result[("native_decode_block", 483, "valid")]["location"]["offsets"], [144, 148, 152, 156])

    def test_assert_noreturn_and_lookalike_symbol_are_distinguished(self):
        fixture = debug_fixture("_bch_native")
        instructions = fixture["disassembly"].instructions
        branch = next(item for item in instructions if item.address == 0x2400)
        branch.mnemonic = "cbnz"
        branch.operands = "x0, 2504 <native_decode_block+0x12c4>"
        position = instructions.index(branch)
        instructions.insert(position + 1, instruction(0x2404, "b", "24ac <native_decode_block+0x126c>", "native_decode_block", "_bch_native.c", 492))
        instructions.append(instruction(0x2504, "bl", "9f0 <__assert_fail@plt>", "native_decode_block", "_bch_native.c", 25))
        self.assertEqual(len(proofs(fixture)), 4)
        next(item for item in instructions if item.address == 0x2504).operands = "9f0 <__assert_fail_extra@plt>"
        self.assertFalse(proofs(fixture))

    def test_nested_same_name_variable_does_not_replace_required_local(self):
        fixture = debug_fixture("_bch_native")
        fixture["info"] += (
            die(0x130, 2, "DW_TAG_inlined_subroutine", name="decode_validated", decl_line=300)
            + die(0x140, 3, "DW_TAG_lexical_block", low_pc=0x1240, high_pc=0x1324)
            + die(0x150, 1, "DW_TAG_variable", name="valid", decl_line=356, type=0x30)
            + die(0x160, 4, "DW_TAG_variable", abstract_origin=0x150, location=0x1721)
        )
        fixture["loc"] += (
            "\n000005a9 <End of list>"
            "\n00001721 00000000000021f0 0000000000002564 (DW_OP_breg31 (sp): 156; DW_OP_piece: 1; DW_OP_breg31 (sp): 152; DW_OP_piece: 1; DW_OP_breg31 (sp): 148; DW_OP_piece: 1; DW_OP_breg31 (sp): 144; DW_OP_piece: 1)"
            "\n00001722 <End of list>"
        )
        self.assertEqual(len(proofs(fixture)), 4)

    def test_cleanup_floor_and_inline_owner_restrict_candidates(self):
        def add_loop(fixture, address, owner):
            source = fixture["source_name"]
            frames = [audit.InlineFrame("secure_zero", source, 63, f"{source}:63"), audit.InlineFrame(owner, source, 63, f"{source}:63")]
            if owner != "native_decode_block":
                frames.append(audit.InlineFrame("native_decode_block", source, 476, f"{source}:476"))
            fixture["disassembly"].instructions.extend([
                instruction(address - 8, "mov", "x9, xzr", "native_decode_block", source, 62, frames),
                instruction(address - 4, "add", "x10, sp, #0xe10", "native_decode_block", source, 62, frames),
                instruction(address, "strb", "wzr, [x10, x9]", "native_decode_block", source, 63, frames),
                instruction(address + 4, "add", "x9, x9, #0x1", "native_decode_block", source, 62, frames),
                instruction(address + 8, "cmp", "x9, #0x1ff", "native_decode_block", source, 62, frames),
                instruction(address + 12, "b.ne", f"{address:x} <native_decode_block>", "native_decode_block", source, 62, frames),
            ])
            fixture["disassembly"].instructions.sort(key=lambda item: (item.function, item.address))

        for case, address, owner, accepted in (
            ("before-floor", 0x230C, "native_decode_block", True),
            ("unrelated-inline", 0x2440, "decode_validated", True),
            ("after-floor", 0x2440, "native_decode_block", False),
        ):
            fixture = debug_fixture("_bch_native")
            add_loop(fixture, address, owner)
            with self.subTest(case=case):
                self.assertEqual(bool(proofs(fixture)), accepted)

    def test_missing_bytes_wrong_pointer_and_early_return_are_rejected(self):
        for case in ("missing-output-byte", "wrong-pointer", "early-return", "wrong-error-target", "nonzero-after-cleanup"):
            fixture = debug_fixture("_bch_native")
            instructions = fixture["disassembly"].instructions
            if case == "missing-output-byte":
                instructions.remove(next(item for item in instructions if item.address == 0x24E8))
            elif case == "wrong-pointer":
                next(item for item in instructions if item.address == 0x23E4).operands = "x0, sp, #0x5a1"
            elif case == "early-return":
                next(item for item in instructions if item.address == 0x23F4).mnemonic = "ret"
            elif case == "wrong-error-target":
                next(item for item in instructions if item.address == 0x23F0).operands = "x0, 1424 <native_decode_block+0x1e4>"
            else:
                next(item for item in instructions if item.address == 0x24FC).mnemonic = "strb"
                next(item for item in instructions if item.address == 0x24FC).operands = "w8, [sp, #144]"
            with self.subTest(case=case):
                result = proofs(fixture)
                if case == "nonzero-after-cleanup":
                    self.assertNotIn(("native_decode_block", 483, "valid"), result)
                else:
                    self.assertFalse(result)

    def test_wrong_size_location_and_source_are_rejected(self):
        fixture = debug_fixture("_bch_native")
        fixture["needed"][0][1]["length"] = "sizeof ( output ) + 1"
        self.assertNotIn(("native_decode_block", 482, "output"), proofs(fixture))
        fixture = debug_fixture("_bch_native")
        fixture["loc"] = fixture["loc"].replace("sp): 144;", "sp): 140;")
        self.assertNotIn(("native_decode_block", 483, "valid"), proofs(fixture))
        with self.assertRaises(ValueError):
            dwarf._parse_dies(fixture["info"], "other.c")

    def test_secure_zero_length_binds_sizeof_to_complete_machine_coverage(self):
        fixture = debug_fixture("_bch_native")
        fixture["needed"] = fixture["needed"][:1]
        result = proofs(fixture)
        proof = result[("native_decode_block", 482, "output")]
        self.assertEqual(proof["type_size"], 16)
        self.assertEqual(proof["cleanup_length"], {
            "source_sizeof": "sizeof(output)",
            "object_bytes": 16,
            "machine_covered_bytes": [16],
            "complete": True,
        })
        self.assertEqual(proof["methods"][0]["store_widths"], [1] * 16)
        for length in ("0", "1"):
            changed = copy.deepcopy(fixture)
            changed["needed"][0][1]["length"] = length
            with self.subTest(length=length):
                self.assertFalse(proofs(changed))

    def test_zero_one_and_partial_machine_coverage_are_rejected(self):
        for retained in (0, 1, 15):
            fixture = debug_fixture("_bch_native")
            fixture["needed"] = fixture["needed"][:1]
            instructions = fixture["disassembly"].instructions
            output_stores = [item for item in instructions if 0x24AC <= item.address <= 0x24E8]
            self.assertEqual(len(output_stores), 16)
            for item in output_stores[retained:]:
                instructions.remove(item)
            with self.subTest(retained=retained):
                self.assertFalse(proofs(fixture))

    def test_register_save_does_not_count_as_cleanup_bytes(self):
        fixture = debug_fixture("_bch_native")
        fixture["needed"] = fixture["needed"][:1]
        saved = next(item for item in fixture["disassembly"].instructions if item.address == 0x24AC)
        saved.mnemonic = "str"
        saved.operands = "x1, [sp, #1440]"
        self.assertFalse(proofs(fixture))

    def test_loclist_leading_zero_and_alias_cover_every_byte(self):
        result = proofs(debug_fixture("_pke_native"))
        self.assertEqual(len(result), 3)
        previous = result[("error_locator", 532, "previous_locator")]
        updates = result[("error_locator", 534, "updates")]
        self.assertEqual(previous["methods"][0]["covered_bytes"], 33)
        self.assertEqual(len(previous["store_addresses"]), 33)
        self.assertEqual(updates["location"], {"base": "x29", "offset": -128})
        self.assertEqual(len(updates["store_addresses"]), 33)

    def test_fixed_loop_proof_requires_exact_counter_pointer_and_scope(self):
        fixture = debug_fixture("_pke_native")
        fixture["needed"] = fixture["needed"][2:]
        result = proofs(fixture)
        proof = result[("encrypt_core", 1128, "sum")]
        self.assertEqual(proof["type_size"], 512)
        self.assertEqual(proof["cleanup_length"]["machine_covered_bytes"], [512, 512])
        self.assertEqual([method["iterations"] for method in proof["methods"]], [512, 512])
        self.assertEqual([method["counter_bits"] for method in proof["methods"]], [64, 64])
        for case, address, operands in (
            ("bound", 0x30A8, "x9, #0x1ff"),
            ("counter-width", 0x30A8, "w9, #0x200"),
            ("increment", 0x30A4, "x9, x9, #0x2"),
            ("pointer", 0x309C, "x10, sp, #0xe11"),
            ("initial-counter", 0x3098, "x9, #0x1"),
            ("backedge", 0x30AC, "30b0 <native_encrypt+0x1718>"),
        ):
            changed = copy.deepcopy(fixture)
            next(item for item in changed["disassembly"].instructions if item.address == address).operands = operands
            with self.subTest(case=case):
                self.assertFalse(proofs(changed))
        changed = copy.deepcopy(fixture)
        position = next(index for index, item in enumerate(changed["disassembly"].instructions) if item.address == 0x30A0)
        changed["disassembly"].instructions.insert(position + 1, instruction(0x30A1, "bl", "900 <memcpy@plt>", "native_encrypt", "_pke_native.c", 134))
        self.assertFalse(proofs(changed))

    def test_cleanup_rejects_missing_anchor_nonzero_write_and_bad_alias(self):
        for case in ("missing-anchor", "nonzero-overwrite", "unknown-write", "bad-alias", "missing-byte"):
            fixture = debug_fixture("_pke_native")
            fixture["needed"] = fixture["needed"][:2]
            instructions = fixture["disassembly"].instructions
            if case == "missing-anchor":
                for item in instructions:
                    if item.function == "native_decrypt":
                        item.line = 595
                        item.call_line = 595
                        item.frames = ()
            elif case == "nonzero-overwrite":
                instructions.append(instruction(0x4BCC, "strb", "w8, [sp, #3296]", "native_decrypt", "_pke_native.c", 134))
            elif case == "unknown-write":
                instructions.append(instruction(0x4BCC, "st3", "{v0.16b-v1.16b}, [x11]", "native_decrypt", "_pke_native.c", 134))
            elif case == "bad-alias":
                next(item for item in instructions if item.address == 0x4B2C).operands = "x11, x29, #0xc5"
            else:
                instructions.remove(next(item for item in instructions if item.address == 0x4BC4))
            with self.subTest(case=case):
                result = proofs(fixture)
                if case == "missing-anchor":
                    self.assertFalse(result)
                elif case == "bad-alias":
                    self.assertNotIn(("error_locator", 534, "updates"), result)
                else:
                    self.assertNotIn(("error_locator", 532, "previous_locator"), result)

    def test_ambiguous_variable_instances_are_rejected(self):
        fixture = debug_fixture("_pke_native")
        fixture["needed"] = fixture["needed"][:1]
        fixture["info"] += die(0x1B0, 6, "DW_TAG_variable", abstract_origin=0x70, location=0x17CD)
        self.assertFalse(proofs(fixture))

    def test_readelf_failure_keeps_failure_evidence(self):
        fixture = debug_fixture("_pke_native")
        with tempfile.TemporaryDirectory() as directory:
            binary = Path(directory) / "native.so"
            binary.write_bytes(b"fixture")
            metadata = {
                "target": {"platform": "linux-aarch64"},
                "compiler": {"family": "clang", "path": "/usr/bin/clang"},
                "binary": {"sha256": audit.sha256(binary.read_bytes())},
            }
            record = {"argv": ["readelf"], "cwd": directory, "returncode": 1, "stdout": b"", "stderr": b"failed"}
            with patch.object(dwarf.audit, "_objdump_tool", return_value=(Path("/usr/bin/objdump"), {})), patch.object(dwarf, "_readelf_tool", return_value=Path("/usr/bin/readelf")), patch.object(dwarf.audit, "_run_command", return_value=record):
                result, evidence = dwarf.collect(fixture["disassembly"], fixture["functions"], fixture["source_name"], fixture["needed"], metadata, binary, Path(directory))
            self.assertFalse(result)
            self.assertFalse(evidence["available"])
            self.assertEqual(evidence["error"]["type"], "RuntimeError")


if __name__ == "__main__":
    unittest.main()
