"""Compile the conditional QROM proof from source and check reported dependencies."""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
LEAN = "4.24.0"
REV = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
QROM_THEOREMS = (
    "relabel_bijective", "dec_swap", "public_swap", "challenge_column", "outside_row",
    "oracle_agreement", "tagged_seed_mass", "Seeds.toHop", "blind_guess",
    "masked_guess", "Terminal.upper", "marked_mass",
    "certificate_rounding", "GoodCoins.toHop", "direct_ow", "MLWEHybrid.gap",
    "MLWEResourceProfile.hybrid_gap", "Hop.distance", "Hop.amplitude",
    "Hop.probability", "conditional_ind_cca",
    "conditional_ind_cca_512", "public_margin_10k", "pure_public_10k_64", "v5_honest_roundtrip",
    "v5_failure_subset", "v5_reject_branch", "v5_contract_lengths", "resource_adaptive_v5",
    "ResourceSchedule.capacity_le_10k", "resource_pure_public_10k_64",
    "early_count", "Early.loss", "adaptive_ind_cca_512", "public_adaptive_10k_64", "adaptive_ind_cca", "mask_fair", "Mask.fair", "Mask.toHop",
    "secret_ind_cca", "secret_adaptive", "both_routes", "Schedule.upper", "ten_thousand",
)
PKE_THEOREMS = (
    "pkeCReduceOnce_mod", "pkeCModAdd_matches_python", "pkeCModSub_matches_python",
    "pkeCModAdd_sound", "pkeCModSub_sound", "pkeAddCoeff_val",
    "pkeSubCoeff_val", "pkeMulCoeff_val", "pkeAddPoly_apply",
    "pkeCompress11_bound", "pkeCompress8_bound", "pkeDecompress11_bound",
    "pkeDecompress8_bound", "pkeButterfly_left", "pkeButterfly_right",
    "pkeInvButterfly_left", "pkeInvButterfly_right", "pkeNttPair_left",
    "pkeNttPair_right", "pkeUnpack12Raw_pack12", "pkePack12_bounds",
    "pkeBarrett_bounds", "pkeBarrett_divmod", "pkeBarrett_mul",
    "pkeCompress_sound", "pkeDot_accumulator", "pkeMaskSub_sound",
    "pkeEstimate32_sound", "pkeDiv32_sound", "pkeMask_ops",
    "pkeCMul_sound", "pkeBaseMul_sound", "pkeStep_sound",
    "pkeStep_frame", "pkeEveryPrefix", "pkeIndices",
    "pkeSchedule_length", "pkeTransform_sound", "pkeScale_inverse",
    "pkeDot_row", "pkeDot_prefix", "pkePack11_step",
    "pkeWritePair_sound", "pkeBuffer_refines", "pkeFeed_sound", "pkeDrain_sound",
    "pkeDigits_unique", "pkePack11_stream", "pkeUnpack11_stream", "pkePack11_roundtrip",
    "pkeSource_divmod", "pkeSource_add_sub",
)
NTT_THEOREMS = (
    "NTT.source_zetas", "NTT.inverse_tables", "NTT.square_tables", "NTT.observe",
    "NTT.layer_pair", "NTT.cancel_layer", "NTT.layer_shift",
    "NTT.roundtrip", "NTT.forward_shift", "NTT.base_machine",
    "NTT.rotate_index", "NTT.ntt_convolution", "NTT.stored_word",
    "NTT.buffer_convolution",
)
BCH_THEOREMS = (
    "BCH.source_round", "BCH.select_eq", "BCH.gf_prefix", "BCH.gf_eight",
    "BCH.alpha_mul", "BCH.cycle", "BCH.table_horner",
    "BCH.syndromes_eq", "BCH.prev_index", "BCH.scatter_prefix",
    "BCH.discrepancy_eq", "BCH.step_eq", "BCH.step_safe",
    "BCH.locator_safe", "BCH.locator_prefix", "BCH.root_prefix",
    "BCH.roots_eq", "BCH.correction_prefix", "BCH.encode_prefix_size",
    "BCH.decode_eq", "BCH.rejected_zero",
    "BCH.source_prefix", "BCH.source_product", "BCH.encoder_row", "BCH.accepted_checks",
)
BCH_MODULES = {
    "BCHField.lean": tuple("BCH.Radius." + t for t in "primitive X_pow divide_ok".split()),
    "BCHMoments.lean": tuple("BCH.Radius." + t for t in "moments root_bound moment_zeros root_card".split()),
    "BCHUpdate.lean": tuple("BCH.Radius." + t for t in "poly_adjust moment_adjust discrepancy_moment".split()),
    "BCHLocator.lean": tuple("BCH.Radius." + t for t in "next_cap preserve locator_inv exact_roots".split()),
    "BCHGenerator.lean": tuple("BCH.Radius." + t for t in "generator_zeros".split()),
    "BCHCode.lean": tuple("BCH.Radius." + t for t in "step_sum encoded_zero actual_input".split()),
    "BCHWord.lean": tuple("BCH.Radius." + t for t in "root_poly flags_spec count_spec detection".split()),
    "BCHRecovery.lean": tuple("BCH.Radius." + t for t in "corrected wire_weight residual_zero recover16 pack_bits recover_bytes".split()),
    "BCHMemory.lean": tuple("BCH.Radius.Memory." + t for t in "write_bit copy_ok loop_ok buffers restored fill_ok from_received".split()),
    "BCHSource.lean": tuple("BCH.Source." + t for t in "parse_iff lower extraction_sound scan_sound".split()),
}
PKE_EXTRA = {
    "PKECompiler.lean": tuple("Lift." + t for t in "emit_correct lower_correct exact_result".split()),
    "PKEWitness.lean": tuple("Lift." + t for t in "locate_sound validate_sound helpers".split()),
}
CMEMORY_EXTRA = {
    "CMemory.lean": tuple("CMemory." + t for t in "load_invalid load_store_same load_store_other frame_put store_ok copy_ok copy_frame loop_frame copy_id".split()),
}
INTERFACE_EXTRA = {
    "PKEInterface.lean": tuple("Interface." + t for t in "wrapper_encaps wrapper_decaps wrapper_roundtrip wrapper_failure_subset wrapper_reject byte_contract".split()),
    "XOFContract.lean": tuple("XOF." + t for t in "domains_distinct output_contract fixed_bridge_bound fixed_bridge_ind_cca".split()),
    "MLWENumeric.lean": tuple("MLWE." + t for t in "alphaWitness_nonneg joint_gap joint_margin public_margin_numeric public_adaptive_numeric".split()),
    "SideChannel.lean": tuple("SideChannel." + t for t in "record_counts total_records p_value_resolution semantic_outputs_ok sample_bounds holm_consistent status_is_diagnostic".split()),
}
QROM_EXTRA = {
    "QROMMean.lean": tuple("QGame.Joint." + t for t in "avg_perm avg_le_root avg_joint refresh avg_gap fair".split()),
    "QROMDraw.lean": tuple("QGame.Joint." + t for t in "plant_twice coins_twice cell_twice columns_twice rejection_twice joint_law".split()),
    "QROMOracle.lean": tuple("QGame.Joint." + t for t in "access_twice shape view_eq oracle_eq".split()),
    "QROMMass.lean": tuple("QGame.Joint." + t for t in "proj_mass tags tag_cost union_cost total_eq rejection_bound extract_budget extraction_law".split()),
    "QROMReduction.lean": tuple("QGame.Joint." + t for t in "ref_fair one_draw joint_gap marked_bound ind_cca hybrid_bound".split()),
    "QROMFailure.lean": tuple("QGame.Joint." + t for t in "exchange_twice charge_avg clean point_charge narrow_mass additive".split()),
    "QROMFamily.lean": tuple("QGame.Joint." + t for t in "word_count loss_rate family last_bound adaptive".split()),
}
MODULES = {
    "VCB.lean": QROM_THEOREMS, "PKE.lean": PKE_THEOREMS,
    "NTT.lean": NTT_THEOREMS, "BCH.lean": BCH_THEOREMS,
    **BCH_MODULES, **CMEMORY_EXTRA, **INTERFACE_EXTRA, **PKE_EXTRA,
    "QROMState.lean": tuple("QGame." + t for t in "triangle norm_mass iso split_norm unit_walk localized game_bound".split()),
    "QROMGame.lean": tuple("QGame." + t for t in "xor_twice decaps_eq decaps_sim real_sim planted_bound local_swap imperfect_bound".split()),
    **QROM_EXTRA,
    "V5Paths.lean": tuple("V5Paths." + t for t in "path_counts call_count timer_bounds sample_sums reference_matches".split()),
    "V5Composition.lean": (
        "Interface.selectBits_correct", "Interface.masked_equation", "Interface.constructed_roundtrip",
        "XOF.framed_injective", "XOF.domains_disjoint", "XOF.staged_distance", "XOF.staged_ind_cca",
        "QGame.Joint.chain", "QGame.Joint.transitions_bound",
        "QGame.Joint.uniform_specialization", "QGame.Joint.adaptive_staged",
    ),
    "V5Wire.lean": tuple("V5Wire." + t for t in "packed_length shift_first shift_second compression_refines".split()),
    "V5Experiment.lean": tuple("QGame.Joint.V5." + t for t in "dot_buffers valid_step reject_step masked_view ideal_eq xof_games".split()),
    "V5Hybrids.lean": tuple("QGame.Joint.V5." + t for t in "start_columns end_columns one_column honest_star atStar_budget uniform_bound cbd_bits key_sample_eq joint_sample_eq column_zero adjacent before_joint after_joint bound_game_zero challenge_first adaptive_fixed adaptive_seeded".split()),
    "V5Codec.lean": tuple("QGame.Joint.V5." + t for t in "store_eq runNTT_eq bufferedDot_eq readArray readTable_eq noisyDot_eq makeKeys_eq makeRows_eq recover_eq sealWire_eq".split()),
    "V5Concrete.lean": tuple("QGame.Joint.V5." + t for t in "stable_prefix build_eq private_eq api_coins api_view concrete_bound api_adaptive".split()),
    "V5Replay.lean": tuple("QGame.Joint.V5." + t for t in "observedBytes_eq".split()),
    "V5History.lean": tuple("QGame.Joint.V5." + t for t in "record_size record_same mean_gap hit_rate win_range until_hit coupled_prefix pre_coupling pre_bound".split()),
    "V5Dynamic.lean": tuple("QGame.Joint.V5." + t for t in "split12 offer_take scan_eq scan_cap triples_append accepted_extends enough_iff matrix_at stable_matrix aligned grow_eq grow_terminates grow_c_output".split()),
    "V5Refresh.lean": tuple("QGame.Joint.V5." + t for t in "work_mean only_coin path_change fresh_change trade_twice selected_row refresh_identity seed_refresh amp_bound path_energy lift_mean refreshed_upper".split()),
    "V5Universal.lean": tuple("QGame.Joint.V5." + t for t in "sample_coherent grow_later grow_unique common_round generated_prefix key_unique generated_exists universal_api grow_total".split()),
    "V5Rejection.lean": tuple("QGame.Joint.V5." + t for t in "uncons_mean candidate_mean uniform_step prefix_step rejection_law completion_exact conditional_poly".split()),
    "V5Seeded.lean": tuple("QGame.Joint.V5." + t for t in "label_law build_fixed realized_key realized_program label_success sampled_success stage_zero stage_change stage_joint last5_bound split_mean mass_step mass_zero reduced_mass seeded_bound".split()),
    "V5End.lean": tuple("QGame.Joint.V5." + t for t in "api_game dynamic_bound productive_bound".split()),
    "V5Keccak.lean": tuple("Keccak." + t for t in "bits_ext rot_bit rotate_injective theta_at theta_parity twice trivial_relation theta_injective rhoPi_injective chi_bits chi_injective iota_injective save_eq round_injective grid_freeze step_eq steps_eq rounds_injective permute_injective returns".split()),
    "V5Sponge.lean": tuple("Keccak." + t for t in "byte_shift short_block squeeze_eq output_eq output_length output_take padding_zero zero_bytes".split()),
    "V5Termination.lean": tuple("QGame.Joint.V5." + t for t in "coherent_shake aligned_return good_mono pair_growth unbounded_accepted matrix_frame_size all_seeds matrix_total".split()),
    "V5Fixed.lean": tuple("QGame.Joint.V5." + t for t in "success key_success least_success same_key fixed_program fixed_api fixed_bound".split()),
    "V5Cursor.lean": tuple("Keccak." + t for t in "drain_short drain_append updates finalized next_correct read_correct requests_eq incremental_eq".split()) + (
        "QGame.Joint.V5.matrix_chunks",),
    "V5CLanes.lean": tuple("Keccak.C." + t for t in "address start_view safe_turn turn_eq put_eq split_run theta_exec rho_exec chi_exec iota_exec instruction_count cRound_eq resume_round cRounds_eq machine_eq machine_returns".split()),
    "V5CBlock.lean": tuple("Keccak.C." + t for t in "octet_sum shifted little_cons mix_run mix_lane addresses lane_prefix zero_load cInject_eq freeze_grid permGrid_eq cFull_eq cDrain_eq cFinal_eq cByte_eq read_bounds cNext_eq cRead_eq cRequests_eq cIncremental_eq stream_eq".split()),
    "V5ScanLoop.lean": tuple("QGame.Joint.V5.Loop." + t for t in "push_take next_values before complete store16_eq begin_eq c_step c_prefix".split()),
    "V5PythonLoop.lean": tuple("QGame.Joint.V5.Loop." + t for t in "byte_get python_read double_size python_refill python_prefix first_exists stopped earlier".split()),
    "V5LoopGame.lean": tuple("QGame.Joint.V5.Loop." + t for t in "frame frame_short count_first readback row_eq refill_exists loops_agree matrix_agree enough_prefix matrix_prefix matrix_grow cHash_eq xof_eq keys_eq programs_eq loop_bound".split()),
    "V5Uniform.lean": tuple("QGame.Joint.V5.Loop." + t for t in "period_bound aligned_triple accepted_by_period sufficient_limit key_limit firstRound_le count_le refills_le uniform_bound".split()),
    "V5Packed.lean": tuple("QGame.Joint.V5.Loop." + t for t in "packed_next packed_read packed_step packed_prefix".split()),
    "V5Adaptive.lean": tuple("QGame.Joint.V5.Loop." + t for t in "prior_bound decoded clean_coupled prefix_point prefix_additive table_cost_le excess_le mass_excess ideal_pre_bound prefix_sampled joint_gap_le adaptive_bound combined_bound".split()),
    "V5ConcreteClosure.lean": tuple("QGame.Joint.V5.Loop." + t for t in "program_reply program_view program_win wire_install program_install concrete_functional_closure program_game programs_bound".split()),
    "V5Binary.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "exact_read wrong_length series_write series_width bytes_succ nat_cons uint_mod read_write_nat write_read_nat nat_fits octets_exact pair_consume pair_exact indexed_push batch_eq columns_write columns_width columns_read".split()),
    "V5ByteAPI.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "field_widths read_put public_layout private_layout hash_layout checked_iff checked_layout expand_eq compare_bytes send_api selected installed_api receive_api receive_native all_inputs loaded_key compact_api cache_matrix".split()),
    "V5ByteGame.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "full_octets seed_bijection message_bijection transmit_eq challenge_ok reply_ok challenge_total reply_total oracle_eq get_success play_eq reindex insert_tapes byte_game_eq byte_bound".split()),
    "V5RowFailure.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "fresh_row average_rows cap_product average_cap table_exact row_bound".split()),
    "V5Validation.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "at_list widen_nat words_exact both_fit mark_zero loads_iff sticky run_add fetch_move run_move mem_drop valid_add pair_shape drop_read prod_shape via_shape series_shape buffered_shape native_shape valid_columns read_extent checked_extent index_bounds".split()),
    "V5KeyMemory.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "series_prefix pair_position pair_values unpack_value load_table native_read validated_loads".split()),
    "V5Accumulator.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "register12 pop_first pop_second walk_step walk_short walk_state py_valid walk_entry collect_eq collect_start table_indices c_decision independent_reads python_read".split()),
    "V5Slices.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "read_slice reader_eq vector_read public_read private_fields byte_cache private_read send_via receive_via seed_via decoder_equivalence".split()),
    "V5DecodedGame.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in (
        "challenge_same reply_same decoded_total decoded_play decoded_game decoded_bound "
        "column_budget prefix_budget query_budget decoded_margin decoded_conditional64"
    ).split()),
    "V5KeySource.lean": tuple("QGame.Joint.V5.Loop.Binary." + t for t in "recognized_part extract_reader_sound".split()),
    "V5AMD64.lean": tuple("QGame.Joint.V5.Loop.Binary.AMD64." + t for t in (
        "decode_image low_write zx_or seta_eq shifted masked flag_equiv one_step finish "
        "loop_all full_scan access_exact addresses window region binary_flag returned reader_equivalence"
    ).split()),
    "V5Kernels.lean": tuple("Kernels." + t for t in (
        "exact_image gcc_fix clang_fix msvc_fix negative_multiplier diff_order clang_difference "
        "msvc_reduce gcc_ntt clang_ntt msvc_ntt half_zx product_zx butterfly_spec "
        "gcc_select clang_select msvc_select mask_low mask_high mask_sar double_byte "
        "counter round gf_prefix bch_product ntt_result ntt_bytes"
    ).split()),
}
THEOREMS = tuple(t for group in MODULES.values() for t in group)
INCLUDED_SOURCES = ("_pke_native.c", "_bch_native.c", "bch.py", "params.py",
                    "pke.py", "codec.py", "pure_public_v5.py")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def dependencies(transcript, expected=THEOREMS):
    pattern = re.compile(
        r"^'VCB\.([\w.]+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)$",
        re.MULTILINE,
    )
    transcript = transcript.replace("\r\n", "\n")
    if pattern.sub("", transcript).strip():
        raise ValueError("unexpected output in Lean axiom report")
    matches = pattern.findall(transcript)
    if [name for name, _ in matches] != list(expected):
        raise ValueError("missing, duplicate or unexpected theorem in Lean output")
    result = {}
    for name, raw in matches:
        used = {item.strip() for item in raw.split(",")} if raw else set()
        if not used <= STANDARD:
            raise ValueError(f"unexpected axioms in {name}: {used - STANDARD}")
        result["VCB." + name] = sorted(used)
    return result


def verify(mathlib=None):
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["LAKE_NO_CACHE"] = "1"
    if "LOCALAPPDATA" in env:
        local = Path(env["LOCALAPPDATA"]) / "vcb-kem/proof-tools-v1"
        binaries = local / f"lean-{LEAN}-windows/bin"
        if (binaries / "lake.exe").is_file():
            env["PATH"] = str(binaries) + os.pathsep + env["PATH"]
            if mathlib is None and (local / "mathlib4").is_dir():
                mathlib = local / "mathlib4"
    checkout = (mathlib or FORMAL / ".lake/packages/mathlib").resolve()
    if not (checkout / "lakefile.lean").is_file():
        raise FileNotFoundError("prepare mathlib as in docs/qrom.md or pass --mathlib DIR")

    def run(cwd, *args):
        # Use an explicit executable on Windows, where PATH from env can be ignored.
        exe = shutil.which(args[0], path=env["PATH"])
        if exe is None:
            raise FileNotFoundError(f"{args[0]} is required, see docs/qrom.md")
        process = subprocess.run([exe, *args[1:]], cwd=cwd, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        if process.returncode:
            raise RuntimeError(process.stdout)
        return process.stdout.strip()

    if run(checkout, "git", "rev-parse", "HEAD") != REV:
        raise ValueError("unexpected mathlib revision")
    if run(checkout, "git", "status", "--porcelain", "--untracked-files=no"):
        raise ValueError("tracked mathlib sources have local changes")
    if (FORMAL / "lean-toolchain").read_text().strip() != f"leanprover/lean4:v{LEAN}":
        raise ValueError("unexpected Lean toolchain")
    if f'rev = "{REV}"' not in (FORMAL / "lakefile.toml").read_text():
        raise ValueError("unexpected mathlib pin")
    cwd = checkout if mathlib else FORMAL
    lean = ("lake", "env", "lean")
    version = run(cwd, *lean, "--version")
    if f"version {LEAN}," not in version:
        raise ValueError(f"unexpected Lean version: {version}")
    paths = [FORMAL / f for f in (*MODULES, "lakefile.toml", "lean-toolchain")]

    paths.extend(ROOT / "src/vcb_kem" / f for f in INCLUDED_SOURCES)

    def digests():
        return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}

    if __name__ == "__main__" and not __package__:
        sys.path[:0] = [str(ROOT), str(ROOT / "src")]
    from analysis import loop_lift, pke_lift, side_channel_contract, v5_path_contract, v5_game_contract
    before = digests()
    implementation = v5_game_contract.bindings()
    timing = side_channel_contract.checked_digest(replay=True)
    v5_paths = v5_path_contract.checked_digest(replay=True)
    extracted = {**pke_lift.verify(), **loop_lift.verify()}
    checked = {}
    # Rebuild imported proofs in dependency order in an isolated directory.
    settings = json.loads(run(cwd, "lake", "env", sys.executable, "-c",
        "import json,os,shutil;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"))
    compiler, libs = settings
    with tempfile.TemporaryDirectory(prefix="vcb-lean-") as tmp:
        env["LEAN_PATH"] = tmp + os.pathsep + libs
        def compile_module(name):
            expected = MODULES[name]
            options = ["-o", str(Path(tmp) / Path(name).with_suffix(".olean"))]
            output = run(FORMAL, compiler, "-DwarningAsError=true", *options, str(FORMAL / name))
            try:
                return dependencies(output, expected)
            except ValueError as exc:
                raise ValueError(f"{name}: {exc}") from exc

        # Keep each module behind its imports. Independent modules can
        # run concurrently while the audit transcript retains source order.
        pending = {}
        for name in MODULES:
            imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)", (FORMAL / name).read_text(encoding="utf8"), re.M)
            pending[name] = {unit + ".lean" for unit in imports if unit + ".lean" in MODULES}
        done, running = {}, {}
        with ThreadPoolExecutor(max_workers=2) as pool:
            while pending or running:
                for name in list(pending):
                    if len(running) == 2:
                        break
                    if pending[name] <= done.keys():
                        running[pool.submit(compile_module, name)] = name
                        del pending[name]
                if not running:
                    raise ValueError("cycle in Lean module imports")
                for job in wait(running, return_when=FIRST_COMPLETED).done:
                    done[running.pop(job)] = job.result()
        for name in MODULES:
            checked.update(done[name])
        game = v5_game_contract.replay(Path(tmp), run, compiler)
    if implementation != game["sources"]:
        raise ValueError("v0.5 implementation changed during proof")
    if before != digests() or {**pke_lift.verify(), **loop_lift.verify()} != extracted:
        raise ValueError("proof files changed during replay")
    if timing != side_channel_contract.checked_digest():
        raise ValueError("timing evidence changed during replay")
    if v5_paths != v5_path_contract.checked_digest():
        raise ValueError("v0.5 path evidence changed during replay")
    return {
        "scope": "Conditional public-key v0.4, pure-public v0.5 and independent-PSK theorems. Finite joint random-table law, reference query-quality bounds, imperfect-decapsulation IND-CCA and adaptive composition, scheduled NTT convolution, BCH radius 16, restricted GF and generic stack extraction, byte-addressed object-provenance memory, typed concrete-PKE wrapper binding, fixed-XOF distance bridge, and numeric MLWE margin arithmetic. Concrete SHA3-256/SHAKE256 sponge, all matrix seeds terminate by permutation recurrence, first successful round and fixed game. Typed Keccak store interpreter, all-seed C and Python loop models and checked grid replay on four public matrix seeds. Per-draw masked program semantics with an adaptive classical prefix, two-sided key codecs, compact byte execution and an exact conditional ideal failure product. No hardness estimate, practical time bound, compiler or whole-program equivalence.",
        "lean": version, "mathlib_git": REV,
        "formal_sha256": {k: v for k, v in before.items() if k not in INCLUDED_SOURCES},
        "included_sha256": {k: before[k] for k in INCLUDED_SOURCES},
        "checked_axioms": checked, "source_extraction": extracted,
        "timing_contract_sha256": timing,
        "v5_path_contract_sha256": v5_paths,
        "v5_game_replay": game,
        "v5_scope": "84 column transitions, joint 88-row transition, terminal measurement bound, three SHAKE steps and separate SHA3 coins in the concrete game. Typed seed-table law, measured coin-row replacement, transcript coupling, coherent dynamic sampling and a finite implementation replay. The second route charges each planted table once, retains the prefix during oracle replacements and uses the positive part of the endpoint difference. The 96- and 32-byte uniform input game has the same bound, including a conditional exact product for the ideal failure cost. The joint fixed-function gap, residual MLWE term and ideal decryption errors remain unquantified.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="existing pinned mathlib checkout with built dependencies")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify(args.mathlib)
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
        print(f"Lean checked {len(THEOREMS)} declarations. " + ", ".join(
            f"{name} {len(items)}" for name, items in MODULES.items()))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
