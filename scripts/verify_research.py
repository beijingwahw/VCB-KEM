"""Run focused v0.4 correctness, QROM and FIPS 203 tests after build_native.py.

This entry point neither replaces unittest discovery nor creates release evidence.
"""

import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = (
    "test_params", "test_codec", "test_modulation", "test_ring", "test_randomness",
    "test_bch", "test_kem", "test_compact", "test_correctness", "test_ind_cca_bound",
    "test_qrom", "test_psk", "test_pure_public_v5", "test_implementation_contract",
    "test_mlwe_reduction", "test_pke_core_contract", "test_xof_contract",
    "test_mlwe_bound_certificate",
    "test_pke_qrom_interface",
    "test_side_channel_contract", "test_v5_paths", "test_v5_games", "test_v5_dynamic", "test_v5_sponge", "test_v5_c_ops",
    "test_v5_binary", "test_mlkem_ref", "test_fips203",
)
PKE_DIFFERENTIAL = (
    "test_keygen_matches_independent_python_reference",
    "test_encrypt_and_decrypt_match_python_reference",
    "test_multiple_messages_match_reference",
    "test_message_and_coin_boundaries_match_python_reference",
    "test_coefficient_and_ciphertext_boundaries_match_python_reference",
    "test_deterministic_random_inputs_match_python_reference",
    "test_decrypt_prefix_matches_full_ntt_at_accumulator_boundaries",
)


def main():
    environment = os.environ.copy()
    environment["PYTHONPATH"] = os.pathsep.join((str(ROOT / "src"), str(ROOT)))
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["PYTHONNOUSERSITE"] = "1"

    def run(*args):
        subprocess.run([sys.executable, *args], env=environment, cwd=ROOT, check=True)

    run("analysis/correctness.py", "--verify", "analysis/results/correctness-v04.json")
    run("-c", "from vcb_kem.cli import self_test; self_test()")
    run("-m", "unittest", *(f"tests.{name}" for name in MODULES),
        *(f"tests.test_pke_native.PKENativeTests.{name}" for name in PKE_DIFFERENTIAL))
    print("Research correctness suite passed. Full release checks were not run.")


if __name__ == "__main__":
    main()
