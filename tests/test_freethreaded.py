import os
from pathlib import Path
import subprocess
import sys
import unittest

from vcb_kem import _native


COLD_PROCESS = r'''
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from vcb_kem import bch, kem, pke
from vcb_kem.randomness import hash_h

assert not sys._is_gil_enabled()
workers = 8
load_barrier = threading.Barrier(workers)

def load_modules():
    load_barrier.wait()
    return bch._native_module(), pke._native_module()

with ThreadPoolExecutor(max_workers=workers) as pool:
    loaded = list(pool.map(lambda _: load_modules(), range(workers)))
first_modules = loaded[0]
assert all(modules == first_modules for modules in loaded)
assert not sys._is_gil_enabled()

d = bytes(range(32))
z = bytes(range(32, 64))
message = bytes(reversed(range(32)))
ek, dk = kem.keygen_deterministic(d, z)
ciphertext, shared = kem.encaps_deterministic(ek, message)
tampered = bytearray(ciphertext)
tampered[0] ^= 1
tampered = bytes(tampered)
expected = (
    bch.encode_block(bytes(16)),
    bch.syndromes(bytes(255)),
    message,
    shared,
    kem.decaps(dk, tampered),
    pke.derive_coins(hash_h(b"ek", ek), message),
    pke.finish(message, tampered, z, 0),
)
operation_barrier = threading.Barrier(workers)

def operate(_):
    operation_barrier.wait()
    return (
        bch.encode_block(bytes(16)),
        bch.syndromes(bytes(255)),
        pke.decrypt(dk[:kem.SECRET_BYTES], ciphertext),
        kem.decaps(dk, ciphertext),
        kem.decaps(dk, tampered),
        pke.derive_coins(hash_h(b"ek", ek), message),
        pke.finish(message, tampered, z, 0),
    )

with ThreadPoolExecutor(max_workers=workers) as pool:
    results = list(pool.map(operate, range(workers)))
assert all(result == expected for result in results)
assert not sys._is_gil_enabled()
print("free-threaded cold-load and shared-input concurrency passed")
'''


class FreeThreadedIntegrationTests(unittest.TestCase):
    @unittest.skipUnless(
        _native.runtime_target()["gil_disabled"],
        "requires a real free-threaded CPython runtime",
    )
    def test_cold_load_and_shared_inputs_without_gil_reenable(self):
        environment = os.environ.copy()
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        completed = subprocess.run(
            [sys.executable, "-c", COLD_PROCESS],
            cwd=Path(__file__).resolve().parent.parent,
            env=environment,
            capture_output=True,
            text=True,
            timeout=120,
        )
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        self.assertIn("cold-load and shared-input concurrency passed", completed.stdout)


if __name__ == "__main__":
    unittest.main()
