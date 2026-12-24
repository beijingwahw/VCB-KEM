import unittest

from vcb_kem import __version__
from vcb_kem.params import (
    CIPHERTEXT_SIZE,
    DK_SIZE,
    DOMAIN,
    DU,
    DV,
    EK_SIZE,
    ETA1,
    ETA2,
)


class ParameterContractTests(unittest.TestCase):
    def test_v04_parameter_contract(self):
        self.assertEqual((ETA1, ETA2, DU, DV), (1, 1, 11, 8))
        self.assertEqual(__version__, "0.4.0")
        self.assertEqual(DOMAIN, b"VCB-KEM-1024/v0.4")
        self.assertEqual(EK_SIZE, 129056)
        self.assertEqual(DK_SIZE, 258144)
        self.assertEqual(CIPHERTEXT_SIZE, 1576)


if __name__ == "__main__":
    unittest.main()
