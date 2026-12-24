from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from analysis import benchmark


class HistoricalBenchmarkTests(unittest.TestCase):
    def test_current_native_sources_cannot_overwrite_historical_v02_results(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "benchmark.json"
            with (
                patch.object(sys, "argv", ["benchmark", "--output", str(output)]),
                patch.object(benchmark, "measure_scheme") as measure,
            ):
                with self.assertRaisesRegex(RuntimeError, "baseline source mismatch"):
                    benchmark.main()
            measure.assert_not_called()
            self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
