"""Install the byte-exact pinned FIPS 203 examples without changing historical vectors."""

import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
VECTORS = ROOT / "tests/vectors"
REVISION = "3adf0837732eab0f801b387692b2db2166687208"
BASE = f"https://raw.githubusercontent.com/usnistgov/ACVP-Server/{REVISION}/gen-val/json-files"
PINS = {
    "keyGen-prompt": "41fba17a98bd1f1964b0aadc5ea0c719a25c2a147a953a8671e55a5008363fec",
    "keyGen-expectedResults": "f88e02c023e01202529f4701fcfd81426ba6a074c0d2a64df044fbadf01e170f",
    "encapDecap-prompt": "ace9bd00814c71c9b1043438533c28c81f57b880d795ff1ab0d0b5a5edc2f29d",
    "encapDecap-expectedResults": "47709884b4d8b462f5fa7de8b5f88a06b9a774e223c55f32c004351c65fcf122",
}


def checked(name, raw):
    if hashlib.sha256(raw).hexdigest() != PINS[name]:
        raise ValueError(f"FIPS 203 input digest mismatch: {name}")
    return json.loads(raw)


def load(name):
    return checked(name, (VECTORS / f"fips203-{name}.json").read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="read pinned GitHub URLs instead of .cache")
    args = parser.parse_args()
    documents = {}
    for name in PINS:
        mode, kind = name.split("-")
        relative = f"ML-KEM-{mode}-FIPS203/{kind}.json"
        if args.download:
            with urlopen(f"{BASE}/{relative}", timeout=30) as stream:
                raw = stream.read()
        else:
            raw = (ROOT / ".cache" / relative).read_bytes()
        checked(name, raw)
        documents[name] = raw
    VECTORS.mkdir(parents=True, exist_ok=True)
    for name, raw in documents.items():
        target = VECTORS / f"fips203-{name}.json"
        target.write_bytes(raw)
        print(target.relative_to(ROOT))


if __name__ == "__main__":
    main()
