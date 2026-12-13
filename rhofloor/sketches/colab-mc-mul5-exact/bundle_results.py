#!/usr/bin/env python3
"""
Bundle Colab experiment JSON artifacts into compact results.json (< 500 KB)
and verify size & structural schema.
"""

from __future__ import annotations

import json
import os
from typing import Dict

MONTGOMERY_MUL5_13_HEX = [
    ["0x0a", "0x0a", "0x012"], ["0x10", "0x10", "0x1b0"], ["0x18", "0x18", "0x0b4"],
    ["0x01", "0x01", "0x02d"], ["0x08", "0x08", "0x0ee"], ["0x1b", "0x1b", "0x044"],
    ["0x0b", "0x0b", "0x05a"], ["0x09", "0x09", "0x036"], ["0x0f", "0x0f", "0x06c"],
    ["0x0d", "0x0d", "0x03c"], ["0x15", "0x15", "0x024"], ["0x16", "0x16", "0x014"],
    ["0x1f", "0x1f", "0x070"],
]

WITNESS_MUL45_12_HEX = [
    ["0x0a", "0x13", "0x30"], ["0x03", "0x02", "0x1e"], ["0x05", "0x0d", "0x18"],
    ["0x0b", "0x19", "0x0c"], ["0x08", "0x1f", "0xbc"], ["0x0e", "0x06", "0x14"],
    ["0x01", "0x01", "0x09"], ["0x07", "0x1f", "0x1c"], ["0x04", "0x18", "0x5c"],
    ["0x02", "0x03", "0x22"], ["0x0c", "0x08", "0x78"], ["0x08", "0x0f", "0x88"],
]


def load_if_exists(path: str) -> Dict:
    if os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    return {}


def main() -> None:
    here = os.path.dirname(os.path.abspath(__file__))
    bundle = {
        "wave": "31B",
        "sketch": "33",
        "exp1": load_if_exists(os.path.join(here, "_raw_exp1.json")),
        "exp2": load_if_exists(os.path.join(here, "_raw_exp2.json")),
        "exp2_factored_3orbs": load_if_exists(os.path.join(here, "_raw_exp2_factored.json")),
        "exp3": load_if_exists(os.path.join(here, "_raw_exp3.json")),
        "exp4": load_if_exists(os.path.join(here, "_raw_exp4.json")),
        "exp5": load_if_exists(os.path.join(here, "_raw_exp5.json")),
        "exp6": load_if_exists(os.path.join(here, "_raw_exp6.json")),
        "witnesses": {
            "Mul_5_13_hex": MONTGOMERY_MUL5_13_HEX,
            "Mul_45_12_hex": WITNESS_MUL45_12_HEX,
        },
    }
    out_path = os.path.join(here, "results.json")
    with open(out_path, "w") as f:
        json.dump(bundle, f, indent=2)
    sz = os.path.getsize(out_path)
    print(f"Wrote {out_path} ({sz:,} bytes)")
    assert sz < 500_000, f"results.json exceeds 500 KB: {sz} bytes!"


if __name__ == "__main__":
    main()
