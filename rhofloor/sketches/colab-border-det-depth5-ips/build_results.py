#!/usr/bin/env python3
"""
Build compact results.json (< 500 KB) for Wave 40B (Sketch 63).
"""

import json
import os

import exp1_border_det_108_audit as exp1
import exp2_depth5_135_audit as exp2
import exp3_ips_transfer_and_targets as exp3


def main():
    out = {
        "wave": "40B",
        "sketch": 63,
        "exp1_border_det_108": exp1.run_all(),
        "exp2_depth5_135": exp2.run_all(),
        "exp3_ips_and_targets": exp3.run_all(),
    }
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "results.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    size = os.path.getsize(path)
    print(f"Wrote {path} ({size} bytes)")
    assert size < 500_000, f"results.json too large: {size}"


if __name__ == "__main__":
    main()
