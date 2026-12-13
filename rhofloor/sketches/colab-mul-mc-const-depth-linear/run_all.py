#!/usr/bin/env python3
"""
Wave 42A (Sketch 66) — Driver script:
Runs Experiment 1 (Track 1 coding & small-n exact bounds) and Experiment 2 (Track 2 constant-depth
recursion, unrestricted size-depth tradeoff, and honest deg <= 3 unbounded-depth witnesses),
checks zero-float discipline, and writes compact `results.json` (< 500 KB).
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import exp1_coding_and_small_n as exp1
import exp2_const_depth_recursion_and_deg3 as exp2


def assert_no_floats(obj, path="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Float found at {path}: {obj!r}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{idx}]")


def main():
    res1 = exp1.run_exp1()
    res2 = exp2.run_exp2()
    combined = {
        "wave": "42A",
        "sketch": 66,
        "module": "RhoFloor.MulMCBoundedDepthLinearFloor",
        "exp1_coding_and_small_n": res1,
        "exp2_const_depth_and_deg3": res2,
    }
    assert_no_floats(combined)
    out_path = os.path.join(HERE, "results.json")
    payload = json.dumps(combined, indent=2, sort_keys=False) + "\n"
    size_bytes = len(payload.encode("utf-8"))
    assert size_bytes < 500_000, f"results.json too large: {size_bytes} bytes"
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(payload)
    print(f"Wrote {out_path} ({size_bytes} bytes, zero floats).")


if __name__ == "__main__":
    main()
