#!/usr/bin/env python3
r"""
Wave 40A / Sketch 62 — Bundle compact zero-float results.json (< 500 KB) from exp1..exp3 outputs.
"""

from __future__ import annotations

import json
import os
from typing import Any


def assert_no_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Float detected at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{i}]")


def main() -> None:
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "exp1_out.json")) as f:
        e1 = json.load(f)
    with open(os.path.join(here, "exp2_out.json")) as f:
        e2 = json.load(f)
    with open(os.path.join(here, "exp3_out.json")) as f:
        e3 = json.load(f)

    bundle = {
        "wave": "40A",
        "sketch": 62,
        "headline": "MC(Mul_n) >= 2n + (2/sqrt(3))*sqrt(n) - O(1), Sharp Hankel Subspace dim V <= r, & Non-Bilinear deg<=2 >= 2.19169*n",
        "track1_codim_t_and_box_theorems": e1,
        "track2_sharp_hankel_subspace_and_mrd": e2,
        "track3_sqrt_thresholds_and_deg2_coding": e3,
    }
    assert_no_floats(bundle)

    out_path = os.path.join(here, "results.json")
    raw = json.dumps(bundle, indent=2)
    with open(out_path, "w") as f:
        f.write(raw)
    size = os.path.getsize(out_path)
    assert size < 500_000, f"results.json too large: {size} bytes"
    print(f"[BUNDLED] {out_path}: {size:,d} bytes ({size / 1024:.1f} KB < 500 KB) | ZERO FLOATS VERIFIED!")


if __name__ == "__main__":
    main()
