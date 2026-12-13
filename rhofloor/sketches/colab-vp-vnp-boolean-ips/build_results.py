#!/usr/bin/env python3
"""Merge exp1, exp2, exp3 outputs into a single compact results.json (< 500 KB)."""
import json
import os
import subprocess
import sys


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    for script in (
        "exp1_hc_vs_perm_char2_and_gadgets.py",
        "exp2_disappearing_ink_and_roabp_ips.py",
        "exp3_semaev_secp_smart_loophole.py",
    ):
        subprocess.run([sys.executable, os.path.join(here, script)], check=True, env=env)

    merged = {"wave": "38B", "sketch": 57}
    for key, fname in (
        ("exp1", "exp1_results.json"),
        ("exp2", "exp2_results.json"),
        ("exp3", "exp3_results.json"),
    ):
        path = os.path.join(here, fname)
        with open(path) as f:
            merged[key] = json.load(f)
        os.remove(path)

    out_path = os.path.join(here, "results.json")
    with open(out_path, "w") as f:
        json.dump(merged, f, indent=2)
    size = os.path.getsize(out_path)
    print(f"Wrote compact results.json: {size} bytes (< 500000: {size < 500000})")
    assert size < 500000


if __name__ == "__main__":
    main()
