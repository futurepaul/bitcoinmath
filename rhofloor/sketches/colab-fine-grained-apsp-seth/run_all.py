"""
Wave 43C (Sketch 72) — Master Experiment Runner:
Executes exp1, exp2, exp3 deterministically and writes compact `results.json` (< 500 KB).
"""

from __future__ import annotations

import json
import os
from pathlib import Path

from exp1_monotone_tropical_vs_strassen import run_exp1
from exp2_vww10_apsp_subcubic_web import run_exp2
from exp3_seth_ov_diameter import run_exp3


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    results = {
        "wave": "Wave 43C (Sketch 72)",
        "lean_module": "RhoFloor.FineGrainedApspSethAndTropicalFloor",
        "exp1": run_exp1(seed=4301),
        "exp2": run_exp2(seed=4302),
        "exp3": run_exp3(seed=4303),
    }
    out_path = out_dir / "results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    size_bytes = os.path.getsize(out_path)
    print(f"Wrote {out_path} ({size_bytes} bytes)")
    assert size_bytes < 500_000, f"results.json exceeds 500 KB cap: {size_bytes}"


if __name__ == "__main__":
    main()
