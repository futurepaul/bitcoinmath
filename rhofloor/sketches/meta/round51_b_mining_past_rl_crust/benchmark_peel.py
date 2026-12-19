"""Deterministic Lane N workloads. Run with taskset -c 3 python3 -B benchmark_peel.py."""
import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
from random import Random
import runpy
from statistics import median
from time import perf_counter

import peel
import windows


def probe(round_id):
    root = Path(__file__).resolve().parents[2] / "blueprints"
    path, = root.glob(f"seam_{round_id}*/probe_seam{round_id}.py")
    return runpy.run_path(str(path))


def paths(per_size=64):
    """Four two-step paths, then eight corner steps as in 60N.

    The first four targets cover all guard names. Every transition replaces
    one signed name by a fresh one. This generates projected diagnostic
    families only. No assertion of saturation or proof realizability.
    """
    rng = Random(61)
    for n in (7, 8, 9):
        for _ in range(per_size):
            root = (1, 2, 3)
            words = [(-1, -2, -3)]
            blocks = []
            for j in range(4):
                src = root
                for step in range(2):
                    outside = [i for i in range(1, n-2) if i not in map(abs, src)]
                    new = rng.choice(outside) if step else outside[j % len(outside)]
                    target = list(src)
                    k = rng.randrange(3)
                    target[k] = rng.choice((new, -new))
                    words.append((src[k],) + tuple(-x for x in target))
                    src = tuple(target)
                blocks.append(src)
            for a, b, c in product(*[(i, -i) for i in range(n-2, n+1)]):
                block = blocks[2*int(a*b < 0)+int(a*c < 0)]
                words.extend((u, a, b, c) for u in block)
            yield list(dict.fromkeys(words))


def screen(engine, b, reorder, per_size):
    data = dict(mode="scan", candidates=list(paths(per_size)), oracle="ternary_quat",
                b=b, engine=engine, reorder=reorder)
    return peel.card(json.loads(json.dumps(data)))


def replay(ref, engine, b, proof=False):
    """Include generation, mask preparation and complete trace serialization."""
    steps, words = ref["instance"]()
    if proof:
        ref["check_proof"](steps, words)
    if engine == "60N":
        traces = (ref["trace"](words, seed, b) for seed in ref["signed"](2))
    else:
        solver = windows.Packed(windows.family(words), words, "ternary_quat", b, engine)
        traces = (solver.trace(seed) for seed in ref["signed"](2))
    return json.dumps([windows.transcript(t) for t in traces], separators=(",", ":"))


def measure(job, repeat, batch):
    result = job()
    times = []
    for _ in range(repeat):
        start = perf_counter()
        for _ in range(batch):
            latest = job()
        times.append((perf_counter()-start)/batch)
        if latest != result:
            raise ArithmeticError("nondeterministic replay")
    return result, median(times)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--per-size", type=int, default=64)
    args = parser.parse_args()
    if min(args.repeat, args.per_size) < 1:
        parser.error("positive counts required")
    ref = probe("60n")
    stream = list(paths(args.per_size))
    unique = {frozenset(map(frozenset, w)) for w in stream}
    digest = hashlib.sha256(json.dumps(stream, separators=(",", ":")).encode()).hexdigest()
    print("stream", len(stream), "distinct", len(unique), "sha256", digest)
    for b in (0, 1):
        engines = ["plain", "cover"] + (["transpose"] if b else [])
        expected = None
        for proof in (False, True):
            for engine in ["60N", *engines]:
                raw, elapsed = measure(lambda: replay(ref, engine, b, proof), args.repeat,
                                       1 if proof else 5)
                if expected is not None and raw != expected:
                    raise ArithmeticError(("trace disagreement", b, engine))
                expected = raw
                print(f"W{b} proof={proof} {engine:9} {1000*elapsed:.3f} ms {1/elapsed:.2f} replays/s")
        baseline = None
        for engine, reorder in [("plain", False)] + [(x, True) for x in engines]:
            raw, elapsed = measure(lambda: screen(engine, b, reorder, args.per_size), args.repeat, 1)
            rows = json.loads(raw)["results"]
            verdicts = [r["status"] for r in rows]
            if baseline is not None and verdicts != baseline:
                raise ArithmeticError(("screen disagreement", b, engine))
            baseline = verdicts
            tested = sum(r["tested"] for r in rows)
            print(f"W{b} reorder={reorder} {engine:9} {1000*elapsed:.3f} ms "
                  f"{len(rows)/elapsed:.2f} candidates/s {tested} seeds {dict(Counter(verdicts))}")


if __name__ == "__main__":
    main()
