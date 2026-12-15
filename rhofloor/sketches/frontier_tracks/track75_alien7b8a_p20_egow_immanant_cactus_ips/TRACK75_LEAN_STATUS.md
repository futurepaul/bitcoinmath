# Track 75 · Lean and certificate status

The umbrella [Track75.lean](../../../RhoFloor/Frontier/Track75.lean) exports
`RhoFloor.Track75.track75_master_capstone`. Its components are the public
theorems of the accompanying modules, in the order in the audit script below.
The proof is a tuple of these theorems, preserving their quantifiers and
hypotheses. The [proof draft](PROOF_DRAFT.md) gives the additional mathematical
arguments and the format of the certificate.

## Scope of the kernel checks

| Part | Result proved in Lean 4.36.0 | Scope of the statement |
|---|---|---|
| Linear pencils | $(6m-4)s$ on tensors and $2ms$ on the span of cubes | $\lvert K\rvert>3(s+1)+1$, including all infinite fields. The tensor bound also holds for $m\le5$ over every field by slicing. Larger dimensions over the remaining finite fields are unresolved here. |
| Ordinary cubics | Polarization, span and $2ms$ for linear maps from the homogeneous submodule | Same size condition, 6 nonzero in the field. Over the binary field explicit pencils violate the proposed unrestricted statement for both $s=0$ and $s=1$. |
| Immanants | Uniform rank vanishing iff $r<h$, and both pencil bounds | Rational matrices. Uses the polarized dual Jacobi–Trudi expression. The conclusion concerns uniform rank thresholds. |
| Hooks | Cyclic block projection to the signed permanent, $1\le a\le k$ | The hook uses Murnaghan–Nakayama recursion. The identification of both character formulas with the irreducible character is standard representation theory, outside the formal proof. |
| Ternary cubics | $8\operatorname{Pf}=-S_4$ and rank at most two on cubes, vanishing on three weighted cubes | Polynomial identity over commutative rings using the 25 collected coefficients. Rank over fields and three-cube vanishing in characteristic zero. |
| Partial derivatives | Euler bound $m^2$ when 3 is nonzero and local differential dimension at most $2m$ over any field | Ordinary derivatives. The apolar scheme and projective cactus interpretation are in the proof draft. |
| Pieri and Koszul | Exact sums, strict dimension inequality, hook family $(k,1)\to(k,1,1)$ formula $6-6/(2k+7)$ for $k\ge1$, and integer Koszul bound | Arithmetic of the branching dimensions. The representation-theoretic interpretation of their ranks is in the proof draft. |
| Graph polynomial | Integral homogeneous degree 20, determinant covariance, special linear invariance, primitive graph coefficient vector | The arithmetic witness description for VNP is given in the proof draft. |
| Secant restriction | Equivalence of ideal membership with the integral proper-coloring identity and with the 16-variable identity, plus the Plücker rewrite | Uses a fraction field only to prove equivalence. Specialization covers all commutative rings. |
| Numerical witnesses | The 36-state evaluator gives 2923, 7203 and 7985, and all 128 reciprocals are valid modulo 10007 | Kernel computation from the input formulas. Strassen's seven terms are a separate identity over commutative rings. |
| Clows | The three commutators over every ring, the commutative and monotone identities and six distinct words | The ring identity specializes to the free associative algebra. |
| Fermat | Functional refutation on nonroots for $f:X\to\mathbb F_p$ ($p$ prime, $f(x)\ne0$ throughout $X$) with a one-entry layer and a binary multiplication bound | For 10007 the binary chain uses 19 multiplications against the bound of 26. |
| Equality | Exact determinant, both rank cases, substitution identities, exact degree two in $y$, and $36k+5$ binary gates | The syntactic construction only requires a half. Exact degree in $y$ uses a nontrivial ring. Rank drops to $2^k-1$ when $1+2^k=0$ in the field, for example $k=1$ in characteristic three. |

**Remaining separation between the two checks.** The finite orbit enumeration
and final cancellation are executed by [verify_track75.py](verify_track75.py).
The trace formula connecting the packed evaluator to the signed graph sum
is proved in the draft. Neither that connection nor the vanishing coefficient
dictionary has been verified in Lean. As a result the capstone contains no
claim that the polynomial belongs to the secant ideal, no nonvanishing theorem
for the abstract graph polynomial on the three witnesses, and no theorem of
border rank seven. The mathematical proofs of these results use the separate
exact calculation. The full-rank Jacobians and the check modulo the actual
secp256k1 prime are also Python calculations.

## Checks run

* Compiled all 27 modules with warnings as errors and automatic implicit
  variables disabled, using core 3, one Lean thread, an 8 GiB limit and no swap.
* The repository audit imported public and private declarations, checked
  **630** declarations and found zero dependencies outside
  `[propext, Classical.choice, Quot.sound]`. The additional case-insensitive
  raw token scan, including comments, found zero matches.
* The standalone type audit checked **109 of 109** components by `isDefEq`.
* The Python standard-library verifier reported 20 top-level functions and
  zero unused. The AST check was repeated using direct call sites.
  All 9,196,761 proper coloring orbits were included. All 23 sorted weights
  reduced to zero over the integers. The independent Jacobian ranks were
  64 at both primes. The Pfaffian and clow reconstructions passed.
* The built-in single-orbit mutation produced a nonzero remainder. Five
  additional temporary mutations were rejected by assertions. These changed
  7203 to 7204, the Semaev input 77 to 78, the Jacobian rank 64 to 63,
  the Pfaffian multiplier −8 to −7 and the first graph coefficient −175
  to −174. The last used only the symbolic check and returned a coefficient
  of −8640 at weight $(4,3,1,1,1,0)$.

## Reproduction

From the `rhofloor` Lean project with the Mathlib cache available, run this
Bash block. It creates the temporary type checker directly from the public
declarations in the component files. It treats a component whose own statement
is a conjunction as one theorem.

```bash
set -eu
track75_lean() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
    taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean \
    -DwarningAsError=true -DautoImplicit=false "$@"
}
mkdir -p .lake/build/lib/lean/RhoFloor/Frontier
modules=()
for suffix in Specialize Compression Pencils EGOW Polarization Young Immanant \
  Hook Aronhold Ternary Differentials Pieri Contraction Invariant Straighten \
  Chart Universal Secant Transfer Residues Equality Witnesses Clow Fermat \
  SmallFields Circuit ""; do
  path=RhoFloor/Frontier/Track75$suffix
  track75_lean -o ".lake/build/lib/lean/$path.olean" "$path.lean"
  modules+=("RhoFloor.Frontier.Track75$suffix")
done
track75_lean --run scripts/Axioms.lean "${modules[@]}"
tmpdir=$(mktemp -d)
taskset -c 3 python3 -B - "$tmpdir/Types.lean" <<'PY'
import sys
from pathlib import Path
order = """Specialize Compression Pencils EGOW Polarization Young Immanant Hook
Aronhold Ternary Differentials Pieri Contraction Invariant Straighten Chart
Universal Secant Transfer Residues Witnesses Clow Fermat Equality SmallFields
Circuit""".split()
names = []
for suffix in order:
    path = Path("RhoFloor/Frontier/Track75" + suffix + ".lean")
    for line in path.read_text().splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1]
            if ns in ("Hyper", "Transfer"):
                ns = "RhoFloor.Track75." + ns
        if line.startswith("theorem "):
            names.append("``" + ns + "." + line.split()[1])
assert len(set(names)) == len(names) == 109
Path(sys.argv[1]).write_text("""import RhoFloor.Frontier.Track75
import Lean
open Lean Meta
run_meta do
  let expected : Array Name := #[""" + ",\n    ".join(names) + """]
  let cap ← getConstInfo ``RhoFloor.Track75.track75_master_capstone
  let mut t := cap.type
  for i in [:expected.size] do
    let n := expected[i]!
    let part ← if i+1 == expected.size then pure t else do
      unless t.isAppOfArity ``And 2 do throwError "bad conjunction at {i}"
      pure t.appFn!.appArg!
    let component ← getConstInfo n
    unless ← isDefEq part component.type do throwError "type mismatch for {n}"
    unless i+1 == expected.size do t := t.appArg!
  logInfo m!"isDefEq OK for {expected.size} components"
""")
PY
track75_lean "$tmpdir/Types.lean"
cd sketches/frontier_tracks/track75_alien7b8a_p20_egow_immanant_cactus_ips
taskset -c 3 python3 -W error -B verify_track75.py
```

## File inventory

| File | Lines | Declarations audited |
|---|---:|---:|
| [Track75.lean](../../../RhoFloor/Frontier/Track75.lean) | 238 | 1 |
| [Track75Aronhold.lean](../../../RhoFloor/Frontier/Track75Aronhold.lean) | 112 | 49 |
| [Track75Chart.lean](../../../RhoFloor/Frontier/Track75Chart.lean) | 109 | 25 |
| [Track75Circuit.lean](../../../RhoFloor/Frontier/Track75Circuit.lean) | 114 | 37 |
| [Track75Clow.lean](../../../RhoFloor/Frontier/Track75Clow.lean) | 48 | 13 |
| [Track75Compression.lean](../../../RhoFloor/Frontier/Track75Compression.lean) | 107 | 4 |
| [Track75Contraction.lean](../../../RhoFloor/Frontier/Track75Contraction.lean) | 109 | 45 |
| [Track75Differentials.lean](../../../RhoFloor/Frontier/Track75Differentials.lean) | 140 | 21 |
| [Track75EGOW.lean](../../../RhoFloor/Frontier/Track75EGOW.lean) | 117 | 42 |
| [Track75Equality.lean](../../../RhoFloor/Frontier/Track75Equality.lean) | 115 | 31 |
| [Track75Fermat.lean](../../../RhoFloor/Frontier/Track75Fermat.lean) | 65 | 30 |
| [Track75Hook.lean](../../../RhoFloor/Frontier/Track75Hook.lean) | 140 | 33 |
| [Track75Immanant.lean](../../../RhoFloor/Frontier/Track75Immanant.lean) | 100 | 11 |
| [Track75Invariant.lean](../../../RhoFloor/Frontier/Track75Invariant.lean) | 104 | 48 |
| [Track75Pencils.lean](../../../RhoFloor/Frontier/Track75Pencils.lean) | 129 | 10 |
| [Track75Pieri.lean](../../../RhoFloor/Frontier/Track75Pieri.lean) | 119 | 22 |
| [Track75Polarization.lean](../../../RhoFloor/Frontier/Track75Polarization.lean) | 98 | 25 |
| [Track75Residues.lean](../../../RhoFloor/Frontier/Track75Residues.lean) | 44 | 24 |
| [Track75Secant.lean](../../../RhoFloor/Frontier/Track75Secant.lean) | 63 | 19 |
| [Track75SmallFields.lean](../../../RhoFloor/Frontier/Track75SmallFields.lean) | 83 | 13 |
| [Track75Specialize.lean](../../../RhoFloor/Frontier/Track75Specialize.lean) | 144 | 14 |
| [Track75Straighten.lean](../../../RhoFloor/Frontier/Track75Straighten.lean) | 62 | 5 |
| [Track75Ternary.lean](../../../RhoFloor/Frontier/Track75Ternary.lean) | 118 | 10 |
| [Track75Transfer.lean](../../../RhoFloor/Frontier/Track75Transfer.lean) | 75 | 30 |
| [Track75Universal.lean](../../../RhoFloor/Frontier/Track75Universal.lean) | 90 | 16 |
| [Track75Witnesses.lean](../../../RhoFloor/Frontier/Track75Witnesses.lean) | 44 | 13 |
| [Track75Young.lean](../../../RhoFloor/Frontier/Track75Young.lean) | 130 | 39 |
| **Lean subtotal** | **2817** | **630** |
| [BRIEF.md](BRIEF.md) | 54 | — |
| [PROOF_DRAFT.md](PROOF_DRAFT.md) | 427 | — |
| [TRACK75_LEAN_STATUS.md](TRACK75_LEAN_STATUS.md) | 163 | — |
| [verify_track75.py](verify_track75.py) | 425 | — |
| **Total** | **3886** | **630** |
