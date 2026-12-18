# Round 57B · Discovery tools after 25 reports

Start at the repository root with `tools/peel --examples`, `tools/margins --examples` or `tools/spectre --examples`. Each line runs as printed. Existing requests without a mode still produce the original short cards. New requests return one JSON object. Use fraction strings for nonintegral numbers.

## What the reports actually credit

I checked all 25 `rhofloor/sketches/blueprints/seam_5[2-6]*/SEAM_REPORT.md` files at `e6d5d67`, including the surrounding prose and the finite checks. A case-sensitive whole-word search finds **10/25** reports containing `margins`. **7/25 (28%)** explicitly describe using the tool. **5/25 (20%)** describe using `peel`, all in N. There are ten distinct reports with at least one explicit credit. These counts measure reporting. They cannot measure time saved, unreported calls or the probability of fresh discovery.

The table gives the line of each explicit credit in its own report. **M** means `margins` and **P** means `peel`. The other entries identify the closest finite question or the reason a keyword matched.

| Round | W | X | S | F | N |
|---|---|---|---|---|---|
| 52 | **M 43** two-prime collision | hidden residue projections | simultaneous affine losses | **M 557** support controls | **P 251–254** AND, cycle, triples |
| 53 | mixed residue views | shared witness tests | Davenport rectangles §4 | **M 674** XOR control | **P 255–258** cycle and five signs |
| 54 | **M 300** XOR diagonals | cubic bias and localization | dependent keys §6 | packing margins 696 | **P 276** two ordinary guards on 53N |
| 55 | numerical margins 7, 271 | paired punctures, sensitivity | budget margins 200, cosets 275 | unnamed XOR control 720 | **M+P 268** XOR, six and nine signs |
| 56 | Chebyshev kernels | punctures and Fourier tails | cyclic zero sums 295 | **M 977–978** XOR control | **M+P 302** cyclic laws and three guards |

In particular, 54F lists other tools at lines 692–696. Its word “margins” describes packing slack. The 55F control is plausible use without explicit attribution. “Peel a head” in 55W and 56W refers to sorting weights. The five signed-word reports distinguish ordinary static guards from progressively stronger private trials. The formula reports repeatedly use XOR as a control, yet already in 52F two functions of different formula cost tie at eight colors and zero marginal error.

## What to try next

* **N · Which implications survive reuse?** [peel.py](peel.py) takes signed `words` and an optional `seed`. Compare a single `scc` pass with `backbone`, which imports all forced signs and repeats on the shortened words. Mutual reachability identifies equivalent signs. A path −x → x forces x.
* **N · Is a short trial enough?** `trials` closes directed substitutions, tries eligible seeds through `width - 1`, learns failures in parallel and restarts. Each pass row gives seed size, binary passes and count. Raise `depth` by one to test the boundary. `immediate:true` restricts the deepest seeds to one pass. `minimize:true` deletes words until no single deletion preserves a stall.
* **N, F · Which rows force every trace?** `vc` splits bitsets of `columns` over 0, 1 and *. Stars witness neither bit. Get dimension, shattered-set count, a maximum set and one column per pattern. Request specific `rows` to find missing patterns. Increase `min_count` to require thicker fibers.
* **W, X, F, N · Does another histogram help?** In [margins.py](margins.py) `multi`, append a joint bin before the output bit. The exact simplex solver starts both laws on row zero. `verify_multi` checks both laws, every marginal, objective and additive dual. Subtract drift coefficients times each view’s total variation.
* **S · Can actual edits cancel?** `zero_sum` returns a shortest nonempty subsequence with distinct positions. Set `target` for compensation. `davenport` extends sorted zero-sum-free sequences, caching subset sums. `coset` checks uniformity separately and exhibits a missing x+y−anchor for failed affine closure.
* **X, F, W · Which degrees matter?** [spectre.py](spectre.py) transforms (−1)^f in integer mask order. Divide `walsh` by `denominator` for coefficients. It computes levels, inclusive tails, expected levels after restriction at live probability `rho`, and optimal disjoint changing blocks. `puncture` gives signed residue counts for zero versus nonzero at each site with all others nonzero. `chebyshev` and `lagrange` check endpoint derivatives and interpolation.

### Small discriminating tests

* **54N (6)** has 12 projected words, six signs and no model. All 12 singleton seeds survive, four after a second pass. The first simultaneous pair batch fails **37** times with the immediate test and **51** times with repeated import. Either batch closes the instance. Deleting (1,3,4), (2,3,4) and (−4,5,6) removes sign 4 and leaves a **five-sign, nine-word formal stall**. The smaller family has no certificate of closed semantic realizability. It leaves the six-sign closed minimum intact. Deletion gives no global word-count optimum.
* **56N (14)** has six signs and 26 words. There are zero models, 12 one-pass singleton trials, 54 one-pass pair trials and six two-pass pair trials, all surviving. No single word can be removed while preserving the stall. The eight payload corners fail. Dropping the last guard word admits a model. The ordinary guard sets returned on 54N and 56N are respectively (1,3) and (1,4,5).
* **56N loop 3** gets equal-prior error zero on the diagonal and the cyclic shift. Adding the residue of the row-column difference raises it to 1/2. Even all three two-bit views of three-bit parity give zero error. The equal-prior three-view AND optimum is 1/6, with mass 2/3 on a single positive-law atom. Uniform cycles alone would miss the unequal masses.
* **56S** gives D(C₆)=6. All 462 length-six multisets have nonempty witnesses, of shortest sizes 1 through 6 with counts 252, 166, 36, 4, 2, 2. Five copies of 1 fail. **56F** gives endpoint weights (19/6, −4, 4/3, −1/2) with absolute sum 9. **56X** gives two distinct quartic gaps modulo five, (219, −170, 246, −199, −96) and (219, 202, −126, −199, −96), each over 961.

## Replay and limits

From this directory run

```sh
taskset -c 4 python3 -B -W error probe.py
taskset -c 4 python3 -O -B -W error probe.py
taskset -c 4 python3 -OO -B -W error probe.py
```

All three [probe.py](probe.py) runs passed on Core 4 with Python 3.14.10. Observed wall times were 4.366, 4.361 and 4.403 seconds respectively. Each emitted 1,964 identical stdout bytes, SHA-256 `fbc497a44e5ee1ab71acc958552780bcdd7f07884d0bc44d66a01e86b3a60874`, and empty stderr. A separate comparison against `e6d5d67` matched all 192 marginal cards (64 tables under three options) and 260 peel cards (256 binary systems, two prisms and both six-sign controls) byte for byte.

The suite includes the original tests, 128 LP comparisons, 256 binary systems, 3,000 small directed-closure oracles, eight signed import chains, the 55N nine-sign stall, and widths 3–6 of the 56N family (73, 379, 1,697 and 6,883 seeds including empty and previously excluded seeds). It exhausts 20,853 partial families from 56N, 255 total families and 2,048 Boolean points from 56F, and 63 nonempty C₆ supports. It checks both 56X puncture orientations at 2, 3 and 5, enumerates all 243 restrictions on each of four formulas, and verifies the 56W degree-17 and degree-33 Chebyshev coefficients by a separate expansion. Negative controls include changed primal and dual data, inconsistent seeds, wildcard completion, malformed rationals and duplicate nodes. All 14 printed examples run through the actual wrappers.

* Trial inputs are already projected words. Check semantic saturation and proof costs separately. Trials use at most 12 names, widths 2–6 and arity at most width+2. A full-cube check separates a genuine contradictory stall from a model. A work-limit error provides no verdict.
* The LP handles up to 128 records, 128 bins total and eight views. Each bin weight appears in first-seen (view, label) order. Collision laws require a separate realizability argument. Group order is capped at 65,536 for supplied sequences and 16 for threshold search.
* Boolean tables allow 16 bits. Exact block packing stops at eight and returns null above that size. General rational Lagrange weights bound data at the supplied nodes only. For Chebyshev extrema the interior weight sum uses twice the logarithmic derivative of T′ at one, avoiding irrational nodes. None of the finite checks proves an asymptotic transfer.
