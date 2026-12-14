# Track 46 • Rectangular multiplication and binary quadrics

## Results

Let `minAvoidCodim(m,b,K)` denote the least codimension of a nonempty affine sheet of pairs of $m\times b$ matrices on which $XY^\top$ misses at least one target. The Lean proposition `ExactAvoid` gives both the universal hitting statement below a threshold and a witness at that threshold.

* For **every field** and $5\le m<b$, every affine sheet of codimension at most $b-m+4$ hits every target.
* For $m=5$ and $b\ge6$ the minimum is exactly $b$.
* For **every $m\ge2$** the minimum at $b=m+1$ is exactly $\min(m+1,6)$. In particular $(5,6)$ and $(6,7)$ both give 6. The first strict drop below $m+1$ occurs at $m=6$.
* Over a finite field of order $q$, for every $5\le m<b$, any indexed cover of the full space by avoiding sheets has at least $q^{b-m+5}$ members, allowing a different missed target for each sheet.

For $5\le m<b$, the Track 31 polynomial, and an $\mathbb F_4$-sound encoding, put $t=b-m+5$. The induced lower bounds are $t$ for codimension and width of each input with nonempty falsifier sheet, $2^t$ for Boolean refutation input-line indices, and $4^t$ for an avoiding cover of the entire extension-field domain. For $m\ge5$ on the first diagonal ($b=m+1$) these give **6, 64, 4096**, respectively. None is claimed optimal. Lean verifies a nonempty fiber over $\omega E_{00}$ inside the variety and constructs an encoding with a refutation and a nonempty input sheet.

For $Q_b(x,y)=x\cdot y$ over $\mathbb F_2$, the following results concern the zero fiber. Sheets are counted by index.

* Every symplectic map has a unique compensating translation. Maximal sheets correspond bijectively to Lagrangians. Their number is $\prod_{i=1}^b(2^i+1)$, hence 75,735 at $b=5$. Each pair meets in $2^{\dim(W_i\cap W_j)}$ points. The one fiber contains no such sheet.
* For $b\ge2$, a cover by $M=2^{b-1}+s$ maximal sheets with $s\ge2$ has a punctured subspace of saturated directions and an exact incidence sum. For odd $b=2k+1$, $k\ge2$, this span has dimension strictly below $b$ whenever $M\le 2^{2k}+2^{k-1}+1$.
* The integer Walsh transform gives an exact slice formula, two pair inequalities, a totally isotropic span for directions of frequency above $(s+1)/2$, and exact second and third moments.
* Every 19-sheet affine cover at $b=5$ has multiplicity at most 15 at every point, even if some sheets are smaller. The lower endpoint 6 from Track 37 applies to covers by maximal sheets. Every cover can be extended to that setting. **Existence of a 19-sheet cover remains open.**

## Proof changes and scope

The Stage 1 argument at [WISH_PROOFS, line 203](./WISH_PROOFS.md#L203) uses a false implication about the span of a union. A hyperplane and a plane can span the whole ambient space. The [core proof](../../../RhoFloor/Frontier/Track46RectCore.lean#L540) handles noninjective pencils separately. When both projections are injective it puts every good vector into one fixed subspace of dimension at most three. This repairs the argument over small fields as well.

The multiplicity proof uses a uniform eight-point overlap bound and avoids enumeration of triples of planes. The [proof draft](./PROOF_DRAFT.md) describes the actual Lean route. The [status report](../../../RhoFloor/Frontier/TRACK46_LEAN_STATUS.md) indexes the declarations and records the audit.

The [sketch](./SKETCH.md), [exploratory proofs](./WISH_PROOFS.md) and [probe](./probe_track46.py) retain the original Stage 1 content. Search results, example profiles and the proposed asymptotic concentration argument remain exploratory. The Lean results leave the general rectangular minimum beyond the two exact families and the all-affine asymptotic improvement open.

## Reproduction

From this directory run `taskset -c 3 python3 -W error -B verify_track46.py`. After the wrapped Lake build in the status report, append `--audit` to check all public proof dependencies. The [verifier](./verify_track46.py) uses the Python standard library. The separate Stage 1 probe needs NumPy.
