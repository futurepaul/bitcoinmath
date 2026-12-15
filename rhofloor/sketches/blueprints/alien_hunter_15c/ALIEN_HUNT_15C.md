# Round 15C debrief for Paul

[Proofs and scope](BEYOND_MOORE_NONTREE_PROOFS_15C.md) · [Deterministic verifier](probe_alien15c.py)

**The strongest uniform result here is $T_{\rm clean}\ge 2N+\lfloor41N/400\rfloor-\lfloor73N/2500\rfloor-2\ge2.0733N-3$ for all sufficiently large widths.** It uses a shared Reed–Solomon header, a variable-length symbol suffix and an explicit circuit-aware selection of Moore minors. Both directions are polynomial time. The block enumeration exponent is large and no practical starting width is proved.

The filtered detector alone reaches a limiting **row budget** of $2.190416N$, above the $2.160964N$ full-injection limit. A permutation realizing that higher rate remains open. On inversion, genuine non-tree partitions exist already at two products. No tested genuine example certifies an inverse costing more than twice the forward cost. The exact ring ratios approach two.

## 1. Audit and construction

**Cave 118's packing argument passes the audit.** In a block more than half patched the decoder has already obtained the whole orientation from other blocks. There can be many zero-patch-base translates. It chooses one deterministically in a book with a single request. Faces in different books may overlap. Clipping a negative $L-2w$ to zero only helps. The aggregate rounding cost is sublinear, and the positive slack excludes an all-deficit layout.

The stated inner-code expectation is below one. The threshold decoder's expected twice-errors-plus-erasures charge is at most $2e_i/\delta$ per symbol, including ties. The limiting product distance is at least $2.0286D-o(D)$. Errors in the ignored tail cannot defeat uniqueness. The three-cycle cancellation is valid for all prescribed lower columns, including overlapping patch sets. Every moved point has an unambiguous inverse parse.

| Realization | $k/N$ | $r/N$ | Certified gain over $2N$, before floors | Limiting gain of the specified budget |
|---|---:|---:|---:|---:|
| Cave 118 fixed regions, header factor 4.5 | .056 | .016 | .0400 | .04326026 |
| Fixed regions, factor 4.01, optimized split of weights | .061 | .0167 | .0443 | .04450012 as factor tends to 4 |
| Shared header, full Moore | .088 | .0265 | .0615 | .06198646 |
| Shared header, filtered Moore | .1025 | .0292 | **.0733** | **.07355207** |

These limiting values solve the explicit entropy equations in 1A and 1B. They account for independent orientation ranks and the prescribed capacities, including reservations for inactive keys. Only the rational witnesses in the fourth column are claimed as constructed rates. For comparison 14B's numerical MRRW1 bound for the separate full-tag code is $2.044251N$. The shared header carries just the parsing information within the ordinary blocks. A weight marker makes moderately patched blocks erase predictably. A common core supplies enough correct symbols before the decoder knows the patch. Known orientations then let these blocks carry more data. Reserving the suffix only until both field symbols fit removes the fixed padding loss.

Even skipping inactive keys, the highest-degree consecutive Moore minor is nonzero on every column. Counting the required disjoint addresses caps this three-cycle format at about $2.095210N$ with full rows or $2.101378N$ with filtered rows. Closing the gap to the abstract detector needs a different realization or test.

| Finite audit | Checked |
|---|---:|
| Local books through length nine | 699 books, 2,181 requests |
| Scaled header, one message including tail errors | 1,327 patterns through weight two |
| Scaled Cave codec, $N=101,r=D=2,u=5$ | 7 active keys, 2,976 cycles, 8,928 moved points |
| All assigned rows against all columns through the row degree | 15,660 moments, zero mismatches |
| Shared-header marker toy | 200 distinct light words |

The codec simulation uses a finite test matrix, a small simplex inner code and enumerated outer decoding. The asymptotic code parameters and stream capacity follow from the proof. The simulation does not build the full uniform family at width 101.

## 2. What the new detector reads

The gate-graph sum puts every degree-$d$ cheap top inside a subspace spanned by wedges with at most $k+1-d$ factors outside **some** $(k+1)$-dimensional space, or a smaller one. A shear of the late Moore coordinates proves that it suffices to retain row sets of weight at most $k+1$, charging one for each of the first $k+1$ rows and two for each remaining row. The detector never needs the unknown space. The field-test count drops from exponent $2k$ to $1.852285994k+o(k)$. Its entries and ranks are polynomial-time computable. It is linear in the coefficients and deliberately noninjective on general exterior forms.

| Test or comparison | Result | Scope |
|---|---|---|
| Full middle-space injection | $2.160964N$ | Same exponent even with subexponential loss of rank fraction |
| Weighted list | $2.190416N$ | Row-only supremum, $1113/512$ at $k=204,r=113$ |
| Degree-five matrix at $N=8,k=4$ | rank 8 of 56 | Actual kernel on the unrestricted coefficient space |
| Cheap-signal checks | 262,144 at $N=4,k=2$ and 3,000 at $N=8,k=4$ | Ordered homogeneous masks with fixed readout, exhaustive then seeded |
| Quadratic polar rank $2s$ | $s$ field syndromes suffice | All 32,767 nonzero forms on six inputs passed |
| Random degree-three detection | $65/28$ and $360/128$ | Existential, asymptotically $3N-O(\log N)$ |
| Asymmetric $N=20$ at $k=4,10$ | $j=437,58$ giving $T\ge461,88$ | Largest budgets certified by the stated counting inequality |

Random linear tests need only quadratically many bits when $k=O(N)$. The filtered construction remains exponential in row count. Explicit asymmetric separation at an exponential forward budget would already give exponential scalar MC for every nonzero output parity. No such family is obtained.

## 3. Genuine image partitions and inversion

A split on each **data** operand of Cave's controlled ring fixes the data and leaves the controls free. The output graph directions across all cells span the whole space, so zero nonzero normals are constant on every cell. Splitting the same circuit on controls gives a tree. The distinction concerns a chosen partition. The inverse top of every nonlinear data parity is still a single blade. Precomposing with a control shear gives a first product used nonlinearly by later gates while preserving the non-tree cells.

Here $q$ is the largest passing Track 51 exterior parameter for a scalar parity. The diagnostic $D+q$ at $q=0$ records degree only. The multi-output column uses both tests at a common degree and parameter on every nonzero combination. A dash means no passing subspace. Cell counts refer to the actual split program in the verifier. The cube uses schoolbook pair products for that partition.

| Family | Width | Forward MC | Inverse MC | Cells / common nonzero normals | Max $D+q$ | Best multi-output 51 |
|---|---:|---:|---:|---:|---:|---:|
| Ring, sizes 2 through 6 | $2s-1$ | $s$ | $2s-2$ | $2^s/0$ | $s$ | — |
| Ring with one identity bit | 4, 6 | 2, 3 | 2, 4 | 4/0, 8/0 | 2, 3 | — |
| Ring after control shear | 5, 7, 9 | 4, 5, 6 | 5, 7, 9 | 8/0, 16/0, 32/0 | 3, 4, 5 | — |
| Reversible chain, sizes 2 through 6 | $s+2$ | $s$ | $s$ | $2^s/(2^s-1)$ | 2 | — |
| Cyclic $\chi$ | 5 | 5 | 6 | 32/31 | 3 | — |
| Cyclic $\chi$ | 7 | 7 | $\ge9$ | 128/127 | 5 | 7 |
| Field cube | 5 | **7** | **$\ge8$** | 16/0 | 3 | — |
| Field cube | 7 | $7\le s\le21$ | $\ge11$ | 64/0 | 5 | 11 |

At width five the cube costs exactly seven by closure in a prescribed space of truth tables modulo affine. Every nonzero scalar inverse parity costs exactly four by an exhaustive three-product exclusion and a four-product construction. This gives eight as a vector lower bound. At width seven all 127 inverse cube parities pass $q=1$ with zero contraction radical. For $\chi_7$ only 57 of 127 pass. The synthetic matching has 7 of 30 successes at $D=4,q=1$ with zero radical under this seed. None of those assignments establishes a forward bijection.

**Proved restrictions on a factor-two escape**

* A four-bit permutation never exceeds twice its forward cost. This also holds in any width for forward cost at most two.
* If all $2s$ direct operand forms are independent, acyclic recovery after an affine output normalization gives inverse cost at most $s$.
* The degree-$(s+1)$ inverse top, if present, is decomposable and has coefficient rank one across outputs. More generally, when $s\ge(q-1)2^q+1$ the Track 51 blade test fails whenever $D+q>s+1$. Thresholds for $q=1,2,3,4$ are $1,5,17,49$.
* A genuine escape at larger $q$ needs direct operand rank between $s+4$ and $2s-1$. This narrows the search. The proof leaves those larger parameters open.

Neither counting alone nor these algebraic arguments settle whether any permutation has inverse MC greater than twice forward MC. The nonuniform one-way-permutation implication is conditional. The strongest exact asymptotic ratio here remains Cave's $2-2/s$.

## Three Stage 2 targets

Each estimate is for a self-contained lemma with the indicated inputs. The reports contain no Lean edits or compiled formalizations.

1. **Weighted row shear, about 160–240 lines.** Over a finite extension of $\mathbb F_2$, take a list of wedges with at most $k+1-d$ factors outside a designated subspace. Assume the early projection is injective there. Eliminate the late components and expand each minor by multilinearity to show that vanishing on the allowed subsets implies full vanishing. This isolates the detector step from Boolean ANF bookkeeping.
2. **Paired selector induction, about 130–220 lines.** Over $\mathbb F_2$, start from an $s$-dimensional space and $s$ maps to two coordinates. Maintain $l\ge(q-1)2^{q-i}+1-i$ untouched pairs after $i$ choices. Rank-nullity gives the next vector with enough zero pairs. Conclude a $q$-space on which every paired map has rank at most one. This is independent of circuits and exterior notation.
3. **Non-tree graph directions, about 100–160 lines.** Over $\mathbb F_2$ take an arbitrary family of nonzero control forms and the graphs indexed by all data words in 3A. Specialize a common normal first to zero data, then to each unit data word. Prove that it vanishes. Apply to the parity-completed ring by proving each control form nonzero for $s\ge2$.

## Reproduction

Run the following from this directory.

~~~sh
nice -n 10 taskset -c 6 python3 -W error -B probe_alien15c.py
~~~

The complete run passed in 7.88 seconds on the assigned core, with 38 top-level functions and zero unused. The numerical optima are approximations to the stated equations. Integer-power checks certify the strict construction inequalities separately.
