# Track 80 · What quadratic fibers detect

The unrestricted three-AND wall has a single-test certificate. Every Boolean circuit with at most three AND gates has affine forms \(u,v,\ell\) such that its output agrees with a quadratic on **each** of the two fibers of \(uv+\ell\). The quadratic may depend on the fiber. Using this result after the first \(s-3\) gates gives a triangular waist bound of \(s-2\) for every budget \(s\ge3\).

The proofs are in [Track80.lean](../../../RhoFloor/Frontier/Track80.lean) and its component modules. [PROOF_DRAFT.md](PROOF_DRAFT.md) maps the results to declarations. [TRACK80_LEAN_STATUS.md](TRACK80_LEAN_STATUS.md) records the checks.

## Circuit model and waists

Let \(n\) be a natural number, \(f:\mathbb F_2^n\to\mathbb F_2\), and \(A=\mathrm{RM}(1,n)\), \(Q=A^2=\mathrm{RM}(2,n)\). An AND gate takes two elements of the current affine span and permanently appends their product. Free XOR, constants, negation, arbitrary depth and unrestricted reuse are allowed. The output is any element of the final span. The predicate `MCle f s` means a circuit with at most \(s\) gates exists.

Write \(w_L,w_S,w_Q,w_T\) for the least number of tests leaving \(f\) in \(Q\) on each joint fiber. Linear tests are coordinates of a linear map. Rank-one tests have the form \(uv+\ell\) with \(u,v,\ell\in A\), allowing rank zero. General quadratic tests belong to \(Q\). A triangular test need only be quadratic on each previous fiber. On non-affine fibers, degree means agreement with an ambient polynomial.

* All four waists are invariant under affine and quadratic output additions, invertible linear input changes, translations, and extension by one dummy input. For all \(n\), \(w_T\le w_Q\le w_S\le w_L\le n-2\), with natural subtraction throughout.
* If `MCle f s`, the linear bounds are zero for \(s\le1\), at most \(s-1\) for \(2\le s\le4\), and at most \(2s-5\) for \(s\ge4\). The nonlinear bounds are \(w_S\le1\) at budget three and \(w_T\le s-2\) for \(s\ge3\). There is no positive-dimension hypothesis.
* For \(n\ge2\), \(w_L(\mathrm{AND}_n)=n-2\), all three nonlinear waists equal \(\lceil(n-2)/2\rceil\), and every realizing circuit has at least \(n-1\) gates. The Lean formulas also cover zero and one input using the empty product and truncated subtraction.

| Function | Linear | Rank one | Quadratic | Circuit conclusion |
|---|---:|---:|---:|---|
| Strict majority of six bits, weight at least four | 3 | 2 | 1 | At least 4 ANDs |
| Four-gate example `MC4_KILLER_6` | 2 | 2 | 1 | Exactly 4 ANDs |
| Seven-bit function `five`, seed 202612, trial 8 | 5 | — | — | Exactly 5 ANDs |

The seven-bit result is sharp for the linear bound. The separate finite verifier bounds its rank-one waist between two and three. No exact nonlinear waist is asserted for this row.

For natural \(n,k,b\) with \((n+1)^2(2^{k+1}-1)+b\le2^n\), the fraction of tables with \(w_T\le k\) is at most \(2^{-b}\). At budget \(s+1\), a partition into at most \(2^s\) affine pieces suffices for quadratic outputs. At budget \(s\), a sum of products of dictionary quadratics with affine coefficients costs at most \(2^s+s\) dictionary entries plus written terms. The dictionary count retains the \(km\) bits for \(m\) subsets of \(k\) entries. The blueprint's claimed random lower bound of order \(2^n/n^2\) for this latter cost does not follow from its count.

## Algebra and geometry

* Over every field \(k\) and every subset \(V\subseteq\{0,1\}^n\), including the empty set, evaluation gives a semisimple algebra \(k[X]/(\langle X_i^2-X_i\rangle+I(V))\cong k^V\). Here \(I(V)\) is the full vanishing ideal. Centered Koszul generators have zero differential in their point factors. In a zero-differential algebra a defined triple contains zero.
* The Artinian path ring over **every field** kills all four squares and the three adjacent products. In its four-generator Koszul algebra the classes of \(x_0 e_0,x_2 e_1,x_3 e_3\) have a defined triple containing \([x_0 x_3 e_{0123}]\) and excluding zero modulo indeterminacy. This is a concrete non-formality obstruction. The formalization works in exterior coordinates and checks changes of representatives, without a general theory of formality or transferred higher operations.
* Both levels of every quadratic Boolean function satisfy the full vertex-link flag condition. No global simple connectivity is asserted. For every \(n\ge3\) the cube contains an induced cycle of length \(L=6\cdot2^{\lfloor(n-3)/2\rfloor}\). Its intrinsic four-point hyperbolicity is at least \(\lfloor L/4\rfloor\). For every natural \(C,N\) some such example in dimension \(n\ge N\) has \(\delta>Cn\). The initial six-cycle gives a lower bound of one.

## Three collapse results

* If \(n\ge2\) and \(f:\{0,1\}^n\to\{0,1\}\) has odd weight, every integer Walsh coefficient is 2 modulo 4, so its exact 2-adic valuation is one. At \(n=1\), the identity function has weight one and zero coefficient at frequency zero.
* For every \(n\), the whole-cube signals satisfying parity on all flat affine 2-planes of \(f\) form \(A+\langle f\rangle\). The whole-cube quotient `Glue f` by \(A\) has dimension zero for \(f\in A\) and one otherwise. The Čech connecting image on the flat-plane cover can be smaller. For \(n\ge2\) and any \(x_0\), the point mass \(1_{\{x_0\}}\) is non-affine, yet every nondegenerate flat plane avoids \(x_0\). The indicator agrees with the global affine function zero on every such plane, so its whole-cube quotient has dimension one and the connecting image has dimension zero. The discrepancies are exactly the point-mass cosets, \(8/16\) at \(n=3\) and \(16/2048\) at \(n=4\).
* For every \(r\ge0\), real weights on \(\mathbb F_2^r\), and real \(g\) with \(g(0)=0\), the iterated carré du champ at zero is a quarter of the weighted double sum of \((g(a+b)-g(a)-g(b))^2\). For \(r\ge1\) put \(M=2^r\). Both uniform chains have sharp dimension \(4(M-1)/(M+2)<4\). With self-loops of weight \(1/M\) and the same weight elsewhere, sharp curvature is \(1/2+1/M\). With zero holding probability and weight \(1/(M-1)\) off zero, sharp curvature is \((M+2)/(2(M-1))\), strictly larger. These are the separate optimal constants in \(CD(K,\infty)\) and \(CD(0,N)\).
