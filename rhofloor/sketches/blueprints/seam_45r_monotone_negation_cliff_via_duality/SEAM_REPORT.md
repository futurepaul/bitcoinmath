# Seam 45R · Can the same coordinates pay for many monotone stages?

Stage 1, base `ada3e3921c45`. [Exact finite checks](probe_seam45r.py). Paper arguments for review. No priority or formal verification claim.

**Answer for the two tested sources.** There is a matching obstruction even when a stage may recompute **every** target input by a small monotone DAG on a fresh hard instance. The DAGs can overlap arbitrarily, change with the stage, depend on a random prefix and use the same physical coordinates again and again. If a monotone target separates the two images, the expected Hamming weight has to rise by a constant fraction of the size of the source instance. The rise has to be paid again at the next stage, including when the requested output changes.

| Source on $m$ bits | Maximum number of stages up to constant factors, $N$ sufficiently larger than $m$ | Where the bound comes from |
|---|---|---|
| Sheshadri span laws, $m=2^{88}k^2$ | $N/k^2$ | Partition the negative law by the first missed coordinate, then sum truncated polynomials **before** bounding the error |
| Polynomial graphs and repaired product negatives of `mkanat/axioms`, $m=MQ=\Theta(\ell^2\log^2\ell)$ | $N/(\ell^2\log^2\ell)$ | Product correlation and the probability of repair |

Here “maximum” concerns the specified ways of building the distributions for the dual, optimized over targets. The precise budgets and hypotheses are in §§2–5. In particular this rules out gaining even a diverging factor in stage count by monotone recoding, including into overlapping graph edges. The second row retains the triple logarithm for **that source**. The first row explains why importing the stronger gap removes it. This goes beyond disjoint wires and beyond a width obstruction that assumes unbiased cylinders on the **target** coordinates.

**Unconditional lower bound.** For one explicit scalar monotone P family, a monotone NP-complete variant and one explicit monotone P system, every fixed $A>0$ and all sufficiently large $N$, size $\le N^A$ implies
\[
             D\ \ge\ \log N-2\log\log N-O_A(1).
\]
This includes worst-case error $1/3$. In the system, every output separately has a polynomial circuit with at most $2\log\log N+\log\log\log N+O(1)$ NOTs. All targets have zero decreases. These bounds recover the leading terms of Sheshadri v2, Theorem 5. **I did not break the coefficient two for arbitrary witnesses.** The argument puts no restriction on the form of the target beyond monotonicity, but it does restrict the laws used to prove hardness. No upper circuit of comparable NOT count for every monotone P function follows.

Throughout, logs are binary, $F=\lceil\log(N+1)\rceil$, $B=2^D$. Size counts binary AND/OR and unary NOT, even at inputs. Constants, wires, output taps and fan-out are free. Depth is unrestricted. The maximum number $d(f)$ of steps with a falling output on an increasing chain is zero for a monotone list. Each such list has a finite monotone circuit by taking, for each output, an OR of the conjunctions supported on its positives.

## 1. Which way the bridge goes

Use Seam 44R (`f674cc756dd3`, `seam_44r_breaking_loglog_negation_barrier_p_vs_np/SEAM_REPORT.md` §§1–2, Theorem A). For probability laws $P,Q$ put
\[
 \delta_s(P,Q)=\max_H(\mathbb E_P H-\mathbb E_Q H)
\]
over monotone circuits of size at most $s$. For $q$ nonconstant outputs, choose at stage $i$ a label $j$ with probabilities $\lambda_{ij}$ and conditional laws $P_{ij},Q_{ij}$ supported respectively on positives and negatives of $f_j$. Use the same weights for the two mixtures $P_i,Q_i$. Minimize
\[
 \Delta_s(B)=\min\left\{\sum_{i=0}^{B-1}\sum_j\lambda_{ij}\delta_s(P_{ij},Q_{ij})
              +\sum_{i=1}^{B-1}\delta_s(Q_{i-1},P_i)\right\}.       \tag{1}
\]
A coupling $Q_{i-1}\le P_i$ is free. The opposite orientation can cost one, even on a single input wire. Cost below one is an aggregate requirement. It need not bound each term by $1/B$.

For scalars, [Kanat-Alexander project, *The Cost of Knowing What Must Be True*, Theorem 6C](https://github.com/mkanat/axioms/blob/425fa3d2d538fab1f27b96dcc3d9458b5f0598f4/complexity/knowing/the_cost_of_knowing_what_must_be_true.md#L1426-L1461) gives a polynomial-size equivalence, also for partial functions, for polynomially bounded $B$. In our notation its condition at a polynomial test size is
\[
       \Psi_s=\min_{P,Q}\{B\delta_s(P,Q)+(B-1)\delta_s(Q,P)\}\ge1 .
\]
Integer weightings give the same condition by normalization, rational approximation and continuity on finite simplices. Repeating one pair in (1) and, conversely, using the two stage averages in $\Psi_s$ give
\[
                  \Delta_s\le\Psi_s\le\Delta_s+1-1/B.
\]
Indeed, in the reverse sum group $Q_{i-1}$ with $P_i$ and pay at most one for $Q_{B-1}$ versus $P_0$, then multiply by $(B-1)/B$. This comparison is a deduction. The index-forgetting formula (1) is the system version from 44R.

**Reason for the threshold.** Read the inputs of the NOTs in topological order as a binary integer $u$, high bit first with leading zero padding. Freeze the NOT outputs to complements of the reference bits of $i$. Up to and including the first difference the computed NOT inputs are correct. Thus $T_i=[u\ge i]$ and $G_{ij}=[u>i]\vee([u=i]\wedge f_j)$ are monotone tests of size $\le s$ for a size-$s$ exact circuit. Compare from low to high starting with one or the frozen answer, prepending by OR for a reference zero and AND for a reference one. Each removed NOT pays for one gate. On positives $G_{ij}=T_i$, on negatives $G_{ij}=T_{i+1}$. Substitution into (1) telescopes to $T_0-T_B=1$. All labels have the same $T_i$.

For clarity, the converse needed to interpret this criterion works even with $\Delta_s\ge\epsilon>0$ inverse polynomial and $s,B,q$ polynomial. Choose one test per summand, using mixed expectations $g_{ij}$ inside and $t_i$ between stages. Temporarily set $t_0=t_B=0$. Finite minimax gives
\[
 \sum_i c_i\ge\epsilon,\quad
 a_{ij}=\min_{f_j=1}(g_{ij}-t_i),\qquad
 c_i=\min_j\{a_{ij}+\min_{f_j=0}(t_{i+1}-g_{ij})\}.
\]
The opponent picks a label and a positive-negative pair at each stage. Its mixed strategies have exactly the marginals in (1). To see minimax here, if the convex hull of pure test payoff vectors misses the orthant with every entry at least $\epsilon$, the segment between closest points gives a strict separating normal. Point it toward the orthant. Its components are nonnegative by unboundedness of the orthant. Normalize to sum one for a contradicting opponent distribution.

Replace each expectation by a polynomial number of sampled tests with uniform error $\epsilon/(8B)$. For $m$ independent samples the error tail at $z$ is at most $2\exp(-2mz^2)$ by exponential Markov, since the centered Bernoulli log moment generating function has second derivative at most $1/4$ and zero value and slope at zero. A union bound over $2^N B(q+1)$ entries suffices. Recomputing the minima loses at most $\epsilon/2$ in total. Put $v_i=\sum_{h<i}c_h$, $A_i=[t_i\ge v_i]$, $H_{ij}=[g_{ij}\ge v_i+a_{ij}]$. These are positive thresholds, obtainable by the prefix recurrence $T_r(z,b)=T_r(z)\vee(b\wedge T_{r-1}(z))$. Now $A_0=1,A_B=0$. On positives $A_i$ implies $H_{ij}$, on negatives $H_{ij}$ implies $A_{i+1}$. Select $H_{ij}$ at the unique fall of $\bigwedge_{h\le i}A_h$ using the sorted inverter in §6. This proves the polynomial converse and explains why a restriction on witnesses can limit a method without giving a general upper circuit.

## 2. A weight lower bound for recoding the hard laws

A stage component uses source laws $Y,Z$ on $m$ coordinates and a map $H=(H_1,\ldots,H_N)$, each coordinate computable by at most $2^{2k}$ monotone gates. Suppose a monotone output accepts $H(Y)$ and rejects $H(Z)$ almost surely. Equivalently no positive image is contained in a negative image, since one can take the upward closure. We even allow the actual positives to be **below** $H(Y)$ and the actual negatives **above** $H(Z)$ in couplings. These changes preserve the separation of the two images and can only increase the weight difference. Write
\[
 W=\mathbb E|H(Z)|-\mathbb E|H(Y)|,\qquad C=2^{16},\quad k\ge2^{16},\quad 1\le N\le2^{2k} .
\]

**Theorem 1.** For integer $k$ in the stated range the following bounds hold.

1. $m\le k^8$, $2^{-43}/k^2\le\beta\le 2^{-43}/k$, $\Pr[S\subseteq Y]\le3\beta^{|S|}$ for $|S|\le2k$, and $Z$ is unbiased and $404k$-wise independent. Then $W\ge k/(C\beta)$. For the span laws of §5 this is $2^{-61}m$.
2. Use the [polynomial graphs in §§2.2 and 7.1 of *Near-Optimal Negation Bounds for CLIQUE*](https://github.com/mkanat/axioms/blob/425fa3d2d538fab1f27b96dcc3d9458b5f0598f4/complexity/clique/negations_for_clique.md). For an integer $\ell$ put
\[
 h=\lfloor\log\ell\rfloor+14,\quad v=3+\lceil\log(24\ell(h+\lfloor\log h\rfloor))\rceil,\quad
 Q=2^v,\quad M=2\ell v,\quad m=MQ .
\]
Take any $2^{16}\le k\le\ell$ satisfying the numerical conditions of case 1 on $m,\beta=1/Q$, with $M<Q$ and $M\ge10k$. Then $W\ge m/(4C)$.

In case 2 the positive is the graph of a uniform polynomial of degree $<2\ell$ at $M$ distinct field elements of $\mathbb F_Q$. Here $Q=\Theta(\ell\log\ell)$ and $v=\log\ell+\log\log\ell+O(1)$ directly from rounding, so $M<Q$ eventually. At up to $2\ell$ distinct rows the values are independent uniform by interpolation. Conflicting requests in a row are impossible. Thus $\beta=1/Q$ works. Even $k=\ell$ satisfies the numerical hypotheses eventually since $Q/\ell\to\infty$ and $Q/\ell^2\to0$. This allows $4^\ell$ gates per encoded bit and $N\le4^\ell$. The first admissible length for that choice may be extremely large. The probe also uses $k=\lfloor\ell/2^{44}\rfloor$ for smaller finite examples. Draw $X$ with independent density $1/4$. If it contains any such graph replace it by the empty set to form $Z$. The probability of replacement is at most $Q^{2\ell}4^{-M}=2^{-M}$.

A component can be chosen by arbitrary shared random side information, including all earlier blocks. Condition first. Each resulting pair must use the same map and the indicated laws, with support correctness for its label. There is no injectivity assumption and no restriction to projections, disjoint images, a single global code or a common order of logical variables. For a directed test transfer by composition one must separately budget the encoding gates, e.g. $s+\operatorname{size}(H)\le2^{2k}$ for a shared DAG. The obstruction requires only the individual size bound.

**Two auxiliary estimates.** Below $\eta=2^{-10k}$, $\theta=1/128$, and $\pi$ is the product law of density $\theta$. Write $\nu$ for the unmodified negative law, either the boundedly independent $Z$ or the product $X$ above. A monotone DNF is a family of terms, accepting a set containing at least one term. Width is the maximum term size.

* Each $H_i$ has a monotone DNF $D_i$ of width $<k$ with $\Pr_Y[H_i>D_i]\le\eta$ and $\Pr_\nu[D_i>H_i]\le\eta$. Moreover $\delta_{2^{2k}}(Y,Z)\le 2^{-6k}$ in both cases.
* For boundedly independent $\nu$ and any $b$ such DNFs,
\[
   \pi[D_1=\cdots=D_b=1]\le
   2\nu[D_1=\cdots=D_b=1]+2b\,2^{-490k}.                         \tag{2}
\]
The second estimate goes from **small joint success on the negative law to small joint success on product inputs**. A one-DNF upper bound on the negative miss probability does not by itself establish (2). Section 4 proves both estimates.

### 2.1. Charging one encoded bit

For any width-$<k$ DNF $D$, write $p=\Pr_Y[D=1]$, $q'=\Pr_\nu[D=1]$, $r=\pi[D=1]$, $L(r)=\log(1/r)$. Set the product $pL(r)$ to zero if $p=0$. We claim
\[
        q'-p\ge-\eta,\qquad
        p L(r)\le C\beta(q'-p+\eta)+\eta.                         \tag{3}
\]
The factor $\beta$ is essential. An entropy bound that pays a logarithm per sparse one would lose a factor here.

We use the following product hitting fact (Sheshadri v2, Theorem 7, proved in §4). For $0<b<1$ and $0<\alpha\le1$, if a distribution on terms of size $\le w$, $w\ge1$, has $\Pr[S\subseteq T]\le R^{-|S|}$ for every $S$, a product set of density $b$ contains some term in its support with probability at least $1-\alpha$ provided $R\ge(256/b)\log(2w/\alpha)$.

Assume $p>0$. On $Y$ hitting $D$ choose its first hit term $T$. For any subevent of mass $p_*$ of this event, use the conditional law of $T$ and maximize $R^{|S|}\Pr[S\subseteq T]$ at $S=U$, $c=|U|$. The empty set gives one. Thus
\[
 p_*\le 3(R\beta)^c,\qquad
 \Pr[S\subseteq T\setminus U\mid U\subseteq T]\le R^{-|S|}
 \quad(S\cap U=\varnothing).
\]
The first bound uses $p_*\Pr[U\subseteq T]\le\Pr[U\subseteq Y]$ under the indicated conditioning on the left. The second bound follows by comparing $U\cup S$ with $U$. When $R$ suffices for the hitting fact at density $\theta$ and error $\alpha$, this gives
\[
 r\ge 2^{-7c}(1-\alpha),\qquad q'\ge 4^{-c}(1-2\alpha-2^{-370k}).     \tag{4}
\]
Indeed, condition on $U$ present. For independent $X$ use product domination. Conditioning bounded independence costs at most $c$ coordinates, leaving at least $202k$-wise independence. The one-DNF miss estimate in §4 applies to the residuals. In the unbiased case one may replace $4^{-c}$ by $2^{-c}$.

We use $-\log(1-z)\le4z$ for $0\le z\le1/2$, by bounding the derivative. First use $R=2^{20}k$, $\alpha=2^{-12k}$, $p_*=p$. If $c>0$, $p\le3(2^{-23})^c<q'/2$. If $c=0$ then $q'\ge1-\eta$ and $L(r)\le4\alpha$. This proves the first inequality of (3) and the second whenever $p\ge1/8$.

Now $p<1/8$. Use $R=2^{20}\lceil\log k\rceil$, $\alpha=k^{-12}$, $\tau=R\beta$. Both choices of $R$ satisfy the hitting hypothesis with $w=k$. We have $\tau^2\le\beta/8$ since $\lceil\log k\rceil^2\le k$. If $c\ge2$, then $L(r)\le7c+1$ and
\[
    p L(r)/q'\le6(7c+1)(4\tau)^c\le1440\tau^2\le180\beta .
\]
Here the bound decreases from $c=2$, and $p\le q'/2$. If $c=0$, $L(r)\le4k^{-12}$ and $q'-p\ge1/2$. If $c=1$, then $q'-p\ge1/10$ and $L(r)\le8$. This suffices if $p\le6\tau^2$.

Otherwise repeat the maximization on the remaining hits while their original mass exceeds $p/2$. A core of size at least two is now impossible. An empty core gives $L(r)\le4k^{-12}$ as before. For a singleton, record the vertex and remove all remaining chosen terms containing it. This removes mass at most $3\beta$ and the vertex cannot occur again. If no empty core intervenes, the number $d$ of distinct recorded vertices satisfies $p\le6d\beta$. Each has conditional product miss probability at most $\alpha$ when present. Consequently
\[
                 1-r\le(1-\theta)^d+d\theta k^{-12}.
\]
For $d\le128$, $pL(r)\le 6\cdot128\cdot8\beta$. For $d>128$, $r\ge1/2$ since $d\le m\le k^8$. Using $L(r)\le4(1-r)$ and $d(1-\theta)^d\le1/\theta$ gives
\[
 pL(r)\le24\beta/\theta+4\theta k^{-4}\le(3072+64)\beta .
\]
The last inequality uses the lower bound on $\beta$. These estimates and $q'-p\ge1/10$ prove (3) with the stated $C$.

### 2.2. From a separated image to a large sum of costs

Apply (3) to the approximants with parameters $p_i,q'_i,r_i$. The two approximation errors and the possible repair give
\[
             \sum_i p_i L(r_i)\le C\beta(W+4N\eta)+N\eta.           \tag{5}
\]
In fact $q'_i-p_i\le\mathbb E[H_i(Z)-H_i(Y)]+2\eta+\Pr[X\ne Z]$, with the repair term zero in the first case and $\le\eta$ in the second.

Except on mass $\le N\eta$ of $Y$, all ones of $H(y)$ are ones of $D(y)$. Fix such a $y$ in the support, put $J=\{i:H_i(y)=1\}$. On every negative image some coordinate in $J$ must be zero, by monotonicity of the output. Under any product law, simultaneous success of increasing events has probability at least the product of their probabilities. For two events, condition on the last bit and induct. The remaining covariance of conditional means is the bit variance times the two nonnegative increments. Iterate for any number of events.

In case 1, $\nu[\bigwedge_{i\in J}D_i]\le N\eta$. By (2) and product correlation,
\[
         \prod_{i\in J}r_i\le 2N\eta+2N\,2^{-490k}\le 2^{-6k}.
\]
Thus the corresponding sum of logarithms is at least $6k$. Average over good $y$ to obtain $\sum_i p_i L(r_i)\ge(1-N\eta)6k$. Equation (5) proves the first bound.

In case 2, keep the **exact** $H_i$ on $X$. Their simultaneous success on $J$ requires repair, so $\prod_{i\in J}\Pr_X[H_i=1]\le2^{-M}$. Each factor is at least $r_i-\eta$ by product domination and approximation. Since $D_i(y)=1$, $r_i\ge2^{-7k}$. The extra cost of using $r_i-\eta$ instead of $r_i$ is at most $4\cdot2^{-3k}$ in the logarithm, by $\eta/r_i\le2^{-3k}$ and $-\log(1-z)\le4z$ for $0\le z\le1/2$. Therefore $\sum_i p_i L(r_i)\ge(1-N\eta)(M-4)$ and (5) gives $W\ge M/(4C\beta)$. Using the exact gates on this side preserves the full exponent $M$ even when the gate approximation error is much larger than the repair probability. This completes the proof of Theorem 1 subject to §4.

## 3. Packing stages, including mixed labels

**Theorem 2.** Let every conditional pair in (1) be a mixture of components as in Theorem 1, allowing different scales. Denote the component lower bound on the weight increase by $w$ and its mean at stage $i$ by $w_i$, averaging over labels too. For any test size $s$, the cost $E$ of this particular list satisfies
\[
             \sum_i w_i\le N\left(1+\sum_{i=1}^{B-1}
                  \delta_s(Q_{i-1},P_i)\right)\le N(1+E).         \tag{6}
\]
Indeed a bridge can lower expected weight by at most $N\delta_s$ by summing the $N$ individual wire tests. Sum the stage increases and bridge changes. The endpoint increase is at most $N$. For a scalar single pair of mean charge $w$ the reverse test advantage is at least $w/N$, so its $\Psi_s$ objective is at least $(B-1)w/N$.

In particular $E<1$ forces $B<2N/\min w_i$ when the minimum is positive. With $k\ge(\log N)/2$ per component this gives $B=O(N/\log^2 N)$ in case 1, since $\beta\le2^{-43}/k$. In case 2 it gives $B=O(N/(\log^2 N(\log\log N)^2))$. Even the **fraction** of the total $B$ units of mass that can have a given charge $w_0$ or larger is at most $2N/(Bw_0)$ when all other components are of the stated types. For other conditional pairs that themselves have small directed cost, their weight increase is bounded below by minus $N$ times that cost by wire tests. This last observation applies before any uncharged mixing that could hide such costs.

To see sharpness for either homogeneous source, let $K=\lfloor N/m\rfloor\ge1$ and take the OR of $K$ disjoint copies of the separating source predicate, zero on the empty set. Use independent negatives in the prefix, the current positive or negative in block $i$, and empty future blocks. Conditional on the prefix these are projections as in Theorem 1. The bridges cost zero. For $s\le 2^{2k}$ the within-stage cost is at most $2^{-6k}$ by freezing the prefix. Any $B\le K$ gives $E\le B2^{-6k}<1$. Taking the largest such power of two loses less than a factor two in count. For $\Psi_s$, average these $B$ stages. The reverse advantage is at most $1/B$, so the objective is at most $B2^{-6k}+1-1/B<1$. The same construction with one separate output per block gives (1) by changing labels. The span instance can be supplied to an explicit target with $O(m)$ extra bits as in §5. The graph predicate is monotone and has a certificate consisting of the polynomial. These examples show matching orders in (6) as $N/m$ grows, with $N\le2^{2k}$.

As a further consequence a restriction into one Hamming window of width $w'$ costs $w'\ge w$ even when only the **two distributions** land in the window. The same holds if all positives have weight at least $a$ and all negatives weight at most $a+w'$. No other points of the source cube need land there. In particular monotone preprocessing followed by threshold selection, or relabeling and superposing induced matchings, cannot evade this consequence as long as the conditional image hypotheses hold. Showing only that the target has many hard windows would not give the converse of (6).

## 4. Proofs of the distribution estimates

The estimates below use the arguments of [Sheshadri v2](https://arxiv.org/pdf/2608.07611v2), Lemma 6, Theorems 7–8, Lemmas 9–10 and 14–16. We give details to make explicit the simultaneous estimate (2), the product variant and the constants. In particular our partition in (2) is over **different DNFs**. No assertion of independence of their outputs is needed.

### 4.1. Product hitting

Call a weighted family $R$-spread when the mass of terms containing each set $S$ is at most $R^{-|S|}$, including $S=\varnothing$. For terms of size $<2j$ and an independent sample $V$ of density $b_0=64/R<1$, for each term $T$ choose a smallest $U\subseteq T$ for which $V\cup U$ contains some current term. The expected mass with $|U|\ge j$ is at most $16^{-j}$. Indeed put $Z'=V\cup U$. Minimality gives $V=Z'\setminus U$ and $U$ lies in **every** term contained in $Z'$. For a given $Z'$ there are at most $2^{2j}$ choices by fixing its first term. Relative to the probability of $Z'$ the sample probability costs at most $b_0^{-|U|}$, while possible source terms carry mass at most $R^{-|U|}$. Summing gives $4^j64^{-j}$.

For initial mass one and width $\le w$, put $a=\lfloor\log w\rfloor+1$, $t=\lfloor\log(1/\alpha)\rfloor+1$. At $j=2^{a-1},\ldots,2,1$ in descending powers, try up to $\lfloor t/j\rfloor+2$ fresh samples until mass at most $1/(4j)$ has $|U|\ge j$. A trial fails with conditional probability at most $4j16^{-j}\le2^{-j}$ by Markov. A failed stage costs at most $2^{-t-j}$, summing to $\le2^{-t}$. On success discard the long fragments, retain the others with their weights and replace their terms by $U$. Spread persists by containment and total discarded mass is at most $1/2$. At the end some empty fragment survives. Tracing back, the union of samples contains an original term. Preallocate all trials. Their union is product of density at most $128(t+a)/R\le b$ under the hypothesis in §2.1. This proves the stated hitting fact.

### 4.2. A simultaneous transfer for bounded independence

Let $X$ have unbiased $202L$-wise independent bits, $L\ge1$. On an independent product input $V$ of density $1/128$ put $z_i=1$ on present bits and $-1/127$ otherwise. Write $\xi_i=2X_i-1$ and use subscripts $S$ for products. For an event of indicator $f(X)$ supported on the misses of a width-$\le L$ DNF $D$, form
\[
 P_f(z)=\sum_{|S|\le100L}\mathbb E[f\xi_S]z_S .
\]
Its squared coefficient norm is at most $\mathbb E f$ by orthonormality of the sign products through degree $101L$ (subtract the orthogonal projection from $f$ and square). Its product second moment is no larger since $\mathbb E z_S^2=127^{-|S|}$. The same coefficient formula and norm estimate apply to any indicator. Support on misses gives an additional cancellation. On a hit $W\subseteq V$ of $D$, the terms with $|S\setminus W|\le99L$ cancel. For each contributing $X$ toggle an index of $W\setminus X$ in $S$, multiplying the term by $-1$ without leaving the cutoff.

For any polynomial with coefficients $a_S$ through degree $101L$, the part with $|S\setminus W|>99L$ has second moment at most
\[
             \Lambda\sum_S a_S^2,\qquad \Lambda=2^{-490L},
\]
even for $W=W(V)$ of size at most $L$. Indeed expand the indicator as a sum over $T\subseteq S\cap W$ by subset inversion. The coefficient of $T$ is $\sum_{J\subseteq T}(-1)^{|T|-|J|}[|S|-|J|>99L]$, zero for $|S|\le99L$ and bounded by $2^{|T|}$. Sum the resulting polynomials indexed by $T\subseteq W$. Squaring costs a factor $2^L$ by Cauchy–Schwarz, then enlarge the sum of squares to all $|T|\le L$. Orthogonality for each fixed $T$ gives another factor $2^{2L}$, at most $2^{101L}$ subsets per $S$ and $127^{-99L}$ from the moments. Their product including the first factor is $\le2^{-490L}$.

In particular $\mathbb E_\pi[1_D P_f^2]\le\Lambda\mathbb E f$ by choosing a hit when available. Taking $f=1-D(X)$ and splitting $\mathbb E_\pi P_f=\mathbb E f$ over misses and hits, Cauchy–Schwarz gives
\[
 \Pr[D(X)=0]\le 2\pi[D=0]+2\Lambda .                              \tag{7}
\]
For (2) partition the sample space into simultaneous success $f_0$ and the events $f_j$ of first missing $D_j$, $1\le j\le b$. The sum of the polynomials is identically one by linearity and the zero sign moments. On simultaneous product success, square this identity using $(x+y)^2\le2x^2+2y^2$ for $P_{f_0}$ and the rest. Integrating costs at most $2\mathbb E f_0+2b\Lambda\sum_{j>0}\mathbb E f_j$. This proves (2) with $L=k$. The identity uses one common negative law for all coordinates.

For the gate compression below we also give the version with an extra requirement $G(X)=1$, for a DNF $G$ of width $\le L$. Put $f=G(X)(1-D(X))$. On $f=1$ choose a hit $U=U(X)$ of $G$ and take it empty elsewhere. Replace the coefficients by
\[
      a_S=\mathbb E[f\xi_S\,127^{|S\cap U|}1_{\{|S\setminus U|\le100L\}}].
\]
Their squared norm is at most $2^{118L}\mathbb E f$. To verify, expand the factor after $\xi_S$ by subset inversion on $S\cap U$. Each coefficient for $T\subseteq S\cap U$ is bounded by $(1+127)^{|T|}$. Squaring the sum over $T$ costs at most $2^{101L}$. For fixed $T$ sum the squared correlations with $f1_{\{T\subseteq U\}}$ by orthonormality, then sum over $T$, counting at most $2^L$ subsets of the chosen $U$. Thus $2^{101L}128^{2L}2^L$ suffices. On a product miss of $G$ the polynomial vanishes by toggling an index in $U\setminus V$. On a hit of $D$ the earlier cancellation works because the toggled index is outside $U$ and all the paired terms have degree $\le100L$. Splitting the mean as in (7) now gives
\[
 \Pr[G(X)>D(X)]\le 2^{118L+1}\pi[G>D]+2^{-370L}.                   \tag{8}
\]
In detail, with $K=2^{118L}$ the mean $\delta$ is at most $\sqrt{K\delta}\,(\sqrt{\pi[G>D]}+\sqrt{\Lambda})$. This proves (8), including the zero case.

### 4.3. Why every coordinate has the required approximant

Take $R=2^{25}k$. For a family of $i$-element terms, $1\le i\le2k$, choose a maximal subfamily with at most $R^{i-|U|}$ terms containing each $U$ of size $\le i$. Replace the original family by all $U$ attaining equality. Every term contains such a core, since chosen terms themselves are tight and adding an omitted term would exceed some integer capacity. Counting incidences gives at most $\binom ij R^j$ cores of size $j$. Above any core the uniform residuals of chosen terms are $R$-spread by dividing capacities.

For a product sample of density $b=1/128$ or $1/4$ write it as $V_1\cup V_2$ from independent samples of densities $b/2$ and $b/(2-b)$. Given the union, each present bit is independently in $V_1$ with probability $1/2$. If a core is present and every original term missed, the first such core survives in $V_1$ with probability at least $2^{-2k}$. Conversely, choose a core using $V_1$ alone when possible. By §4.1, $V_2$ misses its residual family with probability at most $2^{-360k}$, since $256\cdot255\log(4k\,2^{360k})\le R$. This bounds the product gain by $2^{-358k}$. For unbiased $404k$-wise independence apply (8) at $L=2k$ to the core and original DNFs. In either case the gain is at most $2^{-90k}$.

Start with exact input and constant DNFs. At OR take the union, at AND all unions of one term per input. Keep empty terms and compress the other terms separately by size as above. Delete cores of size $\ge k$. This gives width $<k$ for the next gate, and intermediate width at most $2k$. On $Y$ a local loss needs a deleted core, with probability at most
\[
    3\sum_{i=1}^{2k}\sum_{j=k}^i\binom ij(R\beta)^j
           \le 3\cdot2^{2k+1}2^{-18k}.
\]
On $\nu$ a gain costs at most $2k\,2^{-90k}$. Union bound over $\le2^{2k}$ gates gives both errors $\le\eta$. If no local error in the relevant direction happens, induction in the DAG gives the required inequality at every gate. This counts shared gates once. Apply $q'-p\ge-\eta$ from (3) and add the two errors and at most $\eta$ for repair. This proves the directed gap claimed in §2 without assuming that the recoded coordinates are themselves spread or independent.

## 5. Explicit targets and NOT counts

### The source

For integer $\ell\ge60$ set $a=2^\ell$, $m=a^2$, $r=a\ell$, $k=a/2^{44}$, $t=2a$. These are [Sheshadri v2, (27), Lemmas 15–16](https://arxiv.org/pdf/2608.07611v2#page=25). For a binary Toeplitz $r\times m$ matrix $A$ and nonzero $b$, use
\[
          g(S)=[b\in\operatorname{span}_{\mathbb F_2}\{A_i:i\in S\}].
\]
Here $A_i$ denotes column $i$. There exists a choice admitting the laws in Theorem 1 with $\beta=t/m=2^{-43}/k$, positives of size $t$ and negatives of mean size $m/2$.

For completeness choose the diagonals and target by independent fair bits. For any nonzero vector $y$, $Ay$ is uniform by revealing rows in order, since the first nonzero position of $y$ gives a fresh last diagonal index in each row. The chance that $b$ and some at most $404k$ columns are dependent is at most $2m^{404k+1}2^{-r}$ by union over nonzero relations. For $|S|=j\le2k$ count weight-$t$ solutions of $Ay=b$ containing $S$. Their mean is $\mu_j=\binom{m-j}{t-j}2^{-r}\ge(a/2)^{2a-j}2^{-r}\ge2^{r/2}$ by the product formula for binomial coefficients and $j\le a/4$. Distinct candidates satisfy both equations with probability $2^{-r}\Pr[A(y+y')=0]=2^{-2r}$, so the variance is at most the mean. By Chebyshev the chance of any deviation greater than half the mean is at most $4m^{2k+1}2^{-r/2}$. Each failure bound is $<1/4$ since $2\ell(404k+1)\le r/2-5$. Fix a good choice. A uniform solution of the indicated weight has inclusion probabilities at most $3\mu_j/\mu_0\le3(t/m)^j$. For $Z$ take all columns killed by a uniform linear functional sending $b$ to one. Extending the short independent sets together with $b$ to a basis gives the required independence and unbiasedness. This proves existence, and §4 proves the gap.

### One family for every fixed size exponent

Let $F=\lceil\log(N+1)\rceil$, $U=2^{100}F^2\lceil\log F\rceil$. The fixed multiplier allows finite checks with the large constants in the span theorem. Reserve $F$ selector bits. Use each scale $\ell\ge60$ with $m\le U$ and room in the other $N-F$ bits for a code of $2(m+2r)$ bits and at least one block of $m$ bits. There are at most $F$ such scales by $m\le N$. At each scale use the first $2(m+2r)$ nonselector bits for a code and then
\[
                 K=\left\lfloor\frac{N-F-2(m+2r)}m\right\rfloor
\]
full blocks. The layouts at different scales reuse the same bits. Use consecutive pairs $10,01$ for zero and one. The first $m+r$ pairs code the diagonal seed, the last $r$ the target. Entry $(i,j)$ reads index $m-1+i-j$ with zero-based indices, leaving one spare seed bit.

For each scale and block output its selector AND the following answer. Accept if any code pair is $11$, otherwise reject if any is $00$, otherwise test span on the block. A valid code can strictly increase only by creating $11$. Adding availability never spoils span. This proves monotonicity. Elimination over $\mathbb F_2$ and all indexing take polynomial time. There are polynomially many outputs. Use a constant zero when there are none. This defines the **system**. Its OR defines the **scalar**. These are close variants of Sheshadri §11.1 with a shared code and a scale cutoff. Each system output depends on at most $1+3m+4r\le1+7U$ inputs. The inverter of §6 thus proves the separate upper bound stated in the introduction.

Fix a scale and set its selector to one and the others to zero, coding a good instance. The stage list of §3 witnesses (1) on either target at $B\le K$ and $N\le 2^{2k}$. In particular $L_D>2^{2k}$ there, where $L_D$ is the minimum exact size. Full-block vectors also illustrate why with different labels a bridge comparing the same output on both sides would be inappropriate.

For worst-case error at most $\rho$ on each requested bit (also implied by whole-vector error at most $\rho$), let the circuit be drawn independently of the input with size $\le2^{2k}$ and NOT count $\le D$ on each tape. For the actual, possibly wrong output $C_j$, the cuts from §1 satisfy $\sum_{h=0}^{B-1}G_{hj}=u+C_j$ pointwise. Freeze a tape. The directed gap thus bounds the difference of expectations of $u+C_j$ within each stage by $B2^{-6k}$. The rank $u$ is nondecreasing on comparable points since its first differing bit must rise. The free bridges telescope the rank increases to at most $B-1$. Sum over all $K$ stages and average over tapes to get
\[
             K(1-2\rho-B2^{-6k})\le B-1.                          \tag{9}
\]
In particular at error $1/3$ every fitting scale satisfying the size cap gives the integer bound
\[
          D\ge \left\lceil\log\frac{1+K/3}{1+K2^{-6k}}\right\rceil.
\]
[Sheshadri v2, Theorem 17](https://arxiv.org/pdf/2608.07611v2#page=30) for a scalar disjunction of disjoint copies of $g$ with $g(0)=0$ and directed advantage $\le\eta'$ at the size cap gives the sharper $K(1-2\rho-\eta')\le B-1$ by freezing at the prefix transcript. We use (9) so the label change is explicit.

For fixed $A>0$ use the least power of two $k\ge\max(2^{16},(\lceil A\rceil+1)F)$. Then $\ell=44+\log k$, $m=2^{88}k^2=\Theta_A(F^2)$ fits eventually, and $K=\Theta_A(N/F^2)$. If $B>N$ the asserted NOT bound holds already. Otherwise $B2^{-6k}\le2^{-5k}$ and (9) gives $B>K/4$ for $\rho\le1/3$. This proves the all-length fixed-degree result. Explicitly, for a diverging integer $h\le\lceil\log F\rceil$ one can choose the largest $m=4^\ell\le F^2 h$ in this same family. For all sufficiently large lengths it exceeds $F^2h/4$, so at $2^D\le N/(16F^2 h)$ the size is greater than $2^{2^{-44}F\sqrt h}$ for all large $N$, also at error $1/3$ since $K\ge N/(2m)$. Here $k\ge F$ eventually. This is a **single superpolynomial bound** at $\lfloor\log(N/(16F^2 h))\rfloor$. A fixed $O_A(1)$ in the fixed-degree statement must not be held universal when $A$ grows.

For a monotone NP-complete scalar, on two control bits $10$ use the scalar on the remaining $N-2$ bits, on $01$ test encoded circuit satisfiability, on $00,11$ use zero, one respectively. Use the same pair defaults on the SAT branch, discarding any unpaired final bit. Decode $1^d0w$ with $|w|=d$ and ignored suffix as a circuit description $w$, rejecting malformed strings. This branch is monotone because distinct valid codewords are incomparable. Membership follows by guessing an assignment. For hardness unroll any fixed polynomial-time NP verifier with the instance hardwired and the certificate free. One row of tape symbols with head and state markers per time step suffices on a polynomial tape bound. Each next cell uses a fixed truth table of three neighboring cells, with halting states made stationary. Thus a circuit description is constructible in polynomial time and pair encoding it gives a many-one reduction. Restriction to $10$ preserves the lower bound with $N-2$ in place of $N$ (increase the fixed degree by one if necessary). Small lengths without controls may be set to zero.

## 6. Which thresholds are actual upper bounds?

**Complete layers.** Given a decreasing list of length $2^D-1$, split it into $(U,c,V)$ with equal halves around $c$. Put $p=\neg c$, recursively invert $Z=V\vee(U\wedge p)$ and return $(p\wedge\bar Z,p,p\vee\bar Z)$ componentwise. For $c=0$ one has $V=0,Z=U$, and for $c=1$ one has $U=1,Z=V$. With empty base this costs $D$ NOTs and linear size. Pad shorter lists with zeros. Sorting $n$ bits by adjacent insertion uses $O(n^2)$ AND/OR gates (compare to OR, AND). Given complementary sorted bits, reverse each comparator $u,v\mapsto h=u\vee v,l=u\wedge v$ using $\bar u=\bar h\vee(v\wedge\bar l)$ and $\bar v=\bar h\vee(u\wedge\bar l)$, as checked on the four inputs. Hence all input complements are available with $F$ NOTs in polynomial size, and maintaining both polarities of ordinary gates by De Morgan suffices for any number of outputs. At a known weight the sorted complements are constants. Equivalently $\neg x_i=[|x_{-i}|\ge |x|]$ with the right threshold fixed to the promised weight.

On $b$ specified complete layers with polynomial ordinary logic per layer, invert the $b-1$ separating weight thresholds and select the appropriate single-layer simulations. This uses $\lceil\log b\rceil$ NOTs. For genuine simultaneous input complements this is exact, since a chain through all $b$ layers has $b-1$ falls, and the transcript must strictly increase at each one.

**Windows.** For a monotone $f$ of ordinary size $s$ write $T_a=[|x|\ge a]$ and $W_{a,c}=T_{c+1}\vee(T_a\wedge f)$, width $w=c-a$. A monotone DAG of size
\[
         O(s+N^2+1)\sum_{j=0}^{\min(w,N)}\binom Nj                 \tag{10}
\]
suffices. At a set $S$ fixed to zero use the analogous function on remaining variables with upper endpoint $c-|S|$ and the same lower endpoint. Stop at width zero using the layer simulation and guards, or when no variables remain. At each parent, replace each remaining negative literal $\neg x_i$ in the dual-rail core by the child for $S\cup\{i\}$. This child is between the two cofactors of the **guarded** parent at $i=0,1$. The lower inequality uses the earlier upper default and the upper inequality uses monotonicity and the extra one at $i=1$. On a true input all needed negative ones are preserved, on a false one all needed negative zeros are preserved. The implementation is increasing in the substituted wires, giving equality with the guards retained. Memoizing by $S$ gives (10). This is the argument of Kardeş Lemma 5.1 and Seam 38G (`022234effce9`, `seam_38g_middle_slice_monotone_circuits_p_vs_np/SEAM_REPORT.md` §III).

The minimum possible maximum width of $B$ consecutive regions covering the cube is $\lceil(N+1)/B\rceil-1=\lfloor N/B\rfloor$, by counting and equal partition (allow unused regions). Invert their separating thresholds once and select the answers for all outputs. Even injecting the inputs into a new window by arbitrary $D$-NOT preprocessing cannot reduce this width. On a saturated chain some fixed transcript run has length at least $\lceil(N+1)/B\rceil$. The encoding there is increasing and injective. Conversely for region starts $a_i$ beginning at zero, append $a_i-a_{i-1}$ copies of $\neg T_{a_i}$ for each later start. A weight in region $i$ becomes the last start plus its offset in region $i$. This attains the bound.

The dual consequence holds for label mixtures too. If all $W_{a,a+w}$ for every output and $-w\le a\le N$, and all weight thresholds, cost at most $s$ monotonically, sum the $N+w+1$ windows. On positives this sum is $|x|+w+1$, on negatives $|x|$. Sum their directed inequalities at each stage and use wire tests on the bridges as in (6). This gives
\[
                   B(w+1)\le N+(N+w+1)\Delta_s .
\]
The exact balanced partition and (10) yield a polynomial circuit at $D=F-c$ for every **fixed** positive integer $c$ for any polynomial-output monotone P/poly family. In fact $D=\lceil\log N\rceil-c$ also works, since $N/2^D\le2^c$. If the indexed language of a polynomial list is in NP and $\mathrm{NP}\subseteq\mathrm{P/poly}$, fixing the index gives ordinary polynomial size jointly. Thus a non-polynomially bounded size at any such fixed saving would refute that inclusion for lists as well as scalars. Conversely if NP is outside P/poly, the NP-complete example cannot have ordinary polynomial circuits by composition with the reductions just given. All its NOT budgets are feasible. This converse concerns failure of a polynomial bound, with no almost-everywhere claim.

**Independent blocks.** With $K\ge B$ independent full $m$-bit blocks on disjoint wires, $Bm\le N$ exactly. For $m=O(\log N)$ their full monotone DNFs together have polynomial size, even with a polynomial monotone combiner. At $m/\log N\to\infty$ there exist monotone block predicates of superpolynomial size by counting. Freely label a middle layer with monotone defaults, giving $2^{\binom m{\lfloor m/2\rfloor}}$ choices with $\binom m{\lfloor m/2\rfloor}\ge2^m/(m+1)$. At size $s=2^{\lfloor m/2\rfloor}$ at most $(m+s+2)(2(m+s+2)^2)^s$ padded circuits are possible, whose logarithm is $O(ms)$, eventually smaller. For any hard block $g$, exact computation of its disjoint OR with $K\ge B$ and size $\le s$ would compute $g$ monotonically within that size. Starting at a rejecting prefix with $u\ge i$, every positive in the next block has $G_i=1$ with the suffix zero. If $G_i$ computes no such separator, some negative has $G_i=1$, hence $u\ge i+1$. Iterate to $B$, a contradiction. This proves sharpness for the abstract disjoint construction without explicitness. It locates $\log N-\log\log N$ up to fixed-degree constants. The stronger source-specific ceiling in (6) survives even arbitrary overlap. Neither width counting nor the DNF argument bounds arbitrary decision circuits at a growing saving from $F$.

## 7. Comparisons and limits

* [Kardeş v1](https://arxiv.org/pdf/2612.00464v1) ([ECCC TR26-354](https://eccc.weizmann.ac.il/report/2026/354/)), Theorems 1.1 and 1.2(i), give $\log N-(4+\epsilon)\log\log N$ for explicit monotone P for each fixed $\epsilon>0$ and $\log N-(2+o(1))\log\log N$ for an explicit monotone NP-complete family, for polynomial size and all large lengths. Theorem 1.2(ii) uses **vertices** $n$ for ceiling half-clique, giving $\log n-(4+\epsilon)\log\log n$. Theorems 1.3 and 5.2 concern $\lceil\log N\rceil-c$ for monotone P/poly. Section 6 above proves the extension to systems. The coefficient two for P and bounded remainder for NP-complete here use the span construction of Sheshadri v2.
* [`mkanat/axioms`, *Near-Optimal Negation Bounds for CLIQUE*, Theorems 1–2](https://github.com/mkanat/axioms/blob/425fa3d2d538fab1f27b96dcc3d9458b5f0598f4/complexity/clique/negations_for_clique.md#L34-L67) give $\log N-2\log\log N-2\log\log\log N-O_d(1)$ for $N=\binom n2$ edge bits, threshold $\lceil n/2\rceil$ and size $\le n^d$. The randomized version subtracts $\log z$ for a yes/no acceptance gap at least $1/z$, integral $1\le z\le n^d$, so $z=3$ suffices at error $1/3$. Their §9 treats disjoint wires. Equation (6) explains a limitation even with monotone gate recoding of those laws. Both linked repository papers are pinned to `425fa3d2d538`.
* [Sheshadri v2](https://arxiv.org/pdf/2608.07611v2), Theorem 5, already gives $\log N-2\log\log N-O_A(1)$ for either rounding of half-clique and a single monotone logspace-uniform $\mathrm{NC}^2$ family at size $\le N^A$ for fixed $A>0$, including error $1/3$. Section 5 above does not improve that bound or claim a new graph projection. Proposition 19 there obstructs width-$<k$ approximation on $k\le n=o(k^2)$ source bits with $\Pr[|Y|\ge k]\ge1/2$ and unbiased $2k$-wise independent negatives. Seam 38G §IV tests cylinders on active coordinates to obstruct small weight gaps under specified approximation errors. Here even a target law with no independent cylinders is covered if it comes from the separated images of §2. In our derivation the bound on the sparsity ratio $R\beta\le 2^{-18}$ in §4.3 leaves enough room to take a union bound over $2^{2k}$ gates. Lemma 16 in the source states $2^k$ gates. The short DNFs are used on the source side, where the approximation **succeeds**.
* The remaining fixed-degree distance to $F$ is $2\log\log N+O_A(1)$, and to the disjoint-block counting limit it is $\log\log N+O_A(1)$. The extra $-\log h$ in the explicit superpolynomial version of §5 can diverge arbitrarily slowly with a computable scale choice within the given range. At any fixed $F-c$ the unconditional P upper bound rules out a P example. For NP the separation remains open. Theorem 1 leaves open arbitrary pairs chosen by minimax, labels depending on the sample without conditional validity, encodings without the stated directional bounds, and new distributions outside its hypotheses. A proof past coefficient two must avoid relying entirely on these particular recoded pairs. Theorem 2 does not rule out such a proof.

## 8. Finite audit

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_45r_monotone_negation_cliff_via_duality/probe_seam45r.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B rhofloor/sketches/blueprints/seam_45r_monotone_negation_cliff_via_duality/probe_seam45r.py)
```

Both commands exited zero with identical standard output, SHA-256 `e5a6417f5fd3785789c026bf387d9a1adc9443a64dabf656f3b2002d84ea7928`, and empty standard error. All checks raise explicitly and use integers or exact fractions.

* For uniform even parity on nine bits the probe uses cutoff four and width two, with the corresponding unrounded remainder $2^{10}/127^2$. In each of three partitions the joint bound is strictly below one. It checks the coefficient and adaptive moment estimates, the identity at every product input, and 704 choices of a later hit term. One joint event requires all nine ones, of probability zero under the parity law and $128^{-9}$ under the product law.
* The six-column example from 38G on two blocks gives 146 wire, constant and one-gate tests. Both the displayed stage list and the averaged scalar pair have objective $2/3$. These are feasible values, with no claim that the minima equal them. Randomizing the block order gives a zero-cost bridge after forgetting labels while a fixed-label comparison has positive cost.
* On a two-row, two-symbol graph toy, enumerate all choices of four distinct nonconstant one-gate tests or wires. Among 121 separating maps, 120 are noninjective. Product correlation and the repair bound hold on every positive image. The minimum weight change is **negative**, $-175/64$. This is a control outside the sparsity regime, showing why mere monotonicity of an encoding cannot prove Theorem 1.
* The other loops check three successive singleton cores, 1,023 capacity constructions, 13,440 window sums over all four-bit monotone tables and 392 balanced partitions with the inverter. There are 25 nonempty span layouts with the actual selector and code overhead, five graph layouts and three additional graph layouts at $k=\ell$ using exact cancellation of common powers. Large tests verify arithmetic and room for full blocks. They do not construct the large matrices, enumerate the large circuits or certify the asymptotic proofs.
