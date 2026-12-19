# Seam 65X · Dependent intersections and certificates on the residual cube

Stage 1, Lane X. Base `d52e75a95e3fbb764251bd0a3f328f48415e9faf`. [Standalone finite replay](probe_seam65x.py). All logarithms are binary. All circuits, lists and choices can be nonuniform. These are paper bounds with finite checks.

**Results.** Both unrestricted questions remain open. I obtain the following replacements for the missing steps.

* At two the Toeplitz argument gives $n^{-2/5+o(1)}$ with **no joint independence test** under a bound on the probability mass of certain chains of intersections. Tests that become low rank inside an intersection are removed together. The bound covers the entire dependent zero-test example at the end of [64X Loop 3](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md), arbitrary sublists, parallel translates and an additional easy list. Even the full example defeats the old fractional test on that presentation. For every fixed prime a version using the product estimate gives $n^{-1/2+o(1)}$ at depth two under a related condition. There is no output-count hypothesis. Loop 3 gives a family with excessive chain mass.
* On the small cube I get a **global OR correlation bound** with a common list of almost $r$ arbitrary nonlinear scores. Each positive may use a different certificate consisting of a small constant fraction of the scores and a low-degree polynomial on **all** scores. There is no cost for describing the set of certificates. This also works inside a short intersection expansion with different scores at each node. One consequence is polynomial-decay isolation at $n^{3-\epsilon}$ De Morgan and $n^{2-\epsilon}$ full-basis leaves under a syntax condition on how private formulas use the scores. The proof counts neither private formulas nor answers to small subsets of readers. I give a saturation counterexample with actual polynomial-size formulas on uniform bits and a separate obstruction from majority.
* Each isolation construction here can use [64X Loops 5–6](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) simultaneously, with a linear cost in the total data and verifier work, a linear adaptive radius given a whole witness, and literal preservation of every old trace. Only constant word and verifier costs per tag yield $\Theta(t)$ variables for $t$ tags. The growing-word exponents below count all their costs.

## Loop 1 · Charge the guard, then expand only the remaining events

**Experiment and normalization.** An instance-independent tape specifies one reader per complete assignment $x$ of a satisfiable width-three CNF $C$. Keep $x$ just when $C(x)\land R_x(C)$, with verification free. Count every variable in $n$ and use $O(n)$ clauses, padding short ones by repetition. Value means the supremum over tape laws of the minimum singleton probability on this family. An upper bound carries to the minimum on all inputs of this size.

Use the fixed-order face experiment. The first $j$ of $t$ tags are free and all others independently forced to fair labels. Both labels of each tag have independent words drawn on the appropriate uniform fibers of a balanced status bit $f$, zero for legal labels. Verify the selected words only. Each legal tag vector has one full trace. Upgrade the next inactive label to a fresh legal word. Old witnesses are unchanged and the former child is fair given the upgraded data, since the two legal words are iid. See Loop 6 for private compilation.

Let $s_j,q_j$ denote singleton and nonempty probabilities and $q'_j$ the nonempty probability on old witnesses with the upgraded description. A singleton leaves one child empty. Hence $s_{j+1}\le2(q_{j+1}-q'_j)$ and $s_0=q_0$ give
\[
  2s_0+\sum_{j=1}^t s_j\le 2+2\sum_{j<t}(q_j-q'_j).                         \tag{1}
\]
Fix the tape, masks, forced labels and everything except the changing word. Old readers now form a fixed OR $T$ of at most $2^t$ Boolean functions of that word. Its absolute conditional gap equals $|\mathbb E(-1)^{T+f}|$ on the uniform word. Write $\chi=(-1)^f$. Equivalently bound $2|\mathbb E\chi(1-T)|$. Joint approximation error $e$ costs $2e$ in correlation and $4te/(t+2)$ in the averaged value. Losses $o(1/t)$ give $(2+o(1))/t$. Requiring a random pattern on the first $i$ tags with mass $1/(t+2)$ for $0\le i<t$ and double mass at $t$ achieves $2/(t+2)$ at every level since the conditional payoff is $[i\ge j]2^{j-i}$. This uses only constants per candidate. One can pad between successive dyadic scales with pinned zeros using slack in the powers or logarithms.

**Rank discard, corrected.** For one binary AND root after the ordinary switching in [64X Loop 1](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md), use its disjoint ordinary accepting paths, including the preliminary exceptional answers. Work conditional on the exposed restriction. Drop contradictory guards, and collect each consistent literal once. A path of width $g$ has probability $2^{-g}$. A consistent system of *residual* rank $a$ after substituting the path costs $2^{-g-a}$, an inconsistent one zero. Therefore discarding paths with $a>D$ costs at most $2^{-D}\sum 2^{-g}\le 2^{-D}$ per reader. Alternatively, discarding a raw system of rank $>D$ on the unconditioned word costs at most $2^{-D}$ before switching, since every hit satisfies it. Neither argument gives $2^{-D}$ per arbitrary overlapping list of guards. For example all length-$b$ strings as disjoint guards with the same $D$ independent further pins give total mass $2^{-D}$, while charging the rank once per path without its guard gives $2^{b-D}$. If a guard fixes an equation, do not charge the equation again. The probe has three discarded paths with masses $1/8,1/32,1/32$. In particular $D=10t$ suffices for $2^t$ readers in the disjoint version. This fixes the 64X referee issue. It gives no independence conclusion.

**An expansion with deletions.** All sets below are events in one uniform finite space. Begin with $F$ the whole space, $U$ any always-carried easy OR, and an ordered list of remaining events. At a node absorb any sublist into $U$ on $F$ and discard empty intersections. One may use any representation of this enlarged $U$ agreeing on $F$. Stop with zero if $F\subseteq U$. For the remaining ordered events $E_i$ the exact avoidance function is
\[
 [F](1-U)\prod_i(1-E_i)
 = [F](1-U)-\sum_i [F\cap E_i](1-U)\prod_{j<i}(1-E_j).                 \tag{2}
\]
Indeed every hit has exactly one first hit. The child for $i$ inherits $U$ and only the earlier remaining events. All inherited absorptions stay in force. The cell of a child is the **positive intersection** $F\cap E_i$, without conditioning on earlier misses.

At depth $H$ leave the avoidance functions as remainders. Let $b_h=\sum_{v:\,\mathrm{depth}=h}\Pr(F_v)$, counting multiplicities and permitting unnecessary zero nodes in the upper bound. If every node before the frontier satisfies
\[
      |\mathbb E\chi[F_v](1-U_v)|\le \eta\Pr(F_v)+e_v,
\]
then
\[
       |\mathbb E\chi(1-T)|\le \eta\sum_{h<H} b_h+\sum_v e_v+b_H.      \tag{3}
\]
The middle sum is over expanded nodes. This follows by expanding (2) with sign $(-1)^h$. Even when $H$ is even, different first hits at different nodes can charge the same point many times. The final term is a sum of probabilities. Merely estimating the measure of the union of frontier cells can undercharge it.

**A useful order rule.** Take $L=\lceil\log(t+2)\rceil$, $H=1000L$. Suppose there is an order-independent test for eligibility of a next event on an intersection (possibly depending on the ordered positive history), with every actual child eligible. Allow a superset of the possible histories and all remaining labels regardless of prefix. If at every such history of length $<H$ and positive probability
\[
      \sum_{i\ {\rm eligible}}\Pr(E_i\mid F)\le \Lambda,               \tag{4}
\]
the sum of intersection masses of ordered eligible $h$-tuples is at most $\Lambda^h$ by induction. Take labels distinct. In a uniform random order each fixed tuple is decreasing with probability $1/h!$. Actual paths must be decreasing. Thus $\mathbb E_{\rm order} b_h\le\Lambda^h/h!$. This is an estimate of (3) in expectation, sufficient since its left side is order invariant. One cannot simply divide the cost of an order chosen after seeing the events by $h!$. At $\Lambda\le 10L+1$ the frontier is at most $(e_{\rm nat}\Lambda/H)^H=o(t^{-10})$ in expectation and the earlier total at most $\exp(\Lambda)$. More generally use (3) directly. No stochastic independence of events occurs in (2)–(4).


## Loop 2 · Toeplitz conditioning with dependent systems

Use exactly [64X (2)–(4) and (7)](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) as a local lemma, including its external XOR-of-majorities correlation input. For clarity the word has independent fair $u,z,e$ of lengths $m+v-1,m,1$, where
\[
 m=\lceil t^{3/2}L^{30}\rceil,\quad k=100L,\quad
 \ell=2\lfloor t/2\rfloor+1,\quad v=k\ell,\qquad
 W_i=\sum_{j<m}u_{i+j}z_j\pmod2,\quad
 f=e\oplus\bigoplus_{a<k}\operatorname{Maj}_\ell(W_{a\ell},\dots,W_{a\ell+\ell-1}).
\]
The verifier takes $m^{1+o(1)}$ gates by the polynomial multiplication in 64X. The easy OR can use an adaptive raw parity decision tree of depth $10t$, with up to $2^{10t}$ polynomial-size depth-two $\mathsf{AC}^0[2]$ readers per leaf. Normalize negations first. OR and MOD roots are arbitrary, AND roots have parity-row rank at most $D=\lfloor\sqrt t/L^2\rfloor$. Reserve space in this list for absorbed systems, for example start with $2^{9t}$ per leaf and allow $2^{9t}$ extra systems. The rank test is per reader. Ordinary bottom gates can coexist.

Here is the imported conclusion in the form needed. On any intersection $F$ of up to $H$ raw affine systems of rank at most $10t$ apiece,
\[
                  |\mathbb E\chi [F](1-U)|\le o(t^{-100})\Pr(F)        \tag{5}
\]
uniformly for the easy lists $U$ above, chosen separately for each intersection. A decision tree event of depth $10t$ can replace each system by partitioning into its accepting paths. In that case charge disjoint cells separately.

To check the order of the estimates, partition further by the easy tree and pad value. Each nonempty initial cell has codimension at most $1+10t(H+1)\le tL^3$ eventually. Generate the ordinary restrictions using independent locations and a uniform completion in this cell. The location failure has probability at most $v\exp(-\Omega(m/L^4))$. Switching failure on the uniform cube is $2^{-\Omega(tL^2)}$, so conditioning costs at most the reciprocal initial cell mass and still leaves superpolynomial slack. After exposure the live distribution is uniform on the induced flat. Switching used only exposed information and symbolic branches. In [64X Loop 2](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) pivot sampling and retention give a surjective residual vote map with superpolynomially small failure, and the prechosen accepting guard loses at most $(O(1/L))^{\lceil\sqrt t/L\rceil}$. The final correlation factor is at most $(O(1/L))^{100L}$. All these estimates are relative to the cell law. Averaging the cells gives (5). Uniformity lets the *representation* depend on the positive intersection. It may not depend on the remaining word.

**Application.** Start also with a list of private raw affine systems of rank up to $10t$. On each cell delete inconsistent tests. Absorb **all** systems whose rank modulo the rows defining $F$ is at most $D$. Indeed a basis of that quotient, with constants adjusted using the known answers on $F$, defines an equivalent raw system there. Once absorbed it remains a valid low-rank representative throughout the subtree. One can even allow a conjunction with an ordinary depth-two CNF in this absorption if the whole event is describable in that form on $F$. Branching on such a conjunction as a single child still needs an affine-cell partition within the conditioning budget. I assert the basic theorem for pure system children. Additional parity-tree children may be kept unabsorbed and (5) applied by paths, with any absorptions checked on their whole intersection or separately after disjoint refinement.

A sufficient condition on the pure systems is (4) with $\Lambda\le 10L+1$ counting only consistent systems of residual rank $>D$. Each contribution is exactly $2^{-\mathrm{rank}_{\rm res}}$. This includes arbitrarily many low-rank tests after the first hit even when their raw rank was large. More generally $\sum_{h<H} b_h\le t^{80}$ and $b_H=o(1/t)$ suffice by (3), also in expectation. Thus
\[
          \mathrm{value}=(2+o(1))/t=n^{-2/5+o(1)},\qquad
          n=t^{5/2+o(1)}.                                              \tag{6}
\]
For example a large family glued to a single high-rank conjunction by different extra equations of rank $\le D$ each may be absorbed after any one hit. In using (3) one must still pay for the first generation, or group the common conjunction and condition on it separately. Repeating an event can always be suppressed before expansion.

**A concrete class with dependencies at every scale.** Take $a=\lfloor t^{2/3}\rfloor$ independent uniform binary $a$-vectors $Z_j$ given by jointly independent linear rows in the word. Allow any subfamily of
\[
        E_{v,b}=[\textstyle\sum_{j=1}^a v_j Z_j=b],
        \quad v\in\mathbb F_2^a\setminus\{0\},\quad b\in\mathbb F_2^a,    \tag{7}
\]
with at most $2^a$ pairs in total, including arbitrary parallel translates. Redundant tests can be added freely. A coefficient in the earlier span gives a forced answer on a positive intersection. Otherwise it gives $a$ fresh independent rows and contributes $2^{-a}$. Thus (4) holds with $\Lambda=1$. In fact allowing $(10L+1)2^a$ pairs works as well. The joint rank $a^2$ is much greater than $tL^3$ for the full homogeneous family. Dense presentations exist since a uniformly random $a^2$-row map has full rank and linear minimum nonzero combination weight with probability tending to one, by a binomial tail over $2^{a^2}$ combinations.

**Attack using the old conditions.** For all nonzero coefficients at target zero the three events $v,w,v+w$ for independent $v,w$ intersect with probability $2^{-2a}$ rather than $2^{-3a}$. The number firing is $Y=2^d-1$ for nullity $d$ of a uniform square matrix. For $0\le j\le a$,
\[
       \Pr(d=j)=2^{-j^2}
       \frac{\prod_{i=j+1}^a(1-2^{-i})^2}
            {\prod_{i=1}^{a-j}(1-2^{-i})}
        \ \ge\ 2^{-j^2}/16.                                             \tag{8}
\]
Factor each rank-$(a-j)$ matrix as a full column times a full row matrix and divide by the number of invertible basis changes. The product from $i=1$ is at least $1/4$ by isolating the first factor and using the union bound on the tail. Under either status fiber the same law holds if the linear rows avoid the independent pad $e$.

For the fractional test [64X (9a)](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) on these events, the nullity-one case forces mean weight $1-o(1/t)$ over nonzero coefficients, by uniformity of the kernel line. Thus all but an $o(1/t)$ fraction have weight $\ge1/2$. At $j=\lceil\log(8(H+1))\rceil$ the kernel is uniform among $j$-spaces. With conditional probability $1-o(1)$ at least half its nonzero vectors have weight $\ge1/2$, by Markov. There are then at least $3(H+1)$ heavy hits. By (8) the expected order-$(H+1)$ elementary sum is at least
\[
       (1-o(1))\,2^{-j^2-4}\binom{3(H+1)}{H+1}2^{-H-1},
\]
which diverges since $\binom{3u}u\ge 3^u$. This rules out those weights on this presentation and also explains why raw truncated moments can be enormous. It does not rule out rewriting the OR. Equation (2) handles the original list directly.


## Loop 3 · Every fixed prime, a growing budget, and a bad prefix

**Product version.** Reset the word. Let $H\ge1000L$ here be polynomial in $t$, $T_*=(t+1)H$. Use the balanced majority-bundle word of [58X Loop 2](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md), with its external correlation input. The imported product estimate is an absolute fiber gap $\le2^{-6T_*}$ on each product of $\le 2H$ polynomial-size depth-$d$ $\mathsf{AC}^0[p]$ readers for fixed $d\ge2$ and fixed prime $p$. Word cost is $T_*^{1+2\max(0,d-3)+o(1)}$. Reader size polynomial in $n$ is polynomial in $T_*$. This part does not use binary flat conditioning.

Use (2) on the $\le 2^t$ original events, starting with $U=0$. Delete impossible events and **terminate with zero** if any remaining event is forced true on the intersection. No other absorption is necessary. Every pre-frontier term is zero or a product of at most $H$ original events. The root constant is harmless. There are at most $(1+2^t)^H$ terms since each path has decreasing labels. Thus
\[
       |\mathbb E(-1)^{f+T}|\le (1+2^t)^H 2^{-6T_*}+2b_H.              \tag{9}
\]
The factor two in front of the frontier is required. One can delete equivalences by the same positive-intersection test, retaining one representative. No estimate of the *earlier masses* is needed. It suffices that $b_H=o(1/t)$ for one ordering or on average. In particular (4) with $\Lambda\le H/10$ suffices using just events with conditional probability strictly between zero and one. When $H=t^{\beta+o(1)}$,
\[
 \mathrm{value}=(2+o(1))/t
     =n^{-1/[1+(1+\beta)(1+2\max(0,d-3))]+o(1)}.                    \tag{10}
\]
At depth two this beats one third for any fixed $\beta<1$. For $\beta=0$ it gives one half. Unlike (6), (9) does not supply a free additional easy tree. It allows arbitrary circuits of the indicated depth as the events.

**Realizing the overlaps at odd primes.** Replace (7) by $p$-ary vectors with one representative per projective direction and arbitrary translates, with at most $(H/20)p^a$ pairs, subject to $2^t$ readers. Take $a=\lfloor t^{2/3}\rfloor$. Use a binary word of the length prescribed for (9), say $m_0$ bits. There exist $a^2$ rows over $\mathbb F_p$ on its bits such that for any $h\le H$ independent coefficient vectors the $ah$ induced rows have joint answers with point masses $(1\pm o(1))p^{-ah}$, uniformly. Indeed draw the rows iid uniform. Every nonzero combination indexed by a matrix of rank $\le H$ has at least $m_0/4$ nonzero coordinates simultaneously with positive probability. There are at most $p^{2aH}$ matrices by factoring through $H$ dimensions, each failure costs $\exp(-\Omega(m_0))$, and $aH=o(m_0)$. For Fourier inversion on the answers, every nontrivial character is such a combination by independence of the $h$ coefficient vectors. Its mean in modulus is at most $\max_{b\ne0}|(1+e^{2\pi i b/p})/2|^{m_0/4}$. Sum over fewer than $p^{ah}$ frequencies for the relative error. This also works at two. The restricted rank test need not make all $a^2$ rows independent in the shorter word.

Dependent coefficients are still forced or impossible. A fresh coefficient through depth $H$ therefore costs at most $2p^{-a}$ conditionally, so (4) applies. Each event is a genuine AND of modular equalities on fair raw bits. In particular every full projective homogeneous list fits for large $t$. The joint laws of dependent subfamilies can be far from products. All these overlap estimates are on the uniform word. One must not impose them only after separately fixing circuit paths.

**Many counts with no copies.** Even the homogeneous sublists can have $2^{\Omega(\sqrt a)}$ distinct counts. Split the coefficient space into a direct sum containing blocks of dimensions $1,2,\ldots,b$, $b=\lfloor\sqrt a\rfloor$. Inside block $i$ take one representative of **each** projective direction and no cross-block directions. All corresponding events are distinct. For any subset of blocks the matrix can have kernel exactly their direct sum. Thus each subset sum of $(p^i-1)/(p-1)$ occurs. Each summand exceeds the sum of its predecessors, since successive terms satisfy $c_{i+1}=pc_i+1$. At two in (7) every matrix occurs on each fiber by keeping the pad out of the rows. The full sublist has fewer than $p^a$ tests.

For the shorter word of (9) take $a=\lfloor t^{1/3}\rfloor$ for this count example. Omit one whole majority group from the row supports. A random map on the rest now has linear minimum nonzero combination weight for **all** $a^2$ rows by the same calculation since $a^2=o(m_0)$. Fourier inversion supplies positive probability for every matrix on fair bits. The omitted group can independently set either status. Thus both fibers realize every stated count, including on an old face by assigning these tests to distinct tag prefixes at $j=t-1$ with other readers false. Read a fixed label at the last position and ignore the earlier words. Earlier comparisons then see constants. In the private compilation use one first-share sign at each corresponding systematic record. With masks fixed this just complements a subset of the input bits, so the map on fair bits has the same law and the unused status group remains available.

**Countermodel to a universal inference.** At two, put a common fair bit constraint $c=0$ into every event and take $N=2^{2u}$ groups of $u$ more binary rows each, $u=\lfloor t/4\rfloor$. Use zero targets. Arrange joint independence of the extra rows in every $\le H$ groups together with $c$, for $H=1000L$. Random rows on the remaining bits work in either word by a union bound over $2^{O(uH)}$ row combinations. Every first event has rank $u+1$ and every later increment rank $u>D$. No earlier remaining event is forced before the cutoff. For every order in this expansion with no extra conditioning,
\[
                    b_H=\tfrac12\binom NH\,2^{-uH}.
\]
This diverges while avoidance has probability at least $1/2$. The same construction works at polynomial $H$ with the longer budget of (9). Hence a row count, even with simple overlaps, does not guarantee the required frontier. Reading $c$ first and treating the dense side separately can help this example. This counterexample concerns the direct bound. It supplies no successful isolator.

The [63X diagonal puncture](../seam_63x_polyk_split_growing_deg_and_uncapped_formula_ac0p/SEAM_REPORT.md) controls a list of nonzero tests only after paying for degree. A point in $u$ independent binary coordinates cannot be an exact OR of nonzero polynomials of degrees $<u$ over any field. Each such polynomial vanishes off the point and one must be nonzero there, forcing full multilinear degree by interpolation. Restricting to a section proves the binary affine version. Thus replacing the remaining high-rank events one by one cannot exploit the small growing-degree regime. The $n^{-1/3+o(1)}$ unrestricted result of [56X Loop 3](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md) remains the fallback here.


## Loop 4 · Global OR on a small cube by fixing most score answers

Reset notation as in [64X (10)–(11)](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md). Take $0<\epsilon<1$, $\delta=\epsilon/100$, $m$ a large power of two, $r=\lfloor m^\delta\rfloor$, $t=\lfloor m^{\delta/4}\rfloor$, and $s=\lceil m^{1-\epsilon/3}\rceil$. Work on the **uniform $r$-bit address** $a$. Use either De Morgan or all binary gates. Constants are free, and leaf counts include repeated occurrences. Put
\[
    k=64\log m,\quad g=\lfloor k/2048\rfloor,\quad
    w=\lfloor 2^{-32}R\rfloor,\quad k\le R\le r+k/2 .                 \tag{11}
\]
A list of scores $B_1,\ldots,B_R$ consists of arbitrary formulas of at most $s$ leaves each on this address. They can be highly correlated and need not separate points. They are common to a given OR. A positive certificate is a conjunction of pins to at most $w$ **distinct** score values and a test $P(B)\ne0$ of binary degree at most $g$ on all $R$ scores. Within the region where the certificate is used it must imply a positive OR. Require that each positive have some such certificate true there. Equivalently on that region the OR is a union of these certificates. They may be prescribed after seeing the target. No restriction is imposed on their number or on the set of possible multiplicities. A hypothesis on each positive separately suffices.

**Small-cube theorem.** There is a single table $F$ computable with $O(mr^2)$ binary gates such that every such OR $V$ on the full cube satisfies
\[
                 |\mathbb E_a (-1)^{F(a)+V(a)}|=O(m^{-1/2}).          \tag{12}
\]
In particular this is $o(1/t)$, including when the OR consists of $2^{C_\epsilon t}$ different residual formulas. Below I give a conditional form with additional arbitrary private formulas.

**A simultaneous table event.** Identify addresses with $\mathbb F_{2^r}$ and use $F(a)=\pi(P_0(a))$ for a degree-$<m$ field polynomial and fixed nonzero binary linear functional $\pi$. A random coefficient vector gives $m$-wise independent fair signs by interpolation. Horner evaluation costs $O(mr^2)$ as in [58X Loop 3](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md). Put $H=1000\lceil\log(t+2)\rceil$. Use cells $D$ defined by at most $H$ arbitrary formula hits of size at most $s$ and fixed answers to all except $k$ of the $R$ scores. On cells of cardinality at least $m^4$ require, simultaneously for all those choices and all binary polynomials $Q$ of degree $\le 2g$ in the $k$ remaining scores,
\[
 \left|\mathbb E_{a\in D}(-1)^{F(a)+Q(B_{\rm live}(a))}\right|\le m^{-1}. \tag{13}
\]
A fixed test on $D$ has $m$th moment at most $(m/|D|)^{m/2}$ by pairing even occurrences in the expansion. Markov gives failure at most $m^{-m/2}$. The formulas, choices of pins and locations take $O((r+k+H)(s+1)\log(2m))=o(m)$ bits by tree encoding. The polynomial takes
\[
        \sum_{j\le2g}\binom kj\le (1024e_{\rm nat})^{k/1024}
                                <m^{0.72}
\]
bits by the binomial sum bound. Thus a union bound fixes one table. This estimate treats every cell as its actual set of addresses, including collisions and empty or unequal fibers. It needs no independence of score values. The score formulas can depend on the final table because the entire class was counted first.

**Use the whole list.** Let $A$ be any region defined by those $\le H$ formula hits, including the whole cube. Suppose $V$ has the certificate property just on $A$. Choose a uniform $k$-subset of the scores to leave live. At a positive address in $A$ fix one valid certificate **before** sampling. Delete all certificates with more than $g$ live pins. The probability of losing the chosen one is at most
\[
       \binom{k}{g+1}(w/R)^{g+1}
           \le(2048e_{\rm nat}2^{-32})^{g+1}\le m^{-1/2}.             \tag{14}
\]
Indeed any specified $g+1$ sampled positions all land in the pin set with probability at most $(w/R)^{g+1}$ by sampling without replacement. Since $g+1>k/2048$ and $\log(2048e_{\rm nat})<13$, the exponent even exceeds $19/32$. No new positive in $A$ can be created. This is a joint error estimate on the whole list, independent of its size. The selection of a first hit must not be used in (13).

Now fix locations and split $A$ into cells by the other score answers. Every remaining certificate becomes a binary polynomial $Q_i$ of degree $\le 2g$ on the live scores, multiplying the surviving pin indicators into its predicate. For their OR $V'$ we have the pointwise identities
\[
 V'=2\mathbb E_\lambda [\textstyle\sum_i\lambda_iQ_i=1],
 \qquad 1-V'=\mathbb E_\lambda(-1)^{\sum_i\lambda_iQ_i},                \tag{15}
\]
for iid fair coefficients. In fact a nonzero vector has a fair dot product. This is **one** sum for the whole OR. Equation (13) also covers the zero polynomial. Small cells have total unconditioned mass at most $m^4 2^{R-k-r}$. Averaging (14)–(15) gives
\[
  |\mathbb E_a (-1)^F[A](1-V)|
    \le (m^{-1}+m^{-1/2})\Pr(A)+m^4 2^{R-k-r}.                         \tag{16}
\]
For $A$ the whole cube, $m^4 2^{R-k-r}\le m^{-28}$. Combine (16) and the constant test to obtain (12). There is no assertion that any particular score output string has a large preimage. In particular allowing $R=r$ includes all the address bits themselves. Merely bounding correlation against functions of a few observed bits would miss this case.

**Hybrid with private formulas.** Take $K\le 2^{C_\epsilon t}$ formulas of size $\le s$ on the address and let $b=\lceil H\log(1+K)\rceil+1=o(r)$. Use (2). At each node choose any absorptions for which the **combined** $U_v$, including all inherited parts, has the certificate property on $F_v$ with $R\le r-2b$. The scores may change completely between nodes. Zero nodes and empty absorptions are legal. The next intersection adds just one of the original formula hits. Then (16) applies to each node with $A=F_v$. There are fewer than $2^b$ nodes before the frontier. This proves
\[
   |\mathbb E_a (-1)^F(1-T)|
       \le (m^{-1}+m^{-1/2})\sum_{h<H} b_h
                +m^4 2^{-b-k}+b_H .                                    \tag{17}
\]
In particular $\sum_{h<H}b_h\le m^{1/4}$ and $b_H=o(1/t)$ suffice. One may also take $U_v$ empty at every node and use the much smaller absolute error from the original moment argument on large intersections, or simply the product test of 58X. The extra $2b$ in the score budget in (17) pays for small cells across the whole expansion. Keeping $r$ scores and multiplying the $m^{-28}$ error by $2^b$ would be invalid.

**Syntax and an attack.** For example branch privately to depth $w$ on individual scores, with a different residual formula at every leaf. On that path charge constants zero, score occurrences one, XOR the maximum of the child charges, and a product the sum. Use the binary gate ANF for any other gate. An output of charge $\le g$ suffices by induction. Arbitrary private functions of $w$ scores also work with constant residual. This allows degrees linear in $r$ before fixing the guards. Even private lists that collectively mention every score can pass. In contrast, unguarded XOR compression on the original address could reproduce the entire table: as in [64X Loop 4](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md), each $a^i$ uses $\mathrm{wt}(i)$ binary-linear Frobenius factors, giving degree $\le\log m$ and at most $(r+1)^{\log m}=2^{o(t)}$ monomials. The smaller live degree and the cell count in (13) are both doing work.

On the identity scores a single strict majority defeats this certificate deduction from leaf count. After any $w$ pins its first possible positive weight on the unpinned coordinates is at least $\lfloor r/2\rfloor+1-w>g$. A polynomial supported on that threshold must vanish on all inputs of weight $\le g$, forcing every coefficient of degree $\le g$ to vanish by induction over subsets. It cannot certify any positive. Majority has polynomial-size formulas well inside $s$ by the addition bound in Loop 5. One can add majority itself as a score in another representation. This example attacks the identity-score inference only. I have no construction of a common short list of scores for every residual OR.


## Loop 5 · Testing saturation, then lifting to large formulas

**What survives the game transfer.** In [64S Loop 4](../seam_64s_moonshot_unrestricted_resmod6_and_nonrouting_frege/SEAM_REPORT.md) the common attainable answers to every short list can be transported to many defects. Its formal coefficient calculation separates a kernel and attains all compatible answers inside independent variation groups. There are no reserved private prisms in an arbitrary list of formulas. On the residual cube the analogue of a baseline is a cell of fixed score answers. In (13)–(16) the two labels give nearly equal *masses* to the large cells and to their polynomial tests. Unlike an attainable-answer argument, this also charges small cells and keeps the entire surviving disjunction inside one test. The following checks why some extra ingredient is necessary.

**Countermodel on a uniform small cube with actual formulas.** Retain only the proposed rule that every list of $d$ event answers has the same law, hence the same attainable tuples, at both labels. This even handles adaptive lists by considering fixed transcripts. There is a uniform $r$-bit example with $d=\lfloor r^{1/4}\rfloor$, $K=16d^2$ small formulas and a fixed constant gap for their OR. This example uses the first bit as its label. It makes no claim for the hard $F$ in Loop 4. The comparison game reads the specified event answers. Giving out the first bit for free would distinguish this example.

Use the signed law in [59X (2)–(3)](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md) with nodes $u_i=16i^2$ for $0\le i\le d$. Specifically subtract $\delta_1$ from the weights $\prod_{j\ne i}(1-u_j)/(u_i-u_j)$ at those nodes. The result annihilates degree through $d$ by interpolation. Normalize the two signs separately by their common mass. The positive law has probability at least $1-6/16$ at zero, by $\prod_{i>0}(1-1/u_i)\ge1-2/16$ and the bound $2/(16i^2)$ on absolute weights away from zero. The negative law has none at zero. For count $Y$, choose a uniform $Y$-subset of $K$ outputs. A specified pattern on $j\le d$ of them with $a$ ones has probability $(Y)_a(K-Y)_{j-a}/(K)_j$ given $Y$, using falling factorials. The two mixtures agree exactly.

Here is a uniform-bit implementation with no rounding loss in that equality.

1. Clear denominators by $\prod_{i<j}(u_j-u_i)$, then let $D$ be the common positive integer mass. Its bit length is $O(d^2\log(2d))$. Use $\lceil\log D\rceil$ fair bits for a slot. Below $D$, use the corresponding interval in the positive or negative law according to the first bit. Otherwise take a common fallback. Slot acceptance has probability at least $1/2$.
2. Draw independent priorities of $\lceil 3\log K\rceil$ bits for all outputs. On any tie also take the common fallback. Otherwise the first $Y$ by priority form the uniform subset. Tie probability is $\le \binom K2 K^{-3}$. Use independent fair output bits for the fallback. The total bits used are $O(\sqrt r\log r)<r$ eventually. Equality of the short laws is exact and the OR gap is at least $(1-6/16)(1-1/(2K))/2$. Fallback even gives every full output pattern positive mass at both labels.
3. Each output can be computed with small formulas on those very bits. Binary comparison of strings of length $\le r$ has depth $2\lceil\log r\rceil+O(1)$ by an OR over first differences and balanced conjunctions of bit agreements. Compare the slot to all endpoints and priorities to each other. To rank a priority, add its comparison bits by reducing triples of words to two words via parallel full adders, shifting carry bits and padding to $\lceil\log(K+1)\rceil+1$ positions. Use $\le 3\log K+O(1)$ levels by grouping all triples each time, since the excess over two contracts by at least a factor $2/3$. A full adder has De Morgan depth at most six by three-bit minterms. Compare the last two-word sum to each fixed count by computing each carry as an OR of possible generating positions with intervening propagations, hence by two balanced levels of trees and constant depth for local operations. OR the selected cases. This gives fan-in-two depth $\le 40\log r+O(1)$ even with the fallback and tie test. Unfold to $\le O(r^{40})<s$ leaves in either basis. This also suffices for the single majority in Loop 4.

Thus even exact short-list saturation for the supplied events can coexist with an OR gap, without storing a table of exponential size per event. This does not reproduce the stronger [60X planar countermodel](../seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/SEAM_REPORT.md) with free auxiliary formula tests on the hard target. It identifies the missing step in transferring the 64S game alone. In the finite probe $d=2$, nodes $0,2,8$ illustrate this issue with slot replication of entire subsets and a zero fallback.

**Lifting (12).** Let $\gamma=2$ for De Morgan and $1$ for $B_2$. Take independent uniform $z\in\{0,1\}^m,e\in\{0,1\}$ before fiber conditioning and
\[
                f(z,e)=e\oplus F(Az),\qquad n=\Theta(tmr^2).            \tag{18}
\]
Choose a fixed binary $r$ by $m$ matrix $A$ for which independently retaining each column with probability $\rho=4r/m$ fails full rank with probability $\exp(-\Omega(r))$. Indeed fewer than $2r$ retained costs $\exp(-\Omega(r))$ by the binomial tail. For a random matrix, conditional on at least $2r$, some nonzero row combination vanishes there with probability $<2^{-r}$ by a union bound. Fix by averaging. Balance follows from the pad. Count the address matrix gates and the polynomial evaluator and pad to the stated budget.

Here is a sufficient test **on the original readers**, after the other data and $e$ have been fixed in a comparison. Constants are included. Impose the original leaf bound $n^{\gamma+1-\epsilon}$ per candidate. Provide up to $r+\lfloor k/2\rfloor$ shared Boolean scores with that same bound **per score** on the changing word. For the old OR require the Loop 4 certificates in these scores, padding the score list with constants to $R=r+\lfloor k/2\rfloor$ if needed. It suffices for each candidate to branch privately up to $w$ pins and finish with the degree-$g$ calculation there. The bank need not be independent or be the same at different comparisons. The test does not grant a free score gate in counting actual reader leaves.

For this application shrink the **bank** on one common restriction, leaving starred positions at density $\rho$, fixing all other values fairly. The expected remaining size per score of initial size $S$ is $\le \rho S$ for $B_2$ by counting surviving occurrences. For De Morgan use exactly the expected shrinkage input of [64X Loop 4](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) (Tal's bound $O(\rho^2 S+\rho\sqrt S)$ for minimum restricted size). On full rank keep an independent basis of columns by locations alone and fix the other stars fairly. A remaining literal costs $O(r^\gamma)$ after solving with the inverse basis, by a balanced parity tree. The address is now uniform. With $S=n^{\gamma+1-\epsilon}$ the expected total post-conversion cost on the good-rank event is bounded by
\[
   O\!\left(r^{\gamma+1}
       (\rho^\gamma S+[\gamma=2]\,\rho\sqrt S)\right)
                     \le m^{1-3\epsilon/4}                               \tag{19}
\]
eventually. The main power is at most $1-\epsilon+(2\gamma+1+9(\gamma+1)/4)\delta$ and the second at most $1/2-\epsilon/2+(4+27/8)\delta$. Further fixing cannot increase minimum size. Markov at $s$ costs $o(1/t)$. On success the same certificates are still sound and cover every positive. Apply (12) on each final cube with either fixed pad, and average. In particular on this class
\[
        \mathrm{value}=(2+o(1))/t
             =n^{-\epsilon/(400+9\epsilon)+o(1)}.                       \tag{20}
\]
This uses the actual variable count, since $t=m^{\epsilon/400+o(1)}$ and $n=m^{1+9\epsilon/400+o(1)}$.

**Allow unrelated raw branching as well.** Use at most $\lfloor k/2\rfloor$ shared formula scores and allow extra tests of raw $z$ coordinates in each certificate, up to $2^{-40}m$ distinct raw pins, in addition to $\lfloor 2^{-34}r\rfloor$ score pins. Allow a degree-$g$ mask on all raw bits and shared scores. In the final dictionary use the $r$ surviving basis variables as scores and append the shared scores. For each full positive input choose a certificate before sampling star locations. Of its raw pins the expected number starred is at most $2^{-38}r$. More than $2^{-34}r$ costs $\exp(-\Omega(r))$ by the binomial subset bound. Discard certificates exceeding this limit. The actual basis is a subset of the stars, so there are at most $w$ pins after combining both kinds for large $r$. Pad the score list to $R=r+\lfloor k/2\rfloor$ with constants. Nonbasis raw bits are fixed and the others are separate scores. This gives the same (20), charging twice the additional joint error. It permits unrelated long decision paths and densely supported XORs. A reader may also use a huge formula for a predicate on the privately pinned variables. The complete formula must still satisfy its leaf budget.

Finally one can use [64X (11) and its proof](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) directly instead of (19) for individual private formulas if the simultaneous **replayed** OR obeys (12) or (17)'s sufficient conditions on successful final cubes. The upper-bound proof uses only the small probability of rank loss with $2r$ uniform columns. One can arrange both matrix requirements by averaging the sum of the two failure probabilities (or use the 64X matrix separately). In that argument count a replay branch's live heavy guesses as actual guards. It is the resulting OR on the uniform address that must pass the test. An arbitrary set of $2^{O(t)}$ small formulas is not known to pass. Thus neither the $O_\epsilon(1/\log n)$ unrestricted guarantee from 58X nor the planar relaxation wall has been surpassed for unrestricted readers by this reasoning.


## Loop 6 · Simultaneous compilation and adversarial replay

Use the self-contained binary construction of [64X (15)–(24)](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) as a proved input. No extra code existence result is needed. Here is the exact interface and the coupling needed in this application.

For $M$ data-bit pairs it supplies binary codes $A_0,B_0,C_0$ of length $N=\Theta(M)$, containing $A_0*B_0\subseteq C_0$ coordinatewise, with distance of $C_0$ at least $\Delta N$ for an absolute $\Delta>0$. The first two have independent bounded-weight check bases $H_A,H_B$ and a common set $I$ of $M$ independent information coordinates. Write $J$ for zero extension onto $I$. Set $X\in A_0$ to the repeated selector tags $x$ there and zero on extra information sites extending $I$ for $A_0$. Thus $X$ is unique and linear. With independent uniform $a_0\in B_0^\perp,h_0\in C_0^\perp$, print
\[
     z_c=a_0+c h_0+Jd_c,\qquad v_i=z_{X_i,i},\qquad
     H_B^\top w=v+Jy .
\]
Only the selected bits are used. Since $h_0*X\in B_0^\perp$,
$y=d_0+(d_0+d_1)*x$ works. The difference of two solutions would give a dual word supported on $I$, necessarily zero by independence. Check-row independence then gives unique $w$. Every coefficient and every parity partial sum is part of the forced witness. Use the honest deterministic verifier for $y$ with one output wire per gate. Since each site has one or two legal tag values its trace is affine on that set, and all the common selector calculations are affine in the tags at fixed description. Thus the full solution sets remain affine.

**Pay for verification.** For $G$ verifier gates split each printed bit into $R_0=1+\lceil G/N\rceil$ shares by an independent uniform zero-XOR vector and injection of its value in the first share. Use a pinned true variable. For each share enforce equality of a product wire to the signed pin when selected by two guarded implications, and force zero when unselected. Add only the gated products. A varying sign is a single signed projection under fixed masks and split coins. Binary gates have at most four width-three forbidden-tuple clauses, and summing dense columns by chains costs one unit per incidence up to constants. The total is $\Theta(M+G)$ after padding. These budgets give (6), (10) and (20) on their respective families. The tests there are on the induced readers after fixing masks, the tape and other words. Substituting signs does not increase per-reader depth or formula leaves. For conditions on the list one must still verify that particular condition after substitution.

**Full witness and upgrades.** For a fixed tag independent of the masks, the selected $v$ is uniform in $B_0^\perp+Jy$ independently of $h_0$. Selected shares are uniform given their sums. The full trace is determined by these shares and the tag. Opposite sums equal $v+h_0+J(d_0+d_1)$. Projection of $C_0^\perp$ onto fewer than $\Delta N$ sites is onto, since any annihilator would extend to a shorter nonzero $C_0$ word. Fewer than $R_0\Delta N$ inspected records complete opposite shares at fewer than $\Delta N$ sites. Every partial opposite split is uniform independently of its sum. This gives the same joint law for all data with the selected $y$ fixed, even given the trace. For adaptive queries fix coins and a transcript, which specifies all queried locations and answers including repeats. Use the fixed-set law for its probability. Integrating over the common legal-word laws gives indistinguishability for a compatible fixed tag, including a uniform legal tag under fair forced labels. Two simultaneously supplied witnesses or a tag chosen after reading masks are outside the claim.

Keep masks and split coins on an upgrade. Each changed data bit toggles just the first share of the unselected systematic record (both sign copies). Every old product remains the same, including the zero gates. All old wire values agree simultaneously. Each formerly illegal sibling with otherwise legal labels selects the fresh word and now passes. Forgetting the old label leaves two iid active words with independent masks, as needed in (1). Sharing **before** gating with exposed unselected partial sums would invalidate the trace assertion. Likewise the link calculation in 64X needs the joint orbit distribution. Equal marginals alone permit a perfectly copied neighbor. The probe tests both failures.

### Reproduction and scope

From the repository root run

~~~sh
p=rhofloor/sketches/blueprints/seam_65x_residual_or_isolation_and_unrestricted_toeplitz/probe_seam65x.py
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O "$p"
taskset -c 4 ./tools/mutate "$p" --core 4 --seed 65 --limit 12 --check-opt --data-checks
taskset -c 4 ./tools/mutate "$p" --core 4 --seed 65 --limit 12 --check-opt
~~~

Probe SHA-256 `e562b2315d5e5f402883abe68437022e84c8e203f75f7b611fbfa83a777e2c2c`. Both baselines exited zero, stderr empty, stdout byte-identical at 491 bytes with SHA-256 `8eb312054c0ddae1f1ce8d50f0b342f0431437c37b652bdf231a028ed94b20fb`. The data hook replaces source sampling. All **28/28** targeted corruptions failed at the named first obligation in each mode. In a separate run **12/12** source edits out of 1,457 available edits were killed by exception in both modes.

* The guard experiment checks a contradiction, duplicate literals, disjoint cover, rank after substitution and exact conditional probabilities. The Toeplitz example enumerates 192 keys with retained pairs (32 allowed keys times six pairs), ranks 0, 1, 2 occurring 20, 108, 64 times. Every frozen assignment and resulting vote fiber is compared to direct convolution.
* The signed expansion is checked pointwise through the first impossible independent rank in both directions on all 512 binary three-by-three and 81 ternary two-by-two matrices. It includes an additional easy set. In the displayed reverse order the successive binary masses are $1,7/8,21/64,1/32,0$ and the ternary ones $1,4/9,2/27,0$. All 24 orders of a separate four-event example test order averaging with low-rank absorption. The shared-prefix example tests the high-mass failure mechanism.
* On a correlated six-score image the experiment checks all 20 location sets at each of 32 addresses, with 48 omissions, 280 negative input-location pairs and total signed change 96. There are 2,048 binary list-compression checks. At the small saturation fixture every specified pair has masses $(36,6,6,1)/49$ before the fallback. The OR gap after the dyadic implementation is $147/512$.
* Both orbit marginals, each actual incidence and every mode Gram matrix are checked at four, with a separate small law in the data hook. Perfect copying and a regular but wrongly shifted graph are both rejected. On the seven-coordinate asymmetric fixture the checker validates both gated wires separately from the printed inputs, all parity prefixes and certificate equations. It compares 64 adaptive laws (6,144 distinct keys summed over laws) with a separate enumeration by coefficient vector and lazy opposite bits. All 8,192 legal single-bit upgrades check the record difference, old trace, sibling rejection and sibling acceptance. Partial share projections including both sum values and full reconstruction are checked, as are 128 local split changes. These small fixtures test the relevant identities separately from the large-code existence proof.

The sampled edits certify only these regressions. The proofs still require the analytic inputs stated above. The missing steps are control of the frontier or another way of combining arbitrary high-rank events, and a global argument for residual formulas with no certificate or shared-score hypothesis.

