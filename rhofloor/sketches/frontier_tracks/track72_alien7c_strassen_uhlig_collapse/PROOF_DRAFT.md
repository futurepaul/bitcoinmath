# Track 72 proof draft

## 1. Power growth

Let the cost of the k-th power plus one be at most `k(M(f)+1)` for every positive integer k. If a nonnegative functional preserves powers and satisfies a polynomial bound with fixed constants, then

```text
φ(f)^k ≤ C (M(f)+1)^d k^d .
```

For any real base greater than one the ratio of the polynomial to its exponential tends to zero. This contradicts the displayed bound if the base is φ(f). The theorem takes the power operation directly, so every preordered semiring satisfying the hypotheses is covered. Neither monotonicity nor the semiring addition enters the proof. A further lower bound of one forces equality. Applications to Boolean, monotone, algebraic and reversible models use the stated growth hypothesis.

For block composition let a(0) be zero, assume nonnegative costs and positive arity n, and use a(k+1) ≤ a(1) + n a(k). Induction gives a(k) ≤ a(1) k n^k. For y > n, apply the same exponential comparison with base y/n to bound the k-th roots eventually by y. This proves the limsup ceiling, and thus the ceiling for any limit. The recurrence alone need not prove convergence.

## 2. Batcher lookup in the AND model

A signal is a function from the space of simultaneous inputs to the two-element field. A Track 67 program starts with the affine span of the inputs. A gate selects two signals from the current space and adds their product to that space. Space membership accounts for free affine rewiring and fan-out. A program index records the exact number of product instructions. The minimum over all such programs can be smaller.

### Sort, merge and scan

The threshold predicate `Cut` says exactly the first a entries of a stream of length b have key below t. For input cuts a and b the even subsequences have cuts ceil(a/2) and ceil(b/2). The odd subsequences use the floors. After the recursive merges the two cut sizes c and d satisfy d ≤ c ≤ d+2. Interleave them and compare positions (1,2), (3,4), …, leaving both endpoints alone. The cut is now c+d = a+b. Induction proves the entire sort for every threshold, without assuming distinct input keys.

Unsigned words are encoded least significant bit first. If c records the comparison so far, the next bit pair a,b updates it to c + (a+b)(a+c). Unequal bits override the old comparison. One product suffices. A controlled swap of bits u,v uses the single shared product s(u+v). The forward program retains each control. The reverse program receives arbitrary answer wires and applies the same swap to those wires alone. The `Pass` invariant quantifies over every larger signal space so an intervening computation can use all saved controls.

Set B = 2^n and let the output width be m. Sort B queries. Merge this sorted stream with the sorted constant truth table. A table key is 2a and a query key is 2a+1. A packet stores the address, tag and either F(a) or a zero payload. At the merge leaves a table row always meets a query, so their known tags require no comparison gate. All later stages compare the full tagged key.

The merged cuts for 2a and 2a+1 differ by exactly one. Thus a query cannot be first and its predecessor has the same address. The first output is the first payload. For every later packet, add the product of its tag and the preceding answer to its payload. By induction this gives F(a) for every packet. Run the two networks backward on the answers. This also handles repeated addresses and an arbitrary original ordering.

### Exact cost

Let S(n) count comparators in the query sort and H(n) count comparators in the merge of two length-B streams. The recurrences and exact total G are

```text
S(0) = 0                    S(n+1) = 2 S(n) + n 2^n + 1
4(S(n)+1) = B(n²−n+4)       H(n) = n B + 1
G(n,m) = S(n)(2n+m) + H(n)(2n+2+2m) + (2B−1)m − B .
```

The last subtraction records the known leaf tags. Before this saving, the Stage 1 expression has an additional two ANDs per batch beyond the polynomial times B. The improved circuit uses 100 ANDs for n=2,m=1 and 390 for n=3,m=1. In particular

```text
4G(n,1) = B(2n³+7n²+23n+12) + 8 − 4B
4G(n,n) = B(3n³+13n²+28n) + 8 − 4B .
```

For positive n the remainder is nonpositive. At width zero constants and the unique permutation are free. Arbitrary positive batch sizes use ceil(k/B) groups with trailing zero padding. The theorem `any_power` gives the exact program debit for k = 2^r with arbitrary r.

### Clean transfer and amortization

The input reindexing is an equivalence from a flat register to the product of k words. Apply the permutation independently to each word and invert the reindexing. The inverse is definitionally the corresponding construction for the inverse permutation. Track 67 cleanup computes and uncomputes both directions, giving a clean circuit using at most twice the sum of their AND costs. This yields the factor four.

Precomposition and sequential composition prove subadditivity for AND programs. For clean paths, embed each typed physical gate into a disjoint bank of wires, keeping the second bank fixed. Run the second path while preserving the first result and the zero scratch. The combined trace is clean. Fekete's lemma now identifies both infima over positive batch sizes with the corresponding per-copy limits. Additivity of a bound on disjoint sums implies φ(k) = k φ(1) along this family. Dividing by k and taking the infimum proves both spectral ceilings.

## 3. Lower bounds and the two-copy identity

The finite difference definition of degree takes the greatest dimension d of an affine binary cube on which the sum of f is nonzero, with zero as fallback. A nonzero parity is a nonzero d-fold Boolean difference. Restrict each independent input to this cube. The product of all k outputs has nonzero parity by factorization of the sum over the product domain. Track 67's `Program.power` puts that product in degree at most M+k for any M-gate program. The parity vanishing lemma on kd variables forces M+k ≥ kd. This includes the indicator lower bound when d ≥ 2.

A product chain and full-cube parity give exact cost n−1 for positive-width conjunction and zero at width zero. Every degree-tight function has exact additive cost for every batch. For two-bit AND the costs at one, two and three copies are 1, 2 and 3. Exponentiation would require 8 ≤ 4+2.

For clean lower bounds assume the input and output affine spaces meet only in constants. This is equivalent, for a permutation, to absence of a nonzero linear combination of output bits that is affine in the input. Fix all blocks but one. Any common affine signal is constant as that block varies. Changing one block at a time proves the property for all k blocks. The two spaces have dimensions kn+1 and intersect in dimension one. Their sum therefore requires at least kn extra dimensions beyond the inputs. Every AND or charged reversible step contributes at most one. The explicit three-bit example tests all three coordinate squares. The identity, in contrast, has free clean paths at every batch size.

For Uhlig's split write the inputs as (a,x) and (b,y), with tails of length n. Compute u = x+a(x+y), v = x+y+u. Evaluate p = f(0,u), q = f(1,v) and r = f(0,y)+f(1,y) as three subfunctions. With t = a(p+q), the two answers are p+t and q+t+(1+a+b)r. The shared tail swap costs n ANDs and the two final products cost two. The formal identity covers all four head-bit pairs.

## 4. Counting without arbitrary gate relabeling

A prefix with j gates has dimension at most n+1+j. Each of the next two operands can be chosen from that space, and each of the m outputs from the final space. Zero products pad shorter programs. Thus at most 2^L maps are described, where

```text
L(n,m,k) = k(2n+k+1) + m(n+k+1).
```

For n ≥ 3 the count improves by four bits per gate. Given operands a,b, set a′ = a+s b+c and b′ = b+t a′+d for four independent bits. Idempotence ensures that a′b′ and ab generate the same extension of the current space. If ab is new, b and a′ are nonconstant. Thus a′ recovers s,c and b′ recovers t,d with the original pair fixed. For a redundant transition there are at least sixteen choices (a,0). Summing these fiber bounds at each level yields a factor 16^k. This argument respects the topological order. Dividing by k! on top of the ordered count lacks such a proof.

At 27 bits, k = 11,559 passes L < 2^n+4k, whereas k = 11,563 fails. At 40 bits k = 1,048,537 passes. The coarser count suffices for all n ≥ 27. Use L ≤ (k+n+m+1)² and compare the squared cubic to 2^n. The cubic with the linear slack grows by at most 4/3 per step from the initial width, so its square grows by less than two. Checking the starting inequality proves the uniform result. The reversible case starts at 28 and compares against 26 times 2^n.

### Stronger reversible count

For b = 2^n, the exponential series gives b^b ≤ exp(b) b!. The bound exp(1)^15 ≤ 2^22 implies 2^K < b! whenever 15K+22b < 15nb. This uses no numerical evaluation of the factorial.

Suppose a clean trace uses at most t Toffolis. If its forward AND cost is at most k, use the first count. Otherwise, removing redundant products shows its cumulative space has dimension at least n+1+k. Track 67 compression produces a trace with at most t−k scratch wires. Set w = n+t−k. Immediately before a charged step, a w-wire affine space has dimension at most w+1. Two controls cost at most 2(w+1) bits. After the product, choose w signals in dimension at most w+2 for the new register. One additional bit allows idle steps. Free gates remain in the current affine space. The final output selection costs n(w+1) bits. The second count therefore uses

```text
D = t(2(w+1)+w(w+2)+1) + n(w+1).
```

The union of the two descriptions uses at most 2^(1+max(L,D)) possibilities. The factorial inequality applies to (n,t,k,w) = (28,84397,84265,160) and (40,6511033,6508873,2200). This proves the stronger clean lower bounds without assuming extra multiplicities of ordered descriptions.

## 5. Tensor certificates

On a word of length m the coefficient is zero unless that word is a permutation. The two characters are the trivial character and the sign. For a cut with r positions, index both sides by full words and select the relevant coordinates. This duplicates rows and columns and includes noninjective words as zero rows or columns. Each nonzero row extends to a permutation. Permutations with the same image of the r positions differ on those positions by a relabeling acting trivially outside them. The character rule makes their rows proportional. Choosing one representative per r-subset gives an invertible diagonal minor. Thus the rational rank is exactly the binomial coefficient for every cut.

In the sparse partial trace, permutations agreeing away from a single mode agree everywhere. The diagonal weights are all one before normalization. Swapping two labels shows equal frequency, and total mass is m!. Each density is I/m. The probability spectra have entropy at most log m by the logarithm tangent inequality. Uniform support frequencies reach equality. For any family of marginal probability spectra containing the actual state, the weighted entropy maximum is also log m for every probability weight vector. This proves saturation for those marginal optimizations without importing a classification theorem for tensor spectra.

At order three the four Glynn terms and five integral terms are verified coordinatewise and identified with the general coefficient definition. The traceless matrices H, E, F in the standard integral basis give tr(Aᵢ Aⱼ Aₖ) = εᵢⱼₖ, an explicit restriction of matrix multiplication. The permanent pencil fails to commute after inverse normalization.

For the lower bounds, form the 9 by 9 Koszul matrix whose entry at ((i,u),(j,v)) is the (i,j) entry of the skew matrix of the vector T(·,u,v). On a simple tensor it factors through a three-dimensional skew matrix annihilating its defining vector, hence has rank at most two. Matrix rank is subadditive. An explicit left inverse gives rank nine for the determinant. For the permanent a single rank-one correction gives an invertible matrix, hence the original rank is at least eight. Consequently at least five and four simple tensors are needed, respectively. Every integral decomposition lifts to the rationals, so the five-term determinant bound is exact over both rings.
