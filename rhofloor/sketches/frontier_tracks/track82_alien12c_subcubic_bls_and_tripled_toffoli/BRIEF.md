# Track 82 · Alien 12C

The checked results concern Boolean AND counts, reversible Toffoli counts, and finite catalytic computations. The entry point is `RhoFloor.Track82.track82_master_capstone`. It joins the exact statements of all 264 public component theorems. The appendix prints those statements with all quantified hypotheses. The modules use the Track 67 and Track 72 models unchanged.

**One requested conclusion is false.** At 16 bits a permutation exists with `Separated F 27 0`. Track 67's `two_end` then gives 43, whereas \(3N-6=42\). The permutation comes from a counting argument. This refutes a ceiling on the method, without asserting any upper bound on the minimum circuit size of that permutation.

## Bounds on amortized computation

Write \(B=\mathbb F_2\). A word on \(X\) is a function \(X\to B\). Affine combinations cost zero. `Program` records cumulative AND gates. `Cost` and `Build` exhibit a computation with a specified budget. A construction's exact gate count gives an upper bound on the minimum. `mc` allows rectangular outputs, `MC` is the square version, and `amort` is Track 72's infimum over positive copy counts.

For \(n\ge1,\ 0\le d\le n+1\) and **every** map \(F:B^n\to B^d\), `batch` computes \(2^n\) independent copies on arbitrary, possibly repeated inputs. The field is \(\mathbb F_{2^{n+1}}\). The schedule has
\[
 C_n=(2n-1)2^{n-1}+(4\cdot2^n-8)+(2n-1)2^n
     =(3n+5/2)2^n-8
\]
field product slots. The first four counts starting at \(n=2\) are 26, 84, 224 and 552. The more general `multipoint` uses a finite field of characteristic two with a \(B\)-algebra structure, at least \(2^{n+1}\) elements, a supplied multiplier, constant one available, all input field signals available and a fixed polynomial of natural degree below \(2^n\). Frobenius squaring uses no ANDs.

For positive \(m\), \(\mu(m)\) is the minimum binary AND count of field multiplication in the selected basis. For \(s,m>0,\ r=\lceil m/s\rceil,\ 2s-1\le k,\ 2r-1\le 2^k\), `kronecker_winograd` gives \(\mu(m)\le(2r-1)\mu(k)\). Define \(D_n=(12n+10)\mu(n+1)\). The following results use the actual Track 72 definitions.

| Scope | Result |
|---|---|
| \(n\ge1,\ d\le n+1,\ F:B^n\to B^d\) | Four times amortized `mc` is at most \(D_n\). |
| \(n\ge1,\ F\) a permutation | Amortized `Tclean` is at most \(D_n\). |
| \(n\ge1\) | \(D_n\le1056n^2 4^{\log^* n}\), with tower base 2 and initial height value 1. |
| \(n\ge1,\ C\in\mathbb N,\ \forall m>0,\ \mu(m)\le Cm\) | \(D_n\le44Cn^2\). |
| \(n\ge29,\ F\) a permutation | Amortized `Tclean` is strictly below \(3n^3+13n^2+28n\). |
| \(n\ge70,\ f:B^n\to B\) | Amortized `costAt` is strictly below \((2n^3+7n^2+23n+12)/4\). |

The proofs use elementary field interpolation and an explicit 13-AND five-bit polynomial product. At \(n=40\), `at_forty` proves \(D_{40}\le198450<213920\). The 13-AND construction actually budgets 171990 there. At \(n=255\), `at_255` proves a strict factor above 5.407 against the **clean** benchmark. The witness \(D_{255}\le9357360\) gives benchmark-to-budget ratios 5.40714 for clean and 3.59330 for scalar MC. These ratios compare bounds. The linear-field-multiplication premise remains conditional. There is no proof of an AKS sorting network or an algebraic-geometry multiplication bound here.

For \(n\ge1\) and any natural \(J\), the unreduced length-\(n\) polynomial convolution has `mc` at least \(J(2n-1)\) on \(J\) blocks. At \(n=2\) the exact cost is \(3J\) and the amortized cost is 3. For field multiplication take a finite field \(K\), a \(B\)-algebra structure, a linear equivalence to \(B^k\) with \(k>0\), and finitely many gates indexed by \(I\). `Products` permits independent ANDs of affine forms mixing all \(2kJ\) bits, arbitrary constants, and affine readout. `Quadratic` requires only the polar identity. Both give
\[
 2k(2^k-1)J\le 2^k |I|.
\]
The four-element field attains \(3J\) in each model. A circuit with nonlinear intermediate operands falls outside the affine-product hypothesis. The unrestricted convolution result has no such restriction.

For binary keys on natural positions, `stable` and `split_range` prove the rank destinations preserve order within each digit and put the two digits in disjoint intervals for \(x<m\). `butterfly` proves opposite output choices when \(x<y\) have equal digits, gap below \(2^{t+1}\), and destination gap divisible by \(2^t\). `radix_work` gives \(Mn(n+1)^2/2\) under the stated per-pass wire charge. `stations` assumes capacity at least \(J\) at each of \(n\) stations. These are routing identities and restricted cost models.

For \(n>0\), a \(k\)-bit address map to `Fin n` and a raw length-\(n\) multiplier costing \(m\), cyclic shift preserving the address has MC at most \(2^k-k-1+m\) and clean cost at most four times this. One may use \(m=\mu(2n)\). The linear conclusion assumes \(2^k=n\) and the linear field bound above. For **surjective** address maps, every \(J\)-copy circuit needs at least \(J(n-1)\) in both models. `rotate_floor` writes the width as \(n+1\).

## Reversible gates, detection and inversion

For every \(N\ge65536\), put \(q=\lfloor N/512\rfloor\). `uniform_family` supplies two even permutations in the clean reversible model with explicit inverse maps. Both have \(r=3q,\ u=r+k+2\). Write \(m=\lceil\log_2 N\rceil+2,\ b=\lfloor(107q+m+28)/m\rfloor+1\).

| Plan | \(k\) | RS length | Inner width \(w\) | Inner distance at least | Clean floor |
|---|---:|---:|---:|---:|---:|
| `false` | \(11q\) | \(\lceil20b/11\rceil\) | \(\lceil11m/5\rceil\) | \(\lfloor w/8\rfloor+1\) | \(2N+8q-2\) |
| `true` | \(12q\) | \(\lceil50b/29\rceil\) | \(\lceil5m/2\rceil\) | \(\lfloor w/7\rfloor+1\) | \(2N+9q-2\) |

At \(N=65536\) these floors are 132094 and 132222. The old floor is 131454. The coefficient of \(q\) rises from 3 to 9 with the same additive subtraction of 2. The first floor uses \(8\lfloor N/512\rfloor\), which can differ from \(\lfloor N/64\rfloor\). The RS rate \(29/50\) is a design rate before length rounding. The greedy volume inequalities hold for every \(m\ge1\) with \(5m\le2w\) for radius \(\lfloor w/7\rfloor\) and \(11m\le5w\) for radius \(\lfloor w/8\rfloor\). Both plans include decoding, local forward and backward evaluation, the moment prescription and the Track 67 detector. The definition is uniform in \(N\), using mathematical choices of bases and finite equivalences. Lean proves correctness and gate lower bounds. Polynomial-time construction of all auxiliary data on a machine is outside the formal statement.

For permutations, `hierarchy` states the following for every natural budget \(t\). Mixed feasibility is equivalent to \(T_{\rm clean}\le t\). Dirty feasibility for some number of borrowed bits implies mixed feasibility. Zero-auxiliary feasibility implies dirty feasibility. Dirty wires range over **all** initial values and must be restored. An empty set of feasible budgets represents infinity.

| Permutation | Clean and mixed | Pure dirty | No auxiliary bits |
|---|---:|---:|---:|
| Three controls and one target | 3 | 4 for every positive borrowed width | impossible |
| Three controls and two targets, both toggled | 3 | 4 at every borrowed width including zero | 4, even parity |

Let \(K\) be a characteristic-two field with \(B\)-algebra structure and \(e:B^N\simeq_B K\). Inversion fixes zero. For \(N>0\) and **nonconstant** Boolean \(f\), degree bounds \(d,k\) on \(f\) and its precomposition with inversion imply \(N\le d+k\). For \(N\ge3\), the map is \(x^{2^N-2}\) in field coordinates, and budgets summing to at most \(N-3\) are separated. Every implementing clean circuit has wire-span dimension at least \(3N-2\) and Toffoli count at least \(2N-3\).

**Limits on detection.** For every permutation and \(N\ge3\), separation fails at \((N-3,N-2)\) and the reverse pair. Thus \(N+j+k\le3N-6\) holds under separation if both budgets are at least \(N-3\), or if both are at most \(N-2\). Equal budgets \(N-2\) fail already for \(N\ge2\). The unrestricted claim fails by `ceiling_counterexample`.

For an injective binary linear detector from middle-layer coefficients on \(2k\) positions to the degree-\(\le r\) moment positions on \(N\) bits, `moore_ceiling` and `moore_log` give
\[
 \binom{2k}{k}\le \sum_{i\le r}\binom Ni,\qquad
 2N+k-r\le(1+\tfrac12\log_2 5)N+\tfrac12\log_2(2k+1).
\]
The last term is sublinear for \(2k\le N\). This bound requires injectivity on the entire indicated coefficient space. In the symmetric relaxation `supported` permits dependence on a linear subspace of dimension at most \(\max(1,2j)\), retaining a free linear wire even at zero budget. For \(N>0\), separation of the two relaxed classes forces \(j+k<N\).

For the supplied four- and five-AND programs, the degree and contraction rank are \((4,7)\) on seven variables and \((5,8)\) on nine. Both exceed \(2k-d+2\). The rank here is the dimension of the image of the leading square-free contraction map. The gate budgets certify constructions without a claim of optimality.

## Catalytic computation

For a finite field of characteristic two and \(q=|K|\), a polynomial of natural degree \(<q-1\) satisfies \(\sum_{s\in K^\times}g(s)=g(0)\). A node has `LineDegree` when every coordinate restricted to every simultaneous affine line has such a polynomial. Every binary \(b\)-bit node has a suitable lift when \(2b<q-1\). On a perfect height-\(h\) tree of these field nodes, evaluation sends \((o,a,c)\) to \((o+\mathrm{value},a,c)\) for arbitrary initial registers. Counting the root and recursive invocations gives \(\sum_{i=0}^h(4(q-1))^i\). The lower bound \((8b)^h\) assumes \(2b<q-1\).

For finite control states \(Q\) and finite dirty contents \(D\), a deterministic transition, specified starts, first halts and exact dirty restoration give \(\sum_{x\in D}t(x)\le |Q||D|\). With nonempty \(D\), the uniform mean is at most \(|Q|\).

`replay_tax` assumes \(2b<q-1,\ s\le\ell,\ 2^s<W(8b)^d\). It proves \(2^\ell<2^{\ell-s}W\,\mathrm{calls}(q,d)\). The numerical witness uses \(q=8,b=3,d=12,W=2^{48},\ell=4096,s=64\). `reverse_wall` assumes positive space and witness size and a natural reverse exponent at least 2. `space_exponents` assumes natural \(k<c\). These are arithmetic checks of the proposed time and space budgets. No complexity-class separation or universal impossibility theorem follows.

## Elaborated statement register

The following blocks are Lean 4.36.0 `#check @…` output for each component in source order within its module. The display opens `RhoFloor`, `Track67`, `Track72`, `Track82`, `Finset`, `Submodule`, `Polynomial` and `Module`. The compiler prints implicit arguments with their types and may shorten inferred binders. The umbrella itself has the balanced conjunction of exactly these leaves. The kernel audit checks the conjunction and direct proof constants.

### Track82AffineProducts

```lean
@affine_plotkin : ∀ {K I : Type} [inst : Field K] [inst_1 : Algebra B K] [inst_2 : Fintype I] {j k : ℕ} [Fintype K]
  (C : Products K I j) (e : K ≃ₗ[B] Cube k), 0 < k → 2 * k * (2 ^ k - 1) * j ≤ 2 ^ k * Fintype.card I
@affine_four : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : K ≃ₗ[B] Cube 2) (j : ℕ),
  Nonempty (Products K (Fin j × Fin 3) j) ∧
    ∀ (I : Type) [inst_2 : Fintype I] (a : Products K I j), 3 * j ≤ Fintype.card I
```

### Track82Asymmetric

```lean
@affine_switch : ∀ {n : ℕ} {g : Word (Cube n)}, g ∈ inputs n → g ∉ 1 → ∃ v, ∀ (x : Cube n), g (x + v) = g x + 1
@orbit : ∀ {n : ℕ},
  ∀ g ∈ inputs n, g ∉ 1 → ∃ A x, Fintype.card A = 2 ^ (2 ^ n / 2) ∧ ∃ e, Function.Injective fun i => g ∘ ⇑(e i)
@orbit_count : ∀ {n : ℕ},
  ∀ g ∈ inputs n,
    g ∉ 1 →
      ∀ (j : ℕ),
        #{F | Cheap (inputs n) j (g ∘ ⇑F)} * 2 ^ (2 ^ n / 2) ≤ 2 ^ bits n 1 j * Fintype.card (Equiv.Perm (Cube n))
@unbalanced : ∀ {n j : ℕ}, n + 1 + bits n 1 j < 2 ^ n / 2 → ∃ F, Separated F j 0
ceiling_counterexample : ∃ F,
  Separated F 27 0 ∧ 3 * 16 - 6 < 16 + 27 + 0 ∧ ∀ (C : CleanToffoliCircuit 16), C.computes ⇑F → 43 ≤ C.toffolis
```

### Track82Batch

```lean
@count_exact : ∀ {n : ℕ}, 1 ≤ n → 2 * count n + 16 = (6 * n + 5) * 2 ^ n
count_small : count 2 = 26 ∧ count 3 = 84 ∧ count 4 = 224 ∧ count 5 = 552
@multipoint : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {n m : ℕ} [CharP K 2] [inst_3 : Fintype K],
  Multiplier K m →
    ∀ {S : Space A},
      1 ≤ S →
        1 ≤ n →
          2 * 2 ^ n ≤ Fintype.card K →
            ∀ (a : ℕ → A → K),
              (∀ i < 2 ^ n, Signal S (a i)) →
                ∀ (P : K[X]),
                  P.natDegree < 2 ^ n → Build S (count n * m) fun T => ∀ i < 2 ^ n, Signal T fun x => eval (a i x) P
@binary_multiplier : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] {n : ℕ} (e : K ≃ₗ[B] Cube n),
  Multiplier K (mc (binaryMul e))
@mu_model : ∀ {m : ℕ}, 0 < m → Multiplier (GF m) (mu m)
@batch : ∀ {n d : ℕ} (F : Cube n → Cube d),
  1 ≤ n → d ≤ n + 1 → Cost (inputs (2 ^ n * n)) (aff (coords (copies (2 ^ n) F))) (count n * mu (n + 1))
```

### Track82Capacity

```lean
@gv_seven : ∀ {m w : ℕ}, 1 ≤ m → 5 * m ≤ 2 * w → 2 ^ m * #(ball w (w / 7)) < 2 ^ w
@gv_eight : ∀ {m w : ℕ}, 1 ≤ m → 11 * m ≤ 5 * w → 2 ^ m * #(ball w (w / 8)) < 2 ^ w
@message_ball : ∀ {n q : ℕ}, n ≤ 512 * (q + 1) → ∀ {k : ℕ}, k ≤ 12 * q → #(ball n (k + 1)) ≤ 2 ^ (83 * q + 28)
@row_budget : ∀ {n q : ℕ}, 512 * q ≤ n → 4 * Nat.clog 2 n ≤ q → 2 ^ (2 * (12 * q)) * width n ≤ n.choose (3 * q)
@row_budget_first : ∀ {n q : ℕ}, 512 * q ≤ n → 5 * Nat.clog 2 n ≤ q → 2 ^ (2 * (11 * q)) * width n ≤ n.choose (3 * q)
```

### Track82Catalytic

```lean
@cm_identity : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] [CharP K 2] (p : K[X]),
  p.natDegree < Fintype.card K - 1 → ∑ s, eval (↑s) p = eval 0 p
@multilinear : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] {b : ℕ},
  2 * b < Fintype.card K - 1 →
    ∀ (f : Cube b → Cube b → Cube b),
      ∃ F,
        LineDegree F ∧
          ∀ (x y : Cube b),
            (F (fun i => if x i = 1 then 1 else 0) fun i => if y i = 1 then 1 else 0) = fun i =>
              if f x y i = 1 then 1 else 0
@cm_line : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] [CharP K 2] {b : ℕ}
  (F : Register K b → Register K b → Register K b),
  LineDegree F → ∀ (x y a c : Register K b), ∑ s, F (↑s • a + x) (↑s • c + y) = F x y
@restore_step : ∀ {K : Type} [inst : Field K] [CharP K 2] {b : ℕ} (F : Register K b → Register K b → Register K b)
  {L R : Registers K b → Registers K b} {x y : Register K b},
  Restores L x →
    Restores R y →
      ∀ (s : Kˣ) (o a c : Register K b), iteration F L R s (o, a, c) = (o + F (↑s • a + x) (↑s • c + y), a, c)
@restore_node : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] [CharP K 2] {b : ℕ}
  (F : Register K b → Register K b → Register K b),
  LineDegree F →
    ∀ {L R : Registers K b → Registers K b} {x y : Register K b},
      Restores L x → Restores R y → Restores (Track82.replay F L R) (F x y)
```

### Track82Chart

```lean
@chart : ∀ {n : ℕ} (v : Cube 2 → Cube n), Function.Injective v → ∃ P, ∀ (i : Cube 2), P (v i + v 0) = i
@complement : ∀ {n : ℕ} (P : Cube n →ₗ[B] Cube 2),
  Function.Surjective ⇑P → ∃ L, ∀ (x y : Cube n), P x = P y → L x = L y → x = y
```

### Track82Code

```lean
@rs_distance : ∀ {b L : ℕ} {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (points : Fin L ↪ K) (x y : Fin b → K),
  x ≠ y → L - b ≤ #{i | ∑ j, x j * points i ^ ↑j ≠ ∑ j, y j * points i ^ ↑j}
```

### Track82Cubic

```lean
@Slice.high : ∀ {X : Type} {S : Space X} {a b c : Word X}, Slice S a b c → a * b * c ∉ S ^ 2
@Slice.rigid : ∀ {X : Type} {S : Space X} {a b c : Word X}, Slice S a b c → Rigid S (a * b * c)
twice_flip : ∀ (n : ℕ), Function.Involutive (flip3 n)
Track82.controls : ∀ (n s : ℕ),
  Slice (aff (borrowed id s)) (Track82.control n s 0) (Track82.control n s 1) (Track82.control n s 2)
endpoints : ∀ (n s : ℕ),
  have S := aff (borrowed id s);
  have T := aff (borrowed (⇑(cubic n)) s);
  T ≤ plus S (Track82.control n s 0 * Track82.control n s 1 * Track82.control n s 2) ∧ ¬T ≤ S ^ 2
@dirty_lower : ∀ {n s t : ℕ}, Dirty (⇑(cubic n)) s t → 4 ≤ t
@clean_iff_mixed : ∀ {n t : ℕ} (F : Equiv.Perm (Cube n)), Tclean F ≤ t ↔ Mixed (⇑F) t
@hierarchy : ∀ {n : ℕ} (F : Equiv.Perm (Cube n)) (t : ℕ),
  (Tclean F ≤ t ↔ Mixed (⇑F) t) ∧ ((∃ s, Dirty (⇑F) s t) → Mixed (⇑F) t) ∧ (Dirty (⇑F) 0 t → ∃ s, Dirty (⇑F) s t)
clean_lower : ∀ (n : ℕ), 3 ≤ Tclean (cubic n)
```

### Track82Decoder

```lean
@Plan.fits_point : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (z : Cube (saltSize r k)) (i : Fin 3),
  L.fits (L.point a p z i) (Plan.label a i)
@Plan.unique_tag : ∀ {n r k : ℕ} (L : Plan n r k) {x : Cube n} {s t : Label n k}, L.fits x s → L.fits x t → s = t
@Plan.unpack_scramble : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (z : Plan.Salt r k),
  L.unpack a (↑z) ((L.scramble a p) ↑z) = p
@Plan.candidate_point : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (z : Plan.Salt r k) (i : Fin 3),
  L.candidate (L.point a p (↑z) i) a i = some ⟨a, (p, z, i)⟩
@Plan.decode_encode : ∀ {n r k : ℕ} (L : Plan n r k) (q : L.Address), L.decode (L.encode q) = some q
@Plan.decode_outside : ∀ {n r k : ℕ} (L : Plan n r k), ∀ x ∉ Set.range L.encode, L.decode x = none
@Plan.local_correct : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (x : Cube n),
  L.localEval T false x = (L.perm T) x ∧ L.localEval T true x = (L.inverse T) x
```

### Track82Direct

```lean
@affine_parity : ∀ {n : ℕ} {f : Word (Cube n)}, f ∈ inputs n → ∀ (x y : Cube n), f 0 + f x + f y + f (x + y) = 0
@polar_direct : ∀ {n m j : ℕ} (F : Cube n → Cube m),
  F 0 = 0 → (∀ (i : Fin m), ∃ a b, F a = 0 ∧ F b = 0 ∧ F (a + b) = Pi.single i 1) → j * m ≤ mc (copies j F)
@asPoly_single : ∀ {n : ℕ} (i : Fin n), asPoly (Pi.single i 1) = X ^ ↑i
@convolution_floor : ∀ {n : ℕ}, 1 ≤ n → ∀ (j : ℕ), j * (2 * n - 1) ≤ mc (copies j (convolution n))
@convolution_upper : ∀ {n m : ℕ}, 0 < n → Raw n m → mc (convolution n) ≤ m
mul_two_exact : ∀ (j : ℕ), mc (copies j (convolution 2)) = j * 3
mul_two_amort : (amort fun j => mc (copies j (convolution 2))) = 3
```

### Track82Dirty

```lean
@diff_apply : ∀ {X : Type} (σ : X → X) (f : Word X) (x : X), (diff σ) f x = f (σ x) + f x
@fixed_bank : ∀ {I X : Type} {x : Reg I X} {s : Finset I} (σ : X → X),
  (∀ j ∈ s, x j ∘ σ = x j) → ∀ a ∈ Track67.bank x s, (diff σ) a = 0
@const_delta : ∀ {X : Type} {S : Space X} {c a : Word X} (σ : X → X),
  (∀ f ∈ S, (diff σ) f ∈ 1) → Rigid S c → a ∈ plus S c → (diff σ) a ∈ S → 1 ≤ S → (diff σ) a ∈ 1
@change_product : ∀ {X : Type} {S U : Space X} {c a b : Word X} (σ : X → X),
  U ≤ S ^ 2 →
    1 ≤ S →
      Rigid S c →
        (∀ f ∈ S, (diff σ) f ∈ 1) →
          (∀ f ∈ U, (diff σ) f = 0 → f ∈ S) →
            a ∈ U →
              b ∈ U →
                (diff σ) a = 1 →
                  (diff σ) b = 0 ∨ (diff σ) b = 1 →
                    (∃ z ∈ U, a * b + z ∈ plus S c) → (∀ z ∈ U, (diff σ) z ∈ 1) → a * b ∈ S ^ 2
@exchange_extra : ∀ {X : Type} {V T : Space X} {a b : Word X}, V ≤ plus T a → b ∈ V → b ∉ T → V ≤ plus T b
@middle_product : ∀ {I X : Type} {S U V T : Space X} {c : Word X} [inst : Fintype I],
  1 ≤ S →
    T ≤ plus S c →
      ¬T ≤ S ^ 2 →
        U ≤ S ^ 2 → Hop I U V → Hop I V T → ∃ a ∈ U, ∃ b ∈ U, a ∉ S ∧ a * b ∉ S ^ 2 ∧ ∃ z ∈ U, a * b + z ∈ plus S c
@first_shift : ∀ {I X : Type} {S U : Space X} [inst : Fintype I] [inst_1 : Fintype X] [Nonempty X],
  Hop I S U →
    ¬U ≤ S →
      Fintype.card X = Fintype.card (Word I) →
        (∀ (x y : X), (∀ f ∈ S, f x = f y) → x = y) →
          ∃ σ, (∀ f ∈ S, (diff σ) f ∈ 1) ∧ (∀ f ∈ U, (diff σ) f ∈ 1) ∧ ∀ f ∈ U, (diff σ) f = 0 → f ∈ S
@dirty_four : ∀ {I X : Type} {S T : Space X} {c : Word X} [inst : Fintype I] [inst_1 : Fintype X] [Nonempty X] {t : ℕ},
  1 ≤ S →
    T ≤ plus S c →
      ¬T ≤ S ^ 2 →
        Fintype.card X = Fintype.card (Word I) →
          (∀ (x y : X), (∀ f ∈ S, f x = f y) → x = y) → Rigid S c → Walk I S t T → 4 ≤ t
```

### Track82Duality

```lean
@inv_read : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (x : Cube n),
  e ((inversion e) x) = (e x)⁻¹
@inv_power : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K),
  3 ≤ n → ∀ (x : Cube n), e ((inversion e) x) = e x ^ (2 ^ n - 2)
@full_pow : ∀ {n : ℕ} {K : Type} [inst : Field K] (x : K), fpow univ x = x ^ (2 ^ n - 1)
@full_one : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (x : K),
  x ≠ 0 → fpow univ x = 1
@pow_dual : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (s : Finset (Fin n)),
  s.Nonempty → sᶜ.Nonempty → ∀ (x : K), fpow s x⁻¹ = fpow sᶜ x
@fpow_signal : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2]
  (s : Finset (Fin n)), Signal (inputs n ^ #s) fun x => fpow s (e x)
@vanish_above : ∀ {n d : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2]
  {f : Word (Cube n)}, f ∈ inputs n ^ d → ∀ {s : Finset (Fin n)}, d < #s → coeff e f s = 0
@inverse_coeff : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (f : Word (Cube n))
  (s : Finset (Fin n)), s.Nonempty → sᶜ.Nonempty → coeff e (f ∘ ⇑(inversion e)) s = coeff e f sᶜ
@reconstruct : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2],
  0 < n → ∀ (f : Word (Cube n)) (y : Cube n), ∑ s, coeff e f s * fpow s (e y) + ∑ x, f x • 1 = f y • 1
@degree_spectrum : ∀ {n d : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2],
  0 < n → ∀ (f : Word (Cube n)), f ∈ inputs n ^ d ↔ ∀ (s : Finset (Fin n)), d < #s → coeff e f s = 0
@dual_degree : ∀ {n d k : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2],
  0 < n → ∀ f ∈ inputs n ^ d, f ∘ ⇑(inversion e) ∈ inputs n ^ k → f ∉ 1 → n ≤ d + k
@inverse_separation : ∀ {n d k : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2],
  d + k ≤ n - 3 → 3 ≤ n → Separated (inversion e) d k
@inverse_floor : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2],
  3 ≤ n → ∀ (C : CleanToffoliCircuit n), C.computes ⇑(inversion e) → 3 * n - 2 ≤ dim C.W ∧ 2 * n - 3 ≤ C.toffolis
@inverse_minimum : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) [CharP K 2],
  3 ≤ n → 2 * n - 3 ≤ Tclean (inversion e)
```

### Track82Encoding

```lean
@Plan.left_size : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k), #(L.left a) = r
@Plan.right_size : ∀ {n k : ℕ} (a : Key n k), #(Plan.right a) ≤ k + 1
@Plan.patch_off : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (i : Fin 3),
  ∀ j ∉ L.face a i, L.patch a p i j = 0
@Plan.face_size : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (i : Fin 3), #(L.face a i) ≤ k + 1
@Plan.free : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (i : Fin 3) (j : Fin (saltSize r k) ⊕ Fin (saltSize r k)),
  (L.loc a i) j ∉ Set.range ⇑L.header ∧ (L.loc a i) j ∉ L.face a i
@Plan.at_zero : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (i : Fin 3),
  L.point a p 0 i = L.base a i + L.patch a p i
@Plan.read_payload : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (z : Cube (saltSize r k)) (i : Fin 3)
  (j : Fin (saltSize r k) ⊕ Fin (saltSize r k)), L.point a p z i ((L.loc a i) j) = (L.payload a p) z j
@Plan.read_header : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (z : Cube (saltSize r k)) (i : Fin 3)
  (j : Fin L.t), L.header j ∉ L.face a i → L.point a p z i (L.header j) = L.code.encode (Plan.label a i) j
@Plan.recover_tag : ∀ {n r k : ℕ} (L : Plan n r k) {a b : Key n k} {p : L.Data a} {q : L.Data b}
  {z w : Cube (saltSize r k)} {i j : Fin 3}, L.point a p z i = L.point b q w j → a = b ∧ i = j
@Plan.recover_data : ∀ {n r k : ℕ} (L : Plan n r k) {a : Key n k} {p q : L.Data a} {z w : Plan.Salt r k} {i : Fin 3},
  L.point a p (↑z) i = L.point a q (↑w) i → p = q ∧ z = w
@Plan.disjoint : ∀ {n r k : ℕ} (L : Plan n r k), Function.Injective L.encode
```

### Track82Family

```lean
@strong_parameters : ∀ {q m b L w : ℕ},
  128 ≤ q →
    18 ≤ m →
      5 * (m - 2) ≤ q →
        107 * q + m + 28 < m * b →
          m * b ≤ 107 * q + 2 * m + 28 →
            L = (50 * b + 28) / 29 →
              w = (5 * m + 1) / 2 → 2 * (12 * q + 1) < (L - b) * (w / 7 + 1) ∧ L * w + 42 * q + 5 ≤ 512 * q
@first_parameters : ∀ {q m b L w : ℕ},
  128 ≤ q →
    18 ≤ m →
      5 * (m - 2) ≤ q →
        107 * q + m + 28 < m * b →
          m * b ≤ 107 * q + 2 * m + 28 →
            L = (20 * b + 10) / 11 →
              w = (11 * m + 4) / 5 → 2 * (11 * q + 1) < (L - b) * (w / 8 + 1) ∧ L * w + 39 * q + 5 ≤ 512 * q
@uniform_family : ∀ {n : ℕ} (hn : 65536 ≤ n) (second : Bool),
  have L := highPlan hn second;
  L.backward = L.family⁻¹ ∧
    Equiv.Perm.sign L.family = 1 ∧
      2 * n + (if second = true then 9 else 8) * (n / 512) - 2 ≤ Tclean L.family ∧
        ∀ (C : CleanToffoliCircuit n),
          C.computes ⇑L.family → 2 * n + (if second = true then 9 else 8) * (n / 512) - 2 ≤ C.toffolis
endpoint : 2 * 65536 + 9 * (65536 / 512) - 2 = 132222 ∧
  2 * 65536 + 8 * (65536 / 512) - 2 = 132094 ∧ 2 * 65536 + 3 * (65536 / 512) - 2 = 131454
```

### Track82Five

```lean
raw_five : Raw 5 13
```

### Track82Hops

```lean
@Walk.join : ∀ {I X : Type} [inst : Fintype I] {S T U : Space X} {t u : ℕ},
  Walk I S t T → Walk I T u U → Walk I S (t + u) U
@Walk.pad : ∀ {I X : Type} [inst : Fintype I] {S T : Space X} {t u : ℕ}, Walk I S t T → t ≤ u → Walk I S u T
@to_walk : ∀ {I X : Type} [inst : Fintype I] [Fintype X] {t : ℕ} {x y : Reg I X} {W : Space X}
  (p : Track67.Path x y t W), Walk I (aff x) t (aff y)
@Hop.ends : ∀ {I X : Type} [inst : Fintype I] {S T : Space X},
  Hop I S T → ∃ a b, a ∈ S ∧ b ∈ S ∧ a ∈ T ∧ b ∈ T ∧ T ≤ plus S (a * b) ∧ S ≤ plus T (a * b)
@affine_quadratic : ∀ {X : Type} {S : Space X}, 1 ≤ S → S ≤ S ^ 2
@Hop.quadratic : ∀ {I X : Type} [inst : Fintype I] {S T : Space X}, Hop I S T → 1 ≤ S → T ≤ S ^ 2
@one_extra : ∀ {X : Type} {S T : Space X} {c : Word X},
  T ≤ plus S c → 1 ≤ S → ¬T ≤ S ^ 2 → c ∉ S ^ 2 ∧ ∀ a ∈ T, a ∈ S ^ 2 → a ∈ S
@last_hop : ∀ {I X : Type} [inst : Fintype I] {S T V : Space X} {c : Word X},
  T ≤ plus S c → 1 ≤ S → ¬T ≤ S ^ 2 → Hop I V T → ¬V ≤ S ^ 2
@clean_three : ∀ {I X : Type} [inst : Fintype I] {S T : Space X} {t : ℕ} {c : Word X},
  T ≤ plus S c → 1 ≤ S → ¬T ≤ S ^ 2 → Walk I S t T → 3 ≤ t
```

### Track82Idempotence

```lean
term_mul : ∀ (n a b : ℕ), term n (a ||| b) = term n a * term n b
@anf_wire : ∀ {n : ℕ} (i : Fin n), anf n [2 ^ ↑i] ∈ inputs n
@anf_cons : ∀ {n : ℕ} (m : ℕ) (p : List ℕ), anf n (m :: p) = term n m + anf n p
@anf_add : ∀ {n : ℕ} (p q : List ℕ), anf n (p ++ q) = anf n p + anf n q
@anf_normal : ∀ {n : ℕ} (p : List ℕ), anf n (Track82.normalize p) = anf n p
@anf_mul : ∀ {n : ℕ} (p q : List ℕ), anf n (times p q) = anf n p * anf n q
@leading_program : ∀ {n : ℕ}, 7 ≤ n → Build (inputs n) 4 fun T => anf n gateA ∈ T ∧ anf n gateD ∈ T
five_program : Cheap (inputs 9) 5 (anf 9 gateE)
```

### Track82Interpolate

```lean
@Track82.bank : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {m d : ℕ},
  Multiplier K m →
    1 ≤ S →
      ∀ (a b : Fin d → A → K),
        (∀ (i : Fin d), Signal S (a i)) →
          (∀ (i : Fin d), Signal S (b i)) → Build S (d * m) fun T => ∀ (i : Fin d), Signal T fun x => a i x * b i x
@Signal.amap : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {u : A → K},
  Signal S u → ∀ (f : K →+ K), Signal S fun x => f (u x)
@PolyWord.up : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S T : Space A} {p : A → K[X]},
  PolyWord S p → S ≤ T → PolyWord T p
@PolyWord.atPoint : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {p : A → K[X]},
  PolyWord S p → ∀ (z : K), Signal S fun x => eval z (p x)
@PolyWord.transform : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {p : A → K[X]},
  PolyWord S p → ∀ (g : K[X] →+ K[X]), PolyWord S fun x => g (p x)
@PolyWord.add : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {p q : A → K[X]},
  PolyWord S p → PolyWord S q → PolyWord S fun x => p x + q x
@PolyWord.term : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {u : A → K},
  Signal S u → ∀ (r : K[X]), PolyWord S fun x => C (u x) * r
@interpolation : ∀ {K : Type} [inst : Field K] {d : ℕ} (z : Fin d ↪ K) (p : K[X]),
  p.natDegree < d → p = ∑ i, C (eval (z i) p) * Lagrange.basis univ (⇑z) i
@interpolate_word : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {d : ℕ} {p : A → K[X]}
  (z : Fin d ↪ K), (∀ (x : A), (p x).natDegree < d) → (∀ (i : Fin d), Signal S fun x => eval (z i) (p x)) → PolyWord S p
@poly_product : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {m d : ℕ} {p q : A → K[X]}
  [inst_2 : Fintype K],
  Multiplier K m →
    1 ≤ S →
      PolyWord S p →
        PolyWord S q →
          d ≤ Fintype.card K →
            (∀ (x : A), (p x * q x).natDegree < d) → Build S (d * m) fun T => PolyWord T fun x => p x * q x
@unit_product : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {m d : ℕ} {p q : A → K[X]}
  [inst_2 : Fintype K],
  Multiplier K m →
    1 ≤ S →
      PolyWord S p →
        PolyWord S q →
          d < Fintype.card K →
            (∀ (x : A), (p x * q x).natDegree ≤ d) →
              (∀ (x : A), eval 0 (p x * q x) = 1) → Build S (d * m) fun T => PolyWord T fun x => p x * q x
@transpose : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {m d : ℕ} {q : A → K[X]}
  [inst_2 : Fintype K],
  Multiplier K m →
    1 ≤ S →
      PolyWord S q →
        2 * d ≤ Fintype.card K →
          (∀ (x : A), (q x).natDegree ≤ d) →
            ∀ {l : A → K[X] →ₗ[K] K},
              Functional S (2 * d) l →
                Build S (2 * d * m) fun T => Functional T d fun x => l x ∘ₗ LinearMap.mulRight K (q x)
```

### Track82Kronecker

```lean
@chunk_degree : ∀ {s : ℕ}, 0 < s → ∀ (i : ℕ) (p : B[X]), (chunk s i p).natDegree < s
@chunk_word : ∀ {A : Type} {S : Space A} (s i : ℕ) {p : A → B[X]}, PolyWord S p → PolyWord S fun x => chunk s i (p x)
@expand_chunks : ∀ {s r : ℕ} (p : B[X]), p.natDegree < s * r → ∑ i ∈ range r, chunk s i p * X ^ (s * i) = p
@pack_degree : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] {r : ℕ} (b : K) (s : ℕ),
  0 < r → ∀ (p : B[X]), (packPoly b s r p).natDegree < r
@pack_word : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {s : ℕ} (b : K),
  0 < s → ∀ (r : ℕ) {p : A → B[X]}, PolyWord S p → PolyWord S fun x => packPoly b s r (p x)
@Track82.expand_one : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : PowerBasis B K) (s : ℕ) {i d : ℕ},
  i < d → ∀ (p : B[X]), p.natDegree < e.dim → (expandPoly e s d) (C ((aeval e.gen) p) * X ^ i) = X ^ (s * i) * p
@expand_product : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] {s r : ℕ} (e : PowerBasis B K),
  0 < s →
    2 * s - 1 ≤ e.dim →
      ∀ (p q : B[X]),
        p.natDegree < s * r →
          q.natDegree < s * r → (expandPoly e s (2 * r - 1)) (packPoly e.gen s r p * packPoly e.gen s r q) = p * q
@decode_word : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} (e : PowerBasis B K) (s d : ℕ)
  {p : A → K[X]}, PolyWord S p → PolyWord S fun x => (expandPoly e s d) (p x)
@kw_raw : ∀ {s r k m : ℕ},
  0 < s → 0 < r → 2 * s - 1 ≤ k → 2 * r - 1 ≤ 2 ^ k → Multiplier (GF k) m → Raw (s * r) ((2 * r - 1) * m)
@blocks_spec : ∀ {s n : ℕ}, 0 < n → 0 < s → n ≤ s * blocks n s ∧ s * blocks n s < n + s
@kronecker_winograd : ∀ {s k n : ℕ},
  0 < n → 0 < s → 2 * s - 1 ≤ k → 2 * blocks n s - 1 ≤ 2 ^ k → mu n ≤ (2 * blocks n s - 1) * mu k
```

### Track82Leading

```lean
masks_four : gateD.Nodup ∧ (∀ i ∈ gateD, i < 128) ∧ topDegree gateD = 4 ∧ leading gateD = fourth
masks_five : gateE.Nodup ∧ (∀ i ∈ gateE, i < 512) ∧ topDegree gateE = 5 ∧ leading gateE = fifth
four_failure : Cheap (inputs 7) 4 (anf 7 gateD) ∧
  topDegree gateD = 4 ∧ essential 7 gateD = 7 ∧ 2 * 4 - 4 + 2 < essential 7 gateD
five_failure : Cheap (inputs 9) 5 (anf 9 gateE) ∧
  topDegree gateE = 5 ∧ essential 9 gateE = 8 ∧ 2 * 5 - 5 + 2 < essential 9 gateE
```

### Track82Mixed

```lean
@Plan.point_linear : ∀ {n r k : ℕ} (L : Plan n r k) (a : Key n k) (p : L.Data a) (i : Fin 3),
  aff (coords fun z => L.point a p z i) ≤ aff (coords id)
@Plan.without_salt : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (a : Key n k) (p : L.Data a) (i : Fin 3)
  (s t : Finset (Fin n)),
  #s + #t < saltSize r k → ∑ z, L.changeAt T (Mono s) (Mono t) a p (↑z) i = L.changeAt T (Mono s) (Mono t) a p 0 i
@Plan.block : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (a : Key n k) (s t : Finset (Fin n)),
  #s + #t < saltSize r k →
    0 < r →
      (T a = 1 → 0 < #(Plan.right a)) →
        ∑ p, ∑ z, ∑ i, L.changeAt T (Mono s) (Mono t) a p (↑z) i =
          T a * faceSum (L.left a) (L.base a 0) (Mono s) * faceSum (Plan.right a) (L.base a 1) (Mono t)
```

### Track82Moore

```lean
middle : ∀ (k : ℕ), 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k
@moore_ceiling : ∀ {n k r : ℕ} (D : Word (Layer (Fin (2 * k)) k) →ₗ[B] Word ↥(ball n r)),
  (∀ (v : Word (Layer (Fin (2 * k)) k)), D v = 0 → v = 0) →
    (2 * k).choose k ≤ #(ball n r) ∧ 4 ^ (2 * n + k) ≤ (2 * k + 1) * 4 ^ r * 20 ^ n
@support_ceiling : ∀ {n k : ℕ},
  0 < n →
    ∀ (F G : Equiv.Perm (Cube n)) {j : ℕ},
      (∀ (f : Word (Cube n)), supported (⇑F) j f → supported (⇑G) k f → f ∈ 1) → j + k < n
@moore_log : ∀ {n k r : ℕ} (D : Word (Layer (Fin (2 * k)) k) →ₗ[B] Word ↥(ball n r)),
  (∀ (v : Word (Layer (Fin (2 * k)) k)), D v = 0 → v = 0) →
    2 * ↑n + ↑k - ↑r ≤ (1 + Real.log 5 / (2 * Real.log 2)) * ↑n + Real.log (2 * ↑k + 1) / (2 * Real.log 2)
```

### Track82Newton

```lean
@cut_dvd : ∀ {K : Type} [inst : Field K] (p : K[X]) (d : ℕ), X ^ d ∣ p - p %ₘ X ^ d
@cut_lt : ∀ {K : Type} [inst : Field K] {d : ℕ} (p : K[X]), 0 < d → (p %ₘ X ^ d).natDegree < d
@newton_step : ∀ {K : Type} [inst : Field K] {d : ℕ} [CharP K 2] (a b : K[X]),
  X ^ d ∣ a * b - 1 → X ^ (2 * d) ∣ a * (a %ₘ X ^ (2 * d) * b ^ 2 %ₘ X ^ (2 * d)) - 1
@poly_square : ∀ {A K : Type} [inst : Field K] [CharP K 2] [inst_2 : Algebra B K] {S : Space A} {p : A → K[X]},
  PolyWord S p → PolyWord S fun x => p x ^ 2
@reciprocal : ∀ {A K : Type} [inst : Field K] {m : ℕ} [CharP K 2] [inst_2 : Algebra B K] {S : Space A} {p : A → K[X]}
  [inst_3 : Fintype K],
  Multiplier K m →
    1 ≤ S →
      PolyWord S p →
        (∀ (x : A), eval 0 (p x) = 1) →
          ∀ (n : ℕ),
            1 ≤ n →
              2 * 2 ^ n ≤ Fintype.card K →
                Build S ((4 * 2 ^ n - 8) * m) fun T =>
                  ∃ b, PolyWord T b ∧ ∀ (x : A), (b x).natDegree < 2 ^ n ∧ X ^ 2 ^ n ∣ p x * b x - 1
@geometric_read : ∀ {K : Type} [inst : Field K] {d : ℕ} (p : K[X]) (a : K),
  X ^ d ∣ p * (1 - C a * X) - 1 → ∀ i < d, p.coeff i = a ^ i
```

### Track82Parity

```lean
@blind_coord : ∀ {I : Type} [inst : DecidableEq I] {i j : I}, j ≠ i → Blind i fun x => x j
@pulse_perm : ∀ {I : Type} [inst : DecidableEq I] (i : I) (f : Word I → B), Blind i f → Function.Involutive (pulse i f)
@pulse_even : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {i j : I},
  i ≠ j → ∀ (f : Word I → B), Blind i f → Blind j f → ∃ p, Equiv.Perm.sign p = 1 ∧ ∀ (x : Word I), p x = pulse i f x
@spare : ∀ {I : Type} [inst : Fintype I] [DecidableEq I], 4 ≤ Fintype.card I → ∀ (i j k : I), ∃ a, i ≠ a ∧ j ≠ a ∧ k ≠ a
@path_sign : ∀ {I X : Type} [inst : Fintype I] [inst_1 : DecidableEq I],
  4 ≤ Fintype.card I →
    ∀ {x y : Reg I X} {t : ℕ} {W : Space X} (p : Track67.Path x y t W),
      ∃ e, Equiv.Perm.sign e = 1 ∧ ∀ (z : X), (e fun i => x i z) = fun i => y i z
@no_aux_even : ∀ {n t : ℕ}, 4 ≤ n → ∀ (F : Equiv.Perm (Cube n)), Dirty (⇑F) 0 t → Equiv.Perm.sign F = 1
```

### Track82Plane

```lean
@plane_cost : ∀ {n k : ℕ} {X : Type} (v : Cube 2 → Cube n),
  Function.Injective v →
    ∀ (V : X → Cube n), (k = 0 → ∃ l, v = ⇑l) → Cheap (aff (coords V)) (k + (n - 3)) (planeTest v V)
@plane_witness : ∀ {n : ℕ},
  3 ≤ n →
    ∀ (F G : Equiv.Perm (Cube n)) {j k : ℕ},
      n - 3 ≤ j → n - 2 ≤ k → ∃ f, Cheap (aff (coords ⇑F)) j f ∧ Cheap (aff (coords ⇑G)) k f ∧ f ∉ 1
@balanced_ceiling : ∀ {n : ℕ},
  3 ≤ n → ∀ (F : Equiv.Perm (Cube n)) {j k : ℕ}, Separated F j k → n - 3 ≤ j → n - 3 ≤ k → n + j + k ≤ 3 * n - 6
@capped_budgets : ∀ {n : ℕ},
  3 ≤ n → ∀ (F : Equiv.Perm (Cube n)) {j k : ℕ}, Separated F j k → j ≤ n - 2 → k ≤ n - 2 → n + j + k ≤ 3 * n - 6
@equal_budgets : ∀ {n : ℕ}, 2 ≤ n → ∀ (F : Equiv.Perm (Cube n)), ¬Separated F (n - 2) (n - 2)
```

### Track82Plotkin

```lean
@probe_add : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] {j : ℕ} (f : K →ₗ[B] B) (w z v : Fin j → K),
  probe f (w + z) v = probe f w v + probe f z v
@polar_read : ∀ {K I : Type} [inst : Field K] [inst_1 : Algebra B K] [inst_2 : Fintype I] {j : ℕ} (C : Quadratic K I j)
  (f : K →ₗ[B] B) (w : Fin j → K) (x y : Pairs K j),
  f (∑ l, w l * ((x l).1 * (y l).2 + (x l).2 * (y l).1)) =
    ∑ i, ((C.a i) x * (C.b i) y + (C.b i) x * (C.a i) y) * probe f w (C.c i)
@polar_weight : ∀ {K I : Type} [inst : Field K] [inst_1 : Algebra B K] [inst_2 : Fintype I] {j k : ℕ}
  [inst_3 : Fintype K] (C : Quadratic K I j) (f : K →ₗ[B] B) (t : K),
  f t = 1 → Fintype.card K = 2 ^ k → ∀ (w : Fin j → K), k * #{l | w l ≠ 0} ≤ #{i | probe f w (C.c i) ≠ 0}
@half_active : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] {j : ℕ} [inst_2 : Fintype K] (f : K →ₗ[B] B)
  (v : Fin j → K), (2 * ∑ w, if probe f w v ≠ 0 then 1 else 0) ≤ Fintype.card (Fin j → K)
@block_total : ∀ {K : Type} [inst : Field K] {j : ℕ} [inst_1 : Fintype K] (l : Fin j),
  (Fintype.card K * ∑ w, if w l ≠ 0 then 1 else 0) = Fintype.card (Fin j → K) * (Fintype.card K - 1)
@plotkin : ∀ {K I : Type} [inst : Field K] [inst_1 : Algebra B K] [inst_2 : Fintype I] {j k : ℕ} [Fintype K]
  (C : Quadratic K I j) (e : K ≃ₗ[B] Cube k), 0 < k → 2 * k * (2 ^ k - 1) * j ≤ 2 ^ k * Fintype.card I
@f4_product : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : K ≃ₗ[B] Cube 2) (x y : K),
  have a := e.symm (Pi.single 0 1);
  have b := e.symm (Pi.single 1 1);
  x * y =
    (e x 0 * e y 0) • (a * a - a * b) + (e x 1 * e y 1) • (b * b - a * b) +
      ((e x 0 + e x 1) * (e y 0 + e y 1)) • (a * b)
@quadratic_four : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : K ≃ₗ[B] Cube 2) (j : ℕ),
  Nonempty (Quadratic K (Fin j × Fin 3) j) ∧
    ∀ (I : Type) [inst_2 : Fintype I] (a : Quadratic K I j), 3 * j ≤ Fintype.card I
```

### Track82Power

```lean
@unpack_power : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : PowerBasis B K),
  ∀ i < e.dim, (unpack e) (e.gen ^ i) = X ^ i
@unpack_eval : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : PowerBasis B K) (p : B[X]),
  p.natDegree < e.dim → (unpack e) ((aeval e.gen) p) = p
@eval_unpack : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : PowerBasis B K) (x : K),
  (aeval e.gen) ((unpack e) x) = x
@deg_unpack : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : PowerBasis B K) (x : K),
  0 < e.dim → ((unpack e) x).natDegree < e.dim
@poly_of_linear : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {u : A → K},
  Signal S u → ∀ (l : K →ₗ[B] B[X]), PolyWord S fun x => l (u x)
@PolyWord.evalAt : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {n : ℕ} {p : A → B[X]},
  PolyWord S p → ∀ (a : K), (∀ (x : A), (p x).natDegree < n) → Signal S fun x => (aeval a) (p x)
@raw_to_multiplier : ∀ {n m : ℕ}, Raw n m → 0 < n → Multiplier (GF n) m
@mu_le : ∀ {n m : ℕ}, 0 < n → Multiplier (GF n) m → mu n ≤ m
@raw_bound : ∀ {n m : ℕ}, 0 < n → Raw n m → mu n ≤ m
```

### Track82Prescription

```lean
@Plan.triangular : ∀ {n r k : ℕ} (L : Plan n r k),
  0 < r →
    ∀ (T : Table n k),
      Graded T →
        ∀ (i : Row n k) (t : Finset (Fin n)) (ht : #t ≤ k + 1),
          #t ≤ #i.1 → (moment (L.test i)) (mon (coords ⇑(L.perm T)) t) = T (i, col t ht)
@Plan.read_bit : ∀ {n r k d : ℕ} (L : Plan n r k) (s : Layer (Fin (2 * k)) d) (j : Fin (width n)) (f : Word (Cube n)),
  (fieldBits n) ((wedgeBits n k d) ((L.blockRead d) f) s) j = (moment (L.test (↑s, j))) f
@Plan.realizes : ∀ {n r k d : ℕ} (L : Plan n r k),
  0 < r → d ≤ k → Reads (coords ⇑L.family) (liftF L.family k) (d + 1) (L.blockRead (d + 1))
@Plan.detects : ∀ {n r k : ℕ} (L : Plan n r k), 0 < r → Layout.Detects L.family r k
```

### Track82Rates

```lean
height_growth : ∀ (h : ℕ), h + 1 ≤ heightBound h
logStar_spec : ∀ (n : ℕ), n ≤ heightBound (logStar n) ∧ ∀ (h : ℕ), n ≤ heightBound h → logStar n ≤ h
@kw_step : ∀ {n : ℕ}, 256 < n → ∃ k, 0 < k ∧ k ≤ Nat.clog 2 n + 1 ∧ ∃ c, mu n ≤ c * mu k ∧ c * k ≤ 4 * n
@elementary_mu : ∀ {n : ℕ} (h : ℕ), 0 < n → n ≤ 2 * heightBound h → mu n ≤ 24 * n * 4 ^ h
@mc_rate : ∀ {n d : ℕ} (F : Cube n → Cube d),
  1 ≤ n → d ≤ n + 1 → (4 * amort fun j => mc (copies j F)) ≤ ↑(Track82.debit n)
@clean_rate : ∀ {n : ℕ} (F : Equiv.Perm (Cube n)), 1 ≤ n → amort (cleanAt F) ≤ ↑(Track82.debit n)
@scalar_improvement : ∀ {n : ℕ} (f : Cube n → B), 70 ≤ n → amort (costAt f) < poly n
@reversible_improvement : ∀ {n : ℕ} (F : Equiv.Perm (Cube n)), 29 ≤ n → amort (cleanAt F) < ↑(reversible n)
@elementary_rate : ∀ {n : ℕ}, 1 ≤ n → Track82.debit n ≤ 1056 * n ^ 2 * 4 ^ logStar n
@linear_rate : ∀ {n : ℕ} (C : ℕ), (∀ (m : ℕ), 0 < m → mu m ≤ C * m) → 1 ≤ n → Track82.debit n ≤ 44 * C * n ^ 2
```

### Track82Raw

```lean
@Raw.narrow : ∀ {m n j : ℕ}, Raw n m → j ≤ n → Raw j m
@bit_signal : ∀ {A : Type} {S : Space A} {a : Word A}, a ∈ S → Signal S a
@PolyWord.get : ∀ {A : Type} {S : Space A} {p : A → B[X]}, PolyWord S p → ∀ (i : ℕ), (fun x => (p x).coeff i) ∈ S
raw_one : Raw 1 1
@PolyWord.fixed : ∀ {A : Type} {S : Space A} {p : A → B[X]}, PolyWord S p → ∀ (r : B[X]), PolyWord S fun x => r * p x
@PolyWord.sub : ∀ {A : Type} {S : Space A} {p q : A → B[X]}, PolyWord S p → PolyWord S q → PolyWord S fun x => p x - q x
@karatsuba : ∀ {m k n j : ℕ}, Raw n m → Raw j k → 0 < n → 0 < j → n ≤ j → Raw (n + j) (m + k + k)
raw_two : Raw 2 3
raw_three : Raw 3 6
raw_four : Raw 4 9
```

### Track82Routing

```lean
@cyclic_raw : ∀ {n : ℕ}, 0 < n → Raw n (mu (2 * n))
@linear_shift : ∀ {n k : ℕ} [inst : NeZero n] (g : Cube k → Fin n),
  2 ^ k = n →
    ∀ (C : ℕ),
      (∀ (m : ℕ), 0 < m → mu m ≤ C * m) → MC (shiftBy g) ≤ (1 + 2 * C) * n ∧ Tclean (cyclic g) ≤ 4 * ((1 + 2 * C) * n)
rank_step : ∀ (a : ℕ → Bool) (d : Bool) (x : ℕ), rankBefore a d (x + 1) = rankBefore a d x + if a x = d then 1 else 0
rank_growth : ∀ (a : ℕ → Bool) (d : Bool) {x y : ℕ},
  x ≤ y → rankBefore a d x ≤ rankBefore a d y ∧ rankBefore a d y + x ≤ rankBefore a d x + y
stable : ∀ (a : ℕ → Bool) {x y : ℕ} (m : ℕ),
  x < y → a x = a y → destination a m x < destination a m y ∧ destination a m y - destination a m x ≤ y - x
split_range : ∀ (a : ℕ → Bool) {x m : ℕ},
  x < m → destination a m x < m ∧ (destination a m x < rankBefore a false m ↔ a x = false)
butterfly : ∀ (a : ℕ → Bool) (m t : ℕ) {x y : ℕ},
  x < y →
    a x = a y →
      y - x < 2 ^ (t + 1) →
        2 ^ t ∣ destination a m y - destination a m x →
          destination a m y = destination a m x + 2 ^ t ∧ destination a m y / 2 ^ t % 2 ≠ destination a m x / 2 ^ t % 2
radix_work : ∀ (n M : ℕ), 2 * ∑ i ∈ range n, M * (n + 1) * (i + 1) = M * n * (n + 1) ^ 2
stations : ∀ (j n : ℕ) (cap : Fin n → ℕ), (∀ (i : Fin n), j ≤ cap i) → j * n ^ 2 ≤ ∑ i, cap i * n
```

### Track82Savings

```lean
raw_six : Raw 6 18
raw_seven : Raw 7 24
raw_thirty : Raw 30 234
raw_dyadic : ∀ (j : ℕ), Raw (2 ^ j) (3 ^ j)
@raw_range : ∀ {n : ℕ}, 1 ≤ n → n ≤ 256 → ∃ c ≤ 12 * n + 12, Raw n c
@raw_tail : ∀ {n : ℕ}, 75 ≤ n → ∃ c, Raw n c ∧ 6 * c ≤ (n - 1) ^ 2
@tail_bound : ∀ {n : ℕ}, 74 ≤ n → 6 * mu (n + 1) ≤ n ^ 2
@beats_mc : ∀ {n : ℕ}, 70 ≤ n → Track82.debit n < cubic4 n
@beats_clean : ∀ {n : ℕ}, 29 ≤ n → Track82.debit n < reversible n
at_forty : Track82.debit 40 ≤ 198450 ∧ 198450 < reversible 40
at_255 : 5407 * Track82.debit 255 < 1000 * reversible 255
```

### Track82Separation

```lean
path_clean4 : Reach (clean id) (clean ⇑(cubic 0)) 3
path_clean5 : Reach (clean id) (clean ⇑(cubic 1)) 3
path_dirty4 : ∀ (s : ℕ), Reach (borrowed id (s + 1)) (borrowed (⇑(cubic 0)) (s + 1)) 4
path_dirty5 : ∀ (s : ℕ), Reach (borrowed id s) (borrowed (⇑(cubic 1)) s) 4
cubic_swap : cubic 0 = Equiv.swap ![1, 1, 1, 0] ![1, 1, 1, 1]
no_aux_odd : ∀ (t : ℕ), ¬Dirty (⇑(cubic 0)) 0 t
separation_four : Tclean (cubic 0) = 3 ∧
  (∀ (s t : ℕ), Dirty (⇑(cubic 0)) s t → 4 ≤ t) ∧
    (∀ (s : ℕ), Dirty (⇑(cubic 0)) (s + 1) 4) ∧ ∀ (t : ℕ), ¬Dirty (⇑(cubic 0)) 0 t
separation_five : Tclean (cubic 1) = 3 ∧
  (∀ (s t : ℕ), Dirty (⇑(cubic 1)) s t → 4 ≤ t) ∧ (∀ (s : ℕ), Dirty (⇑(cubic 1)) s 4) ∧ Equiv.Perm.sign (cubic 1) = 1
```

### Track82Shift

```lean
@decode_cost : ∀ {n k : ℕ} (g : Cube k → Cube n), mc g ≤ 2 ^ k - k - 1
@pack_ready : ∀ {n : ℕ} {A : Type} {S : Space A} (v : A → Cube n),
  (∀ (i : Fin n), coords v i ∈ S) → PolyWord S fun x => asPoly (v x)
@pack_small : ∀ {n : ℕ} [NeZero n] (v : Cube n), (asPoly v).natDegree < n
@pack_coeff : ∀ {n : ℕ} (v : Cube n) (i : Fin n), (asPoly v).coeff ↑i = v i
@rotate_coeff : ∀ {n : ℕ} [NeZero n] (v : Cube n) (i a : Fin n),
  (asPoly v * X ^ ↑a).coeff ↑i + (asPoly v * X ^ ↑a).coeff (↑i + n) = v (i - a)
@undo_shift : ∀ {n k : ℕ} [inst : NeZero n] (g : Cube k → Fin n) (x : Cube (n + k)), shiftBy (-g) (shiftBy g x) = x
@rotate_cost : ∀ {n k m : ℕ} [inst : NeZero n] (g : Cube k → Fin n), Raw n m → MC (shiftBy g) ≤ 2 ^ k - k - 1 + m
@cyclic_cost : ∀ {n k m : ℕ} [inst : NeZero n] (g : Cube k → Fin n),
  Raw n m → Tclean (cyclic g) ≤ 4 * (2 ^ k - k - 1 + m)
@rotate_floor : ∀ {n k : ℕ} (g : Cube k → Fin (n + 1)),
  Function.Surjective g → ∀ (j : ℕ), j * n ≤ mc (copies j (shiftBy g)) ∧ j * n ≤ Tclean (permCopies j (cyclic g))
```

### Track82Signals

```lean
@Signal.up : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S T : Space X} {u : X → K},
  Signal S u → S ≤ T → Signal T u
@Signal.read : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X} {u : X → K},
  Signal S u → ∀ (l : K →ₗ[B] B), (fun x => l (u x)) ∈ S
@sigConst : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X}, 1 ≤ S → ∀ (a : K), Signal S fun x => a
@sigZero : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X}, Signal S fun x => 0
@sigSum : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X} {I : Type} (s : Finset I)
  {a : I → X → K}, (∀ i ∈ s, Signal S (a i)) → Signal S fun x => ∑ i ∈ s, a i x
@Signal.map : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X} {u : X → K} {L : Type}
  [inst_2 : Field L] [inst_3 : Algebra B L], Signal S u → ∀ (f : K →ₗ[B] L), Signal S fun x => f (u x)
@Signal.scale : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X} {u : X → K},
  Signal S u → ∀ (c : K), Signal S fun x => c * u x
@Signal.frob : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X} {u : X → K} [CharP K 2],
  Signal S u → ∀ (i : ℕ), Signal S fun x => u x ^ 2 ^ i
@Signal.product : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S T : Space X} {u v : X → K},
  Signal S u → Signal T v → Signal (S * T) fun x => u x * v x
@sigBits : ∀ {X K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space X} {n : ℕ} (e : Cube n →ₗ[B] K)
  {u : X → Cube n}, Seen id u S → Signal S fun x => e (u x)
@Signal.vanish : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra B K] {n d : ℕ} {v : Cube n → K},
  Signal (inputs n ^ d) v → d < n → ∑ x, v x = 0
```

### Track82Swaps

```lean
@Plan.exchange_on : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (u v : Fin 3) (x : L.Address),
  (L.exchange T u v) (L.encode x) = L.encode ((L.leg T u v) x)
@Plan.exchange_off : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (u v : Fin 3) {x : Word (Fin n)},
  x ∉ Set.range L.encode → (L.exchange T u v) x = x
@Plan.exchange_twice : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (u v : Fin 3),
  L.exchange T u v * L.exchange T u v = 1
@Plan.inverse_eq : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k), L.inverse T = (L.perm T)⁻¹
@Plan.perm_on : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (a : Key n k) (p : L.Data a) (z : Plan.Salt r k)
  (i : Fin 3), (L.perm T) (L.point a p (↑z) i) = L.point a p (↑z) (Layout.rot (T a) i)
@Plan.perm_off : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) {x : Word (Fin n)},
  x ∉ Set.range L.encode → (L.perm T) x = x
@Plan.even : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k), Equiv.Perm.sign (L.perm T) = 1
@Plan.change_sum : ∀ {n r k : ℕ} (L : Plan n r k) (T : Table n k) (f g : Word (Cube n)),
  ∑ a, ∑ p, ∑ z, ∑ i, L.changeAt T f g a p (↑z) i = (moment f) (g ∘ ⇑(L.perm T)) + (moment f) g
```

### Track82Tellegen

```lean
@two_leaves : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {m : ℕ},
  Multiplier K m →
    1 ≤ S → ∀ (a : ℕ → A → K), (∀ i < 2, Signal S (a i)) → Build S m fun T => ∃ p, Prepared T 2 (2 * m) a p
@join_trees : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {m d : ℕ} [inst_2 : Fintype K],
  Multiplier K m →
    1 ≤ S →
      2 * d < Fintype.card K →
        ∀ (w : ℕ) (a : ℕ → A → K) {p q : A → K[X]},
          ∀ U ≤ S,
            Prepared U d w a p →
              Prepared S d w (fun i => a (d + i)) q →
                Build S (2 * d * m) fun T => ∃ z, Prepared T (2 * d) (2 * d * m + 2 * d * m + w + w) a z
@subproduct : ∀ {A K : Type} [inst : Field K] [inst_1 : Algebra B K] {S : Space A} {m n : ℕ} [inst_2 : Fintype K],
  Multiplier K m →
    1 ≤ S →
      1 ≤ n →
        2 ^ n < Fintype.card K →
          ∀ (a : ℕ → A → K),
            (∀ i < 2 ^ n, Signal S (a i)) → Build S (ascent n * m) fun T => ∃ p, Prepared T (2 ^ n) (descent n * m) a p
```

### Track82Tree

```lean
call_step : ∀ (q h : ℕ), calls q (h + 1) = 1 + 4 * (q - 1) * calls q h
@call_floor : ∀ {b q : ℕ}, 2 * b < q - 1 → ∀ (h : ℕ), (8 * b) ^ h ≤ calls q h
@tree_eval : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] {b h : ℕ} [CharP K 2] (t : Track82.Tree K b h),
  Restores t.run t.value ∧ t.calls = calls (Fintype.card K) h
calls_eight : calls 8 1 = 29 ∧ calls 8 2 = 813
@disjoint_paths : ∀ {D Q : Type} [inst : Fintype D] [inst_1 : Fintype Q] (step : Q × D → Q × D) (halt : Q × D → Prop)
  (start : D → Q × D) (time : D → ℕ),
  (∀ (x : D), halt (step^[time x] (start x))) →
    (∀ (x : D), ∀ i < time x, ¬halt (step^[i] (start x))) →
      (∀ (x : D), (step^[time x] (start x)).2 = x) → ∑ x, time x ≤ Fintype.card Q * Fintype.card D
replay_tax : ∀ (d b q W saving : ℕ),
  2 * b < q - 1 → 2 ^ saving < W * (8 * b) ^ d → ∀ (l : ℕ), saving ≤ l → 2 ^ l < 2 ^ (l - saving) * W * calls q d
witness_numbers : 2 ^ 57 < 28 ^ 12 ∧
  28 ^ 12 < 2 ^ 58 ∧ 2 ^ 16 < 2 ^ 48 ∧ 4096 - 64 + 48 = 4080 ∧ 4096 < 4080 + 57 ∧ 2 ^ 64 < 2 ^ 48 * calls 8 12
reverse_wall : ∀ (s W a : ℕ), 1 ≤ s → 1 ≤ W → 2 ≤ a → s ^ 2 ≤ s ^ a * W
space_exponents : ∀ (c k : ℕ), k < c → 2 * k ≤ c + k ∧ c + k < 2 * c
```
