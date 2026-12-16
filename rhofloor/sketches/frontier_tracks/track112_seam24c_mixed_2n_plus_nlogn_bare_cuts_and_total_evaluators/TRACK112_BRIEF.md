# Track 112 · Mixed oracle circuits, bare cuts and total evaluators

## Reading the result

The main lower bound is `universal_mixed_lower`. For every real $D$ there is a table family indexed by the oracle and length. Eventually every priced schedule computing its table has cost strictly greater than $2n+Dn/\log_2 n$. The certificate is unconditional. The proof constructs disjoint restrictions, avoids a finite menu and accounts for each wire occurrence. The deterministic exponential-time implementation is explained in the proof draft. The Lean statement quantifies over the table family and circuit schedules. It does not formalize Turing machines.

The key simplification is that a third travelling mark already suffices to exclude a merger. If a gate combines two marked inputs while a third is still isolated, fixing all the other variables forces a one-bit factorization. The prescribed multiplexer contradicts it. A merger that consumes every remaining mark is handled by the single-gate special case of the compressed menu. The separate first-menu count and the combined inequality are included for comparison with §1.1.

## Corrections to the frozen report

* Repetition of the low-bit table and the high-zero selector use lexicographic order. Putting $0,2^{d-6}$ first defeats repetition on prefix 01. The arbitrary-order proof chooses a majority default and groups only exceptions. At width $64d$ the leading cost is $(1/64+12/128)M/d=7M/(64d)$, leaving slack at both prices. The estimates on fibers, degree, and arbitrary walks do not use an address order.
* At the power target $N=1$ the tuple $(s,a,b,d)$ is $(1,2,10,5)$. The two-bit output pointer misses four IDs. Its image contains four tables, whereas direct and one-gate outputs together give 112. Use modular decoding if $2^a\ge s+d+2$ and a fixed exhaustive decoder otherwise. There are six exceptional parameter pairs across the two schedules through $N=15$.
* In (13) the lower bound $755t/2000$ applies to the second branch. Applying it to the minimum requires $2000u_0\ge755t$. With degree lower bound $e\ge2$, both branches are at least $755(e-1)/2000$. The counterexample at $t=1,u_0=0$ rules out the stronger unqualified minimum.

## Map of the library

| Modules in import order | Main role |
| --- | --- |
| Wires, Marks, Diagonal | Occurrence semantics, compressed tape, mark invariants, subcube allocation, mux and parity |
| Forcing, Prices, Interpreter | Bernoulli transform, price accounting, two menus, one-child advice and diagonalization |
| Cuts, Singleton, Depth | Optimal cones, masked copies, projection bounds, additive descent, depth and approximation |
| Fibers, Occupancy | Joint readout, degree density, projected products, order repair and sparse slack |
| Folding, Capacity, Counts | Legal-bank parity, histogram recursion, overflow, retagging and switched counts |
| Scale, Consequences | Finite slack estimates, sparse obstruction, real price, rank degree, affine solving, full occupancy |

Read the precise hypotheses below before applying a component. For each budget $B$, the advice lower bound assumes that a fixed interpreter index eventually produces the first missing table using the available advice, regardless of whether its length exceeds $Bn$. The projection result takes independent projections and the splice budget. The table-encoding results distinguish a predicate on all bits from an algorithm for computing a count.

The universal mixed $5n$ case, a singleton for the original charged bare-cut budgets, and the complexity of long zero-prefix counts under ordinary folding remain open. Neither the sparse commitments nor the switched encoding imply a lower bound in those models.

## Kernel signatures

```text
RhoFloor.Track112.four_responses : Finset.image (fun p => (RhoFloor.Track112.mux p false, RhoFloor.Track112.mux p true)) Finset.univ = Finset.univ
RhoFloor.Track112.two_responses : ∀ (B : Bool × Bool → Bool) (H : Bool → Bool → Bool),
  (Finset.image (fun p => (H (B p) false, H (B p) true)) Finset.univ).card ≤ 2
RhoFloor.Track112.merger_impossible : ∀ (B : Bool × Bool → Bool) (H : Bool → Bool → Bool),
  ¬∀ (p : Bool × Bool) (z : Bool), H (B p) z = RhoFloor.Track112.mux p z
RhoFloor.Track112.excess_identity : ∀ {I : Type} [inst : Fintype I] (n b g arity constants : ℕ) (fan : I → ℕ),
  (∀ (i : I), 1 ≤ fan i) →
    Fintype.card I + 1 = n + b + g →
      ∑ i, fan i + constants = 2 * b + arity → ∑ i, (fan i - 1) + constants + g + n = b + arity + 1
RhoFloor.Track112.last_branches : ∀ (n k L r R g s A : ℕ),
  n ≤ L + k → r + g + n = s + 1 → s ≤ 2 * n + A → R + (L - k) ≤ r → R ≤ r - (L - k) ∧ R ≤ A + 2 * k + 1
RhoFloor.Track112.reachable_pins : ∀ {I : Type} [inst : Fintype I] (k E R : ℕ) (l : I → ℕ),
  (∀ (i : I), 1 ≤ l i) →
    ∑ i, l i + 1 = k + Fintype.card I + E →
      E ≤ R →
        1 ≤ k →
          ∑ i, (l i - 1) = k - 1 + E ∧ {i | 2 ≤ l i}.card ≤ k - 1 + R ∧ ∑ i with 2 ≤ l i, l i ≤ 2 * (k - 1 + R)
RhoFloor.Track112.run_congr : ∀ {X : Type} {A : RhoFloor.Track112.Oracle} {out : RhoFloor.Track112.Column X}
  {p : List (RhoFloor.Track112.Column X)} {r a : ℕ},
  RhoFloor.Track112.Run A out p r a → ∀ {x y : X}, (∀ f ∈ p, f x = f y) → out x = out y
RhoFloor.Track112.run_restrict : ∀ {X Y : Type} {A : RhoFloor.Track112.Oracle} {out : RhoFloor.Track112.Column X}
  {p : List (RhoFloor.Track112.Column X)} {r a : ℕ},
  RhoFloor.Track112.Run A out p r a →
    ∀ (g : Y → X), RhoFloor.Track112.Run A (out ∘ g) (List.map (fun x => x ∘ g) p) r a
RhoFloor.Track112.compose_wire : ∀ {X : Type} (b : RhoFloor.Track112.Column X) (u : Bool → Bool) (pins : List (RhoFloor.Track112.Column X)),
  (∀ f ∈ pins, ∃ v, f = v ∘ u ∘ b) →
    ∀ (A : RhoFloor.Track112.Oracle) (c : Fin 17), ∃ v, RhoFloor.Track112.emit A c pins = v ∘ b
RhoFloor.Track112.menu_one_count : ∀ (n k : ℕ),
  Fintype.card (RhoFloor.Track112.MergeCode n k) = 4 * (3 * n + 1) * 2 ^ (3 * n) * (1 + 12 * n * k) ^ (k + 1)
RhoFloor.Track112.tape_count : ∀ (n k H : ℕ),
  2 ≤ H →
    Fintype.card ((Fin (6 * n + H + 1) → Fin 32) × (Fin (2 * H + 1) → RhoFloor.Track112.Ref (k + H + 2))) ≤
      2 ^ RhoFloor.Track112.menuBits n k H
RhoFloor.Track112.variable_held : ∀ {X : Type} {bank : List (RhoFloor.Track112.Column X)} {f : RhoFloor.Track112.Column X},
  RhoFloor.Track112.held bank f → RhoFloor.Track112.varies f = true → ∃ g ∈ bank, ∃ u, f = u ∘ g
RhoFloor.Track112.unary_fire : ∀ {X : Type} {p bank : List (RhoFloor.Track112.Column X)} (A : RhoFloor.Track112.Oracle) (code : Fin 17),
  (∀ f ∈ p, RhoFloor.Track112.held bank f) →
    List.countP RhoFloor.Track112.varies p ≤ 1 → RhoFloor.Track112.held bank (RhoFloor.Track112.emit A code p)
RhoFloor.Track112.load_pins : ∀ {X : Type} {p : List (RhoFloor.Track112.Column X)} {b : ℕ} (A : RhoFloor.Track112.Oracle)
  (bank : List (RhoFloor.Track112.Column X)),
  bank.length ≤ b →
    (∀ f ∈ p, RhoFloor.Track112.held bank f) →
      ∃ t,
        t.1.length = p.length ∧
          t.2.length = List.countP RhoFloor.Track112.varies p ∧
            ∀ (stack : List (RhoFloor.Track112.Column X)) (rest : List (RhoFloor.Track112.Ref b)),
              List.foldl (RhoFloor.Track112.cycleStep A) ((bank, stack), t.2 ++ rest) t.1 =
                ((bank, p.reverse ++ stack), rest)
RhoFloor.Track112.compressed_run : ∀ {X : Type} {A : RhoFloor.Track112.Oracle} {out : RhoFloor.Track112.Column X}
  {p : List (RhoFloor.Track112.Column X)} {r a b : ℕ},
  RhoFloor.Track112.Run A out p r a →
    ∀ (bank : List (RhoFloor.Track112.Column X)),
      (∀ f ∈ p, RhoFloor.Track112.held bank f) →
        ∀ (h : ℕ),
          bank.length + h ≤ b →
            List.countP RhoFloor.Track112.varies p + r ≤ h + 1 →
              ∃ t,
                t.1.length ≤ a + h + 1 ∧
                  t.2.length ≤ 2 * h + 1 ∧
                    ∀ (rest : List (RhoFloor.Track112.Ref b)),
                      (List.foldl (RhoFloor.Track112.cycleStep A) ((bank, []), t.2 ++ rest) t.1).1.2 = [out]
RhoFloor.Track112.padding_eq : ∀ {α : Type} (d : α) (xs : List α) (l : ℕ),
  xs.length ≤ l → List.ofFn (RhoFloor.Track112.paddedList d xs l) = xs ++ List.replicate (l - xs.length) d
RhoFloor.Track112.tape_member : ∀ {A : RhoFloor.Track112.Oracle} {r a n k H : ℕ} {f : RhoFloor.Track112.Column (RhoFloor.Track112.Row k)}
  {p : List (RhoFloor.Track112.Column (RhoFloor.Track112.Row k))},
  RhoFloor.Track112.Run A f p r a →
    (∀ g ∈ p, RhoFloor.Track112.held (RhoFloor.Track112.inputs k) g) →
      List.countP RhoFloor.Track112.varies p + r ≤ H + 1 → a ≤ 6 * n → f ∈ RhoFloor.Track112.second A n k H
RhoFloor.Track112.sensitive : ∀ {n : ℕ} (S : Finset (Fin n)) (f : RhoFloor.Track112.Signal n) (x y : RhoFloor.Track112.Row n),
  (∀ j ∉ S, x j = y j) → f x ≠ f y → ∃ i ∈ S, RhoFloor.Track112.hits i f = true
RhoFloor.Track112.pin_hit : ∀ {n : ℕ} {A : RhoFloor.Track112.Oracle} {c : Fin 17} {i : Fin n} {p : List (RhoFloor.Track112.Signal n)},
  RhoFloor.Track112.hits i (RhoFloor.Track112.emit A c p) = true → 0 < List.countP (RhoFloor.Track112.hits i) p
RhoFloor.Track112.one_bit_factor : ∀ {X : Type} (f g : X → Bool), (∀ (x y : X), g x = g y → f x = f y) → ∃ u, f = u ∘ g
RhoFloor.Track112.first_merger : ∀ {n a r : ℕ} {A : RhoFloor.Track112.Oracle} {S : Finset (Fin n)} {p q : List (RhoFloor.Track112.Signal n)}
  {out : RhoFloor.Track112.Signal n} {c : Fin 17},
  RhoFloor.Track112.Run A out (RhoFloor.Track112.emit A c p :: q) r a →
    RhoFloor.Track112.MuxTests out →
      RhoFloor.Track112.Thin S (p ++ q) →
        ∀ (i j : Fin n),
          i ∈ S →
            j ∈ S →
              i ≠ j →
                0 < List.countP (RhoFloor.Track112.hits i) p →
                  0 < List.countP (RhoFloor.Track112.hits j) p →
                    ∀ l ∈ S, 0 < List.countP (RhoFloor.Track112.hits l) p
RhoFloor.Track112.thin_restrict : ∀ {n k : ℕ} {S : Finset (Fin n)} {p : List (RhoFloor.Track112.Signal n)},
  RhoFloor.Track112.Thin S p →
    ∀ {g : RhoFloor.Track112.Row k → RhoFloor.Track112.Row n},
      RhoFloor.Track112.Fits S g →
        (∀ f ∈ List.map (fun x => x ∘ g) p, RhoFloor.Track112.held (RhoFloor.Track112.inputs k) f) ∧
          List.countP RhoFloor.Track112.varies (List.map (fun x => x ∘ g) p) ≤ S.card
RhoFloor.Track112.no_large_merger : ∀ {n k H a r : ℕ} {A : RhoFloor.Track112.Oracle} {S : Finset (Fin n)} {p q : List (RhoFloor.Track112.Signal n)}
  {out : RhoFloor.Track112.Signal n} {c : Fin 17},
  RhoFloor.Track112.Run A out (RhoFloor.Track112.emit A c p :: q) r a →
    RhoFloor.Track112.HardTests A k H out →
      RhoFloor.Track112.Thin S (p ++ q) →
        k ≤ S.card →
          S.card ≤ H + 1 →
            p.length ≤ 6 * n →
              ↑c = 16 ∨ p.length = 2 → (∀ l ∈ S, 0 < List.countP (RhoFloor.Track112.hits l) p) → False
RhoFloor.Track112.thin_mono : ∀ {n : ℕ} {S T : Finset (Fin n)} {p : List (RhoFloor.Track112.Signal n)},
  RhoFloor.Track112.Thin S p → T ⊆ S → RhoFloor.Track112.Thin T p
RhoFloor.Track112.last_k : ∀ {n k H a r : ℕ} {A : RhoFloor.Track112.Oracle} {out : RhoFloor.Track112.Signal n}
  {p : List (RhoFloor.Track112.Signal n)},
  RhoFloor.Track112.Run A out p r a →
    RhoFloor.Track112.MuxTests out →
      RhoFloor.Track112.HardTests A k H out →
        k ≤ H →
          a ≤ 6 * n →
            ∀ (S : Finset (Fin n)), RhoFloor.Track112.Thin S p → k ≤ S.card → r + 2 * k ≤ H + 1 + S.card → False
RhoFloor.Track112.raw_thin : ∀ (n : ℕ) (b : List Bool),
  RhoFloor.Track112.Thin Finset.univ (RhoFloor.Track112.inputs n ++ List.map (fun v x => v) b)
RhoFloor.Track112.mixed_lower : ∀ {n k H : ℕ} {A : RhoFloor.Track112.Oracle} {out : RhoFloor.Track112.Signal n} {s excess : ℕ},
  RhoFloor.Track112.MuxTests out →
    RhoFloor.Track112.HardTests A k H out →
      excess ≤ n → k ≤ n → excess + 2 * k ≤ H → RhoFloor.Track112.Mixed A out s → 2 * n + excess < s
RhoFloor.Track112.restore : ∀ {n k : ℕ} (e : Fin k → Fin n) (b : RhoFloor.Track112.Row n) (x : RhoFloor.Track112.Row k),
  RhoFloor.Track112.fill e (RhoFloor.Track112.fill e b x) (b ∘ e) = b
RhoFloor.Track112.place_tests : ∀ {n k : ℕ} (T : Finset (Bool × (Fin k → Fin n))) (goal : Bool × (Fin k → Fin n) → RhoFloor.Track112.Signal n),
  T.card * 2 ^ k * 2 ^ k < 2 ^ n →
    ∃ F used,
      used.card ≤ T.card * 2 ^ k ∧
        ∀ i ∈ T,
          ∃ b,
            ∀ (x : RhoFloor.Track112.Row k),
              RhoFloor.Track112.fill i.2 b x ∈ used ∧
                F (RhoFloor.Track112.fill i.2 b x) = goal i (RhoFloor.Track112.fill i.2 b x)
RhoFloor.Track112.missing_test : ∀ (A : RhoFloor.Track112.Oracle) (n k H : ℕ),
  2 ≤ H →
    RhoFloor.Track112.menuBits n k H + 2 < 2 ^ k →
      ∃ f, ∀ g ∈ RhoFloor.Track112.second A n k H, ∀ (u : Bool → Bool), f ≠ u ∘ g
RhoFloor.Track112.diagonal_table : ∀ (A : RhoFloor.Track112.Oracle) (n k H : ℕ),
  3 ≤ k →
    2 ≤ H →
      2 * n ^ k * 2 ^ k * 2 ^ k < 2 ^ n →
        RhoFloor.Track112.menuBits n k H + 2 < 2 ^ k →
          ∃ F, RhoFloor.Track112.MuxTests F ∧ RhoFloor.Track112.HardTests A k H F
RhoFloor.Track112.menu_estimate : ∀ (D n k H m : ℕ),
  m = Nat.log 2 n →
    40 ≤ m →
      D ≤ m →
        k ≤ 3 * m →
          1024 * m ^ 2 ≤ n → H = RhoFloor.Track112.capH D n k → RhoFloor.Track112.menuBits n k H ≤ (40 + 4 * D) * n
RhoFloor.Track112.log_slack : ∀ (m : ℕ), 40 ≤ m → 1024 * m ^ 2 ≤ 2 ^ m
RhoFloor.Track112.mixed_diagonal : ∀ (D n : ℕ) (A : RhoFloor.Track112.Oracle),
  50 + 5 * D ≤ Nat.log 2 n → ∃ F, ∀ (s : ℕ), RhoFloor.Track112.Mixed A F s → 2 * n + D * n / Nat.log 2 n < s
RhoFloor.Track112.eventual_mixed : ∀ (D : ℕ) (A : RhoFloor.Track112.Oracle),
  ∀ᶠ (n : ℕ) in Filter.atTop, ∃ F, ∀ (s : ℕ), RhoFloor.Track112.Mixed A F s → 2 * n + D * n / Nat.log 2 n < s
RhoFloor.Track112.parity_mux : ∀ {t : ℕ} (f : RhoFloor.Track105.Cube t → RhoFloor.Track105.Bit),
  (∀ (x : RhoFloor.Track105.Cube t) (w : RhoFloor.Track105.Bit), RhoFloor.Track112.oneTest f 0 w x = f x) ∧
    (∀ (x : RhoFloor.Track105.Cube t), ∃ w, RhoFloor.Track112.oneTest f 0 w x ≠ RhoFloor.Track112.oneTest f 1 w x) ∧
      (∀ (x : RhoFloor.Track105.Cube t), RhoFloor.Track112.oneTest f 1 0 x ≠ RhoFloor.Track112.oneTest f 1 1 x) ∧
        ∀ (i : Fin t), RhoFloor.Track112.oneTest f 1 0 0 ≠ RhoFloor.Track112.oneTest f 1 0 (Pi.single i 1)
RhoFloor.Track112.parity_charge : ∀ (n price : ℕ), 0 < n → n + (n - 1) = 2 * n - 1 ∧ n + (n - 1) + 3 + price = 2 * n + price + 2
RhoFloor.Track112.one_unfrozen : ∀ {I : Type} [inst : Fintype I] (s : ℕ) (arity : I → ℕ),
  ∑ i, arity i ≤ s → s < 2 * (s / 2 + 1) ∧ {i | s / 2 < arity i}.card ≤ 1
RhoFloor.Track112.bernoulli_transform : ∀ {C : Type} [inst : Fintype C] (p t : ℝ) (S : Finset C),
  ∑ x, RhoFloor.Track112.law p x * t ^ RhoFloor.Track112.hitCount S x = (1 - p + p * t) ^ S.card
RhoFloor.Track112.commitment_mean : ∀ {C : Type} [inst : Fintype C] (p : ℝ),
  ∑ x, RhoFloor.Track112.law p x * ↑(RhoFloor.Track112.hitCount Finset.univ x) = ↑(Fintype.card C) * p
RhoFloor.Track112.chernoff : ∀ {C : Type} [inst : Fintype C],
  ∀ p ≤ 1,
    ∀ (S : Finset C),
      ∑ x, RhoFloor.Track112.law p x * (1 / 2) ^ RhoFloor.Track112.hitCount S x = (1 - p / 2) ^ S.card ∧
        (1 - p / 2) ^ S.card ≤ Real.exp (-(p * ↑S.card) / 2)
RhoFloor.Track112.union_price : ∀ (J : ℕ), 2 ^ (3 * J) * Real.exp (-8 * ↑J) = (8 / Real.exp 8) ^ J
RhoFloor.Track112.union_decay : Filter.Tendsto (fun J => (8 / Real.exp 8) ^ J) Filter.atTop (nhds 0)
RhoFloor.Track112.sparse_choice : ∀ {I C : Type} [inst : Fintype C] [inst_1 : Fintype I] (S : I → Finset C) (J : ℕ) (p : ℝ),
  0 < p →
    p ≤ 1 →
      0 < Fintype.card C →
        Fintype.card I ≤ 2 ^ J →
          (∀ (i : I), 16 * ↑J ≤ p * ↑(S i).card) →
            (8 / Real.exp 8) ^ J < 1 / 2 →
              ∃ x,
                ↑(RhoFloor.Track112.hitCount Finset.univ x) ≤ 2 * p * ↑(Fintype.card C) ∧
                  ∀ (i : I), 2 * J ≤ RhoFloor.Track112.hitCount (S i) x
RhoFloor.Track112.forcing_budget : ∀ (s n J : ℕ) (p : ℝ),
  p = 32 * ↑J / 2 ^ n → 2 ^ (s / 2 + 1) + 2 * p * 2 ^ (s + 1) = 2 ^ (s / 2 + 1) + 128 * ↑J * 2 ^ s / 2 ^ n
RhoFloor.Track112.absent_fraction : ∀ {I : Type} [inst : Fintype I] {T : Type} (S : I → Finset T) (U J : ℕ),
  Fintype.card I ≤ 2 ^ J →
    2 * J ≤ U → (∀ (i : I), (S i).card ≤ 2 ^ (U - 2 * J)) → (Finset.univ.biUnion S).card * 2 ^ J ≤ 2 ^ U
RhoFloor.Track112.fresh_prefix : ∀ {P X : Type} [inst : Fintype P] (frozen : Finset (P × X)),
  frozen.card < Fintype.card P →
    ∀ (old : P × X → Bool) (target : X → Bool),
      ∃ p table, (∀ z ∈ frozen, table z = old z) ∧ ∀ (x : X), table (p, x) = target x
RhoFloor.Track112.endpoint : ∀ (C c : ℝ), 0 < c → (C / 2 < 1 + c ∧ C - 1 < 1 + c ↔ C < 2 + c)
RhoFloor.Track112.normalized_repair : ∀ (n s : ℕ), 4 < n → ∀ (c : ℝ), (1 + c) * ↑n ≤ ↑(s - n) + 1 → ⌊2 ^ ((1 + c) * ↑n) / √↑n⌋₊ < 2 ^ (s - n)
RhoFloor.Track112.charge_schedule : ∀ {X : Type} {A : RhoFloor.Track112.Oracle} {out : RhoFloor.Track112.Column X}
  {p : List (RhoFloor.Track112.Column X)} {s : ℕ},
  RhoFloor.Track112.Priced A out p s →
    ∃ r a g, RhoFloor.Track112.Run A out p r a ∧ r + p.length + g = s + 1 ∧ a ≤ 2 * s
RhoFloor.Track112.oracle_lower : ∀ (D : ℕ),
  ∃ table,
    ∀ (A : RhoFloor.Track112.Oracle),
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (b : List Bool) (s : ℕ),
          RhoFloor.Track112.Priced A (table A n) (RhoFloor.Track112.inputs n ++ List.map (fun v x => v) b) s →
            2 * n + D * n / Nat.log 2 n < s
RhoFloor.Track112.both_menus : ∀ (D n k H m : ℕ),
  m = Nat.log 2 n →
    40 ≤ m →
      D ≤ m →
        k ≤ 3 * m →
          1024 * m ^ 2 ≤ n →
            H = RhoFloor.Track112.capH D n k →
              (50 + 5 * D) * n ≤ 2 ^ k →
                RhoFloor.Track112.menuBits n k H ≤ (40 + 4 * D) * n ∧
                  (40 + 4 * D) * n < 2 ^ k ∧
                    Fintype.card (RhoFloor.Track112.MergeCode n k) + 2 ^ RhoFloor.Track112.menuBits n k H <
                      2 ^ 2 ^ k
RhoFloor.Track112.normalized_small : ∀ (a b K : ℝ), 0 ≤ K → a < b → ∀ (q : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, K * ↑n ^ q * 2 ^ (a * ↑n) < 2 ^ (b * ↑n) / √↑n
RhoFloor.Track112.address_count : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] (addr : X → I) (fixed : Finset I) (post : X → Bool → Bool),
  have free := Finset.image addr Finset.univ \ fixed;
  have value := fun choice x => post x (if addr x ∈ fixed then false else choice (addr x));
  (Finset.image value Finset.univ).card ≤ 2 ^ free.card
RhoFloor.Track112.tag_retrieval : ∀ {I J X : Type} (code : I → J → Bool) (answer : X → Bool),
  ∃ child, (∀ (i : I) (j : J), child (Sum.inl (i, j)) = code i j) ∧ ∀ (x : X), child (Sum.inr x) = answer x
RhoFloor.Track112.sentinel_injective : ∀ (i j x y : ℕ), x < 2 ^ i → y < 2 ^ j → 2 ^ i + x = 2 ^ j + y → i = j ∧ x = y
RhoFloor.Track112.child_overhead : ∀ (c : ℕ), Filter.Tendsto (fun m => (↑(Nat.clog 2 ((m + 2) ^ 5)) + ↑c) / ↑m) Filter.atTop (nhds 0)
RhoFloor.Track112.width_ratio : ∀ (C c : ℕ) (r : ℕ → ℕ),
  (∀ (m : ℕ), r m ≤ C) →
    Filter.Tendsto (fun m => ↑(RhoFloor.Track112.childWidth C m c) / ((↑C + 1) * ↑m + ↑(r m))) Filter.atTop
      (nhds (↑C / (↑C + 1)))
RhoFloor.Track112.shared_bottom : ∀ (α v : ℝ),
  0 ≤ α →
    ∀ (w : ℕ → ℝ),
      w 0 = v →
        (∀ (i : ℕ), w (i + 1) ≤ α * w i) →
          ∀ (C L : ℝ), 0 ≤ C → 0 ≤ L → ∀ (j : ℕ), C * w j * L ≤ C * α ^ j * v * L ∧ C * w j ≤ C * α ^ j * v
RhoFloor.Track112.shared_time : ∀ (v c : ℕ) (T : ℕ → ℕ), T 0 ≤ v ^ c → (∀ (i : ℕ), T (i + 1) ≤ v ^ c * T i) → ∀ (j : ℕ), T j ≤ v ^ (c * (j + 1))
RhoFloor.Track112.joint_gap : ∀ (I : ℕ → ℕ → ℕ → ℕ) (B n : ℕ), B + 10 ≤ n → ∃ y < 2 ^ 2 ^ n, y ∉ RhoFloor.Track112.shortTables I n B
RhoFloor.Track112.advice_diverges : ∀ (I : ℕ → ℕ → ℕ → ℕ) (len : ℕ → ℕ),
  (∀ (B : ℕ),
      ∃ i,
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (z : ℕ),
            (z ∉ RhoFloor.Track112.shortTables I n B ∧
                z < 2 ^ 2 ^ n ∧ ∀ w < z, w ∈ RhoFloor.Track112.shortTables I n B) →
              ∃ code < 2 ^ (len n + 1), I n i code = z) →
    Filter.Tendsto (fun n => ↑(len n) / ↑n) Filter.atTop Filter.atTop
RhoFloor.Track112.cone_minimum : ∀ {V J : Type} (e : V → V → Prop) (l : J → V → Prop) (o : V),
  RhoFloor.Track112.Allowed e l o (RhoFloor.Track112.Cone e l o) ∧
    ∀ (K : J → V → Prop),
      RhoFloor.Track112.Allowed e l o K → ∀ (j : J) (v : V), RhoFloor.Track112.Cone e l o j v → K j v
RhoFloor.Track112.simultaneous_minimum : ∀ {V : Type} [inst : Fintype V] (e : V → V → Prop) (l : ℕ → V → Prop) (o : V) (nonlinear : V → Prop)
  (K : ℕ → V → Prop),
  RhoFloor.Track112.Allowed e l o K →
    ∀ (c : ℕ),
      {v | nonlinear v ∧ RhoFloor.Track112.Spans (RhoFloor.Track112.Cone e l o) c v}.card ≤
        {v | nonlinear v ∧ RhoFloor.Track112.Spans K c v}.card
RhoFloor.Track112.xor_relay : ∀ (c : ℕ),
  0 < c →
    RhoFloor.Track112.Spans
        (RhoFloor.Track112.Cone (fun v u => v = true ∧ u = false)
          (fun x v => ∃ x y, RhoFloor.Track112.relay v x ≠ RhoFloor.Track112.relay v y) true)
        c false ∧
      ∀ (x : Bool), (x ^^ false) = x ∧ (x ^^ x) = false
RhoFloor.Track112.masked_copies : ∀ {J : Type} [inst : Fintype J] (block : J) (f : J → RhoFloor.Track105.Bit),
  ∑ j, (if j = block then 1 else 0) * f j = f block ∧ ∀ (j : J), j ≠ block → (if j = block then 1 else 0) * f j = 0
RhoFloor.Track112.local_crossing : ∀ {V : Type} (K : ℕ → V → Prop) (shared : Finset V),
  (∀ v ∉ shared, ∀ (i j : ℕ), K i v → K j v → i = j) →
    ∀ (c : ℕ) (G : Finset V), {v ∈ G | RhoFloor.Track112.Spans K c v}.card ≤ shared.card
RhoFloor.Track112.relay_cost : ∀ (S t w P d : ℕ),
  w ≤ t →
    t ≤ S → 1 ≤ P → S - (t - w) + (P + P + (P - 1)) * (t - w) + 2 * P + d = S + (3 * P - 2) * (t - w) + 2 * P + d
RhoFloor.Track112.lifetime_charge : ∀ {V : Type} (G : Finset V) (K : ℕ → V → Prop) (P w : ℕ),
  (∀ (j : ℕ), 0 < j → j < P → {v ∈ G | RhoFloor.Track112.Spans K j v}.card ≤ w) →
    ∑ j ∈ Finset.range P, {v ∈ G | K j v}.card ≤ G.card + w * (P - 1)
RhoFloor.Track112.packet_lookup : ∀ {A B J : Type} [inst : Fintype A] [inst_1 : Fintype B] [inst_2 : Fintype J]
  (table : A → B → RhoFloor.Track105.Bit) (packet : B → J) (x : A) (y : B),
  (∑ i, (if i = x then 1 else 0) * ∑ j, ∑ z with packet z = j, table i z * if z = y then 1 else 0) = table x y
RhoFloor.Track112.selector_alignment : ∀ {V J : Type} (first : V → J) (v : V) (j : J),
  first v ≠ j → ∀ (suffix : RhoFloor.Track105.Bit), (if first v = j then 1 else 0) * suffix = 0
RhoFloor.Track112.lookup_bills : ∀ (A B v L J k : ℕ),
  0 < J →
    2 * (A + B) + v + J * L * 2 ^ L + k * (A * (J - 1) + A + (A - 1)) ≤ RhoFloor.Track112.lookupCost A B v L J k ∧
      2 * A + 2 * B + k * A = RhoFloor.Track112.products A B k
RhoFloor.Track112.dfs_counts : ∀ (t d overhead : ℕ) (flags : List Bool),
  flags.length = 2 * t →
    1 + List.count true flags = t →
      List.count false flags = t + 1 ∧
        List.count false flags * Nat.clog 2 (t + d + 2) + flags.length + 4 * t + overhead =
          RhoFloor.Track112.coreLength t (Nat.clog 2 (t + d + 2)) overhead
RhoFloor.Track112.dfs_gap : ∀ (t a overhead M : ℕ),
  RhoFloor.Track112.coreLength t a overhead < M →
    ∀ (decode : RhoFloor.Track112.Row (RhoFloor.Track112.coreLength t a overhead) → RhoFloor.Track112.Row M),
      ∃ y, ∀ (code : RhoFloor.Track112.Row (RhoFloor.Track112.coreLength t a overhead)), decode code ≠ y
RhoFloor.Track112.label_distance : ∀ (δ e : ℝ), 0 < δ → 0 < e → e ≤ (e / δ) ^ 2 + e / 2 → δ ^ 2 / 2 ≤ e
RhoFloor.Track112.uniform_projection : ∀ {V Y : Type} [inst : AddCommGroup V] [inst_1 : AddCommGroup Y] [inst_2 : Fintype V] [inst_3 : Fintype Y]
  (π : V → Y),
  (∀ (x y : V), π (x + y) = π x + π y) →
    Function.Surjective π → ∀ (S : Finset Y), Fintype.card Y * {v | π v ∈ S}.card = S.card * Fintype.card V
RhoFloor.Track112.narrow_piece : ∀ {J : Type} (sizes : J → ℕ) [inst : Fintype J] [Nonempty J] (b : ℕ),
  ∏ j, sizes j ≤ b ^ Fintype.card J → ∃ j, sizes j ≤ b
RhoFloor.Track112.adaptive_cover : ∀ {V J : Type} [inst : Fintype V] [Nonempty V] [inst_2 : Fintype J] (events : J → Finset V),
  Finset.univ ⊆ Finset.univ.biUnion events →
    ∀ (H T W d : ℕ),
      Fintype.card J ≤ H * T * 2 ^ (2 * W) →
        (∀ (j : J), (events j).card * 2 ^ d ≤ Fintype.card V) → 2 ^ d ≤ H * T * 2 ^ (2 * W)
RhoFloor.Track112.affine_masks : ∀ (d m : ℕ), 2 * ∑ i ∈ Finset.range m, (d + 1 + i) + d + 1 + m = RhoFloor.Track112.maskBits d m
RhoFloor.Track112.truth_expansion : ∀ (f : RhoFloor.Track105.Bit → RhoFloor.Track105.Bit → RhoFloor.Track105.Bit),
  ∃ a b c e, ∀ (x y : RhoFloor.Track105.Bit), f x y = a + b * x + c * y + e * x * y
RhoFloor.Track112.exceptional_blocks : ∀ {J : Type} [inst : Fintype J] (t : J → ℕ) (c β q : ℝ),
  0 < β → 0 < q → ∑ j, ↑(t j) ≤ c * ↑(Fintype.card J) * q → ↑{j | β * q < ↑(t j)}.card ≤ c / β * ↑(Fintype.card J)
RhoFloor.Track112.mask_mass : ∀ (orders P Q B E : ℕ) (c β : ℝ),
  c < β →
    0 < β →
      ↑E ≤ c / β * ↑P →
        B ≤ Q → E ≤ P → ↑orders + ↑P < (1 - c / β) * ↑P * (↑Q - ↑B) → orders + P + (P - E) * B + E * Q < P * Q
RhoFloor.Track112.approximation_mass : ∀ (orders P Q E R L : ℕ),
  2 * E ≤ P →
    16 * R ≤ Q →
      2 * L ≤ Q →
        32 * (orders + P) < 7 * (P * Q) →
          32 * ((P - E) * (R + L) + E * Q) ≤ 25 * (P * Q) ∧ orders + P + (P - E) * (R + L) + E * Q < P * Q
RhoFloor.Track112.global_errors : ∀ {J : Type} [inst : Fintype J] (Q : ℕ) (err : J → ℕ),
  0 < Q → 32 * ∑ j, err j ≤ Fintype.card J * Q → 2 * {j | Q < 16 * err j}.card ≤ Fintype.card J
RhoFloor.Track112.multiplicity : ∀ {A E : Type} [inst : Fintype A] [inst_1 : Fintype E] (ok : A → E → Prop),
  ∑ e, {a | ok a e}.card = ∑ a, {e | ok a e}.card
RhoFloor.Track112.local_counts : ∀ {A E X : Type} [inst : Fintype A] [inst_1 : Fintype E] (rows : Finset X) (target : X → RhoFloor.Track105.Bit)
  (eval : A → X → RhoFloor.Track105.Bit) (error : E → X → RhoFloor.Track105.Bit),
  ∑ e, {a | ∀ x ∈ rows, eval a x = target x - error e x}.card =
    ∑ a, {e | ∀ x ∈ rows, eval a x + error e x = target x}.card
RhoFloor.Track112.free_errors : ∀ {X : Type} (S : Finset X) (e u : ℕ),
  u ≤ e → {s ∈ S.powerset | s.card + u ≤ e}.card = ∑ j ∈ Finset.range (e - u + 1), S.card.choose j
RhoFloor.Track112.prefix_walk : ∀ (μ : List Bool → ℕ) (M : ℕ),
  (∀ (x : List Bool), x.length < M → μ (x ++ [false]) + μ (x ++ [true]) = μ x) →
    μ [] < 2 ^ M → (RhoFloor.Track112.descend μ M).length = M ∧ μ (RhoFloor.Track112.descend μ M) = 0
RhoFloor.Track112.singleton : ∀ {A : Type} [inst : Fintype A] (M : ℕ) (generate : A → List Bool),
  Fintype.card A < 2 ^ M → (∀ (a : A), (generate a).length = M) → ∃ x, x.length = M ∧ ∀ (a : A), generate a ≠ x
RhoFloor.Track112.depth_three : ∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] (f : A → B → Bool), RhoFloor.Track112.depthThree f = f
RhoFloor.Track112.depth_constants : ∀ (d : ℕ) (b : Bool),
  ((RhoFloor.Track112.depthThree fun x x_1 => b) = fun x x_1 => b) ∧
    Fintype.card (RhoFloor.Track112.Row (d / 2)) + Fintype.card (RhoFloor.Track112.Row ((d + 1) / 2)) + 1 =
      2 ^ (d / 2) + 2 ^ ((d + 1) / 2) + 1
RhoFloor.Track112.depth_four : ∀ {A B J : Type} [inst : Fintype A] [inst_1 : Fintype B] [inst_2 : Fintype J]
  (choice : A → J → B → RhoFloor.Track105.Bit) (x : A) (packet : J) (y : B),
  (∑ j, ∑ pat, (∑ i, if choice i j = pat ∧ i = x then 1 else 0) * ∑ z, if j = packet ∧ z = y then pat z else 0) =
    choice x packet y
RhoFloor.Track112.row_partition : ∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] (f : A → B), ∑ b, {a | f a = b}.card = Fintype.card A
RhoFloor.Track112.wire_ledger : ∀ (A B v low J L : ℕ),
  A * v + B * low + J * L * 2 ^ L + A * J + 3 * J * 2 ^ L = B * low + J * (L + 3) * 2 ^ L + A * (J + v)
RhoFloor.Track112.ten_bit_slack : ∀ (d v s W : ℕ), v + 10 = d → 10 ≤ v → 2 ^ d ≤ 16 * s * d → W * v ≤ 2 * 2 ^ v → W < s
RhoFloor.Track112.central_variance : ∀ (v : ℕ), ∑ j ∈ Finset.range (v + 1), ↑(v.choose j) * (↑v - 2 * ↑j) ^ 2 = ↑v * 2 ^ v
RhoFloor.Track112.binomial_cut : ∀ (v r : ℕ), 0 < v → 2 * r ≤ v → 16 * v ≤ (v - 2 * r) ^ 2 → 16 * ∑ j ∈ Finset.range (r + 1), v.choose j ≤ 2 ^ v
RhoFloor.Track112.weighted_ball : ∀ (m r : ℕ), r ≤ m → ∀ (D : ℝ), 1 ≤ D → ∑ j ∈ Finset.range (r + 1), ↑(m.choose j) ≤ D ^ r * Real.exp (↑m * D⁻¹)
RhoFloor.Track112.hamming_ball : ∀ (e : ℕ),
  0 < e →
    ∑ j ∈ Finset.range (e + 1), ↑((16 * e).choose j) ≤ (16 * Real.exp 1) ^ e ∧ (16 * Real.exp 1) ^ e < 2 ^ (8 * e)
RhoFloor.Track112.approximation_gap : ∀ {X : Type} [inst : Fintype X] (m R : ℕ),
  Fintype.card X = 2 ^ m →
    16 * R ≤ m →
      0 < m →
        ∀ (balls : RhoFloor.Track112.Row R → Finset X),
          (∀ (a : RhoFloor.Track112.Row R), (balls a).card ≤ 2 ^ (m / 2)) →
            ∃ x, ∀ (a : RhoFloor.Track112.Row R), x ∉ balls a
RhoFloor.Track112.or_masks : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track105.Bit V] [Fintype V]
  [inst_3 : Fintype (Module.Dual RhoFloor.Track105.Bit V)] (v : V),
  v ≠ 0 →
    ∀ (t : ℕ),
      (Finset.univ.expect fun a => ∏ i, if (a i) v = 0 then 1 else 0) = (1 / 2) ^ t ∧
        ∀ (a : Fin t → Module.Dual RhoFloor.Track105.Bit V), ∏ i, (1 + (a i) 0) = 1
RhoFloor.Track112.or_degree : ∀ {V : Type} [inst : AddCommGroup V] (b t D : ℕ) (f : Fin (min b t) → V → RhoFloor.Track105.Bit),
  (∀ (i : Fin (min b t)), RhoFloor.Track105.Degree D (f i)) →
    RhoFloor.Track105.Degree (min b t * D) fun x => 1 + ∏ i, (1 + f i x)
RhoFloor.Track112.wide_level : ∀ (q : ℕ),
  256 ≤ q → 2 ^ (q / 3) * (1 / 2) ^ (q / 3 + 5) = 1 / 32 ∧ 2 * (q / 3 + 5) ≤ q ∧ 16 * q ≤ (q - 2 * (q / 3 + 5)) ^ 2
RhoFloor.Track112.joint_readout : ∀ {X : Type} {m t : ℕ} [inst : AddCommGroup X] [inst_1 : Module RhoFloor.Track105.Bit X] [inst_2 : Fintype X]
  (L : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube m)
  (G : RhoFloor.Track105.Cube t →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube m) (b : RhoFloor.Track105.Cube m)
  (g : X → RhoFloor.Track105.Cube t) (U : X → RhoFloor.Track105.Cube m),
  (∀ (x : X), U x = b + L x + G (g x)) →
    (∃ x, U x = 0) → (∀ (i : Fin m), ∃ x, U x = Pi.single i 1) → 2 ^ m ≤ (Finset.image U Finset.univ).card * 2 ^ t
RhoFloor.Track112.fiber_average : ∀ {X Y : Type} [inst : Fintype X] [Fintype Y] (U : X → Y) (η : ℝ),
  0 < η →
    0 < Fintype.card X →
      have K := (Finset.image U Finset.univ).card;
      ↑{y ∈ Finset.image U Finset.univ | ↑(Fintype.card X) < η * ↑K * ↑{x | U x = y}.card}.card ≤ η * ↑K
RhoFloor.Track112.degree_density : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : Fintype X] (e : ℕ) (f : X → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree e f → (∃ x, f x ≠ 0) → Fintype.card X ≤ 2 ^ e * {x | f x ≠ 0}.card
RhoFloor.Track112.fiber_degree : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : Fintype X] [Nonempty X] (e : ℕ) (f : X → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree e f →
    (∃ x, f x ≠ 0) →
      ∀ (K η F count total : ℝ),
        0 < total →
          0 ≤ F →
            0 ≤ η * K →
              η * K * count ≤ total →
                ↑{x | f x ≠ 0}.card * total ≤ F * count * ↑(Fintype.card X) → K * η ≤ F * 2 ^ e
RhoFloor.Track112.cyclic_density : ∀ {X Y : Type} {t : ℕ} [inst : AddCommGroup X] [inst_1 : Module RhoFloor.Track105.Bit X] [inst_2 : Fintype X]
  [inst_3 : AddCommGroup Y] [inst_4 : Module RhoFloor.Track105.Bit Y] (π : X →ₗ[RhoFloor.Track105.Bit] Y)
  (A B Z : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube t) (a b : RhoFloor.Track105.Cube t),
  have good := {x | ∀ (i : Fin t), Z x i + a i * b i = (A x i + a i) * (B x i + b i)};
  (Finset.image (⇑π) Finset.univ).card ≤ (Finset.image (⇑π) good).card * 2 ^ (2 * t)
RhoFloor.Track112.cost_branches : ∀ (u t e : ℕ),
  u ≤ 2 * t →
    e ≤ u →
      e ≤ t + 1 →
        755 * (e - 1) ≤ min (2000 * u) (2287 * t - 766 * u) ∧
          755 * t ≤ 2287 * t - 766 * u ∧ (755 * t ≤ min (2000 * u) (2287 * t - 766 * u) ↔ 755 * t ≤ 2000 * u)
RhoFloor.Track112.cost_counterexample : min (2000 * 0) (2287 * 1 - 766 * 0) < 755 * 1
RhoFloor.Track112.walk_boundary : ∀ (degrees l q N D : ℕ),
  q ≤ D * N → 2 ^ (51 * l) ≤ 2 ^ (100 * degrees) * 2 ^ (49 * q) → 51 * l ≤ 100 * degrees + 49 * (D * N)
RhoFloor.Track112.shrink_step : ∀ {I : Type} [inst : Fintype I] (cnt est : I → ℝ) (i : I),
  (∀ (j : I), est i ≤ est j) →
    ∀ (F : ℝ), (∀ (j : I), cnt j ≤ est j ∧ est j ≤ F * cnt j) → ↑(Fintype.card I) * cnt i ≤ F * ∑ j, cnt j
RhoFloor.Track112.lexicographic_repeat : ∀ (d : ℕ) (f : Fin (2 ^ (d - 6)) → Bool) (i : Fin (2 ^ (d - 6))), f ⟨↑i % 2 ^ (d - 6), ⋯⟩ = f i
RhoFloor.Track112.order_counterexample : ∀ (d : ℕ),
  6 ≤ d →
    0 < 2 ^ (d - 6) ∧
      2 ^ (d - 6) < 2 ^ d ∧ ∀ (f : ℕ → Bool), ¬(f (0 % 2 ^ (d - 6)) = false ∧ f (2 ^ (d - 6) % 2 ^ (d - 6)) = true)
RhoFloor.Track112.high_zero : ∀ (x L : ℕ),
  0 < L → ∀ (data : ℕ → Bool), (if x / L = 0 then data (x % L) else false) = if x < L then data x else false
RhoFloor.Track112.majority_default : ∀ {X : Type} [inst : Fintype X] (f : X → Bool), ∃ b, 2 * {x | f x ≠ b}.card ≤ Fintype.card X
RhoFloor.Track112.packet_total : ∀ {I : Type} [inst : Fintype I] {L : ℕ} (E : Finset (I × Fin L)),
  ∑ i, (RhoFloor.Track112.packetSets E i).card = E.card
RhoFloor.Track112.arbitrary_positions : ∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] (d : ℕ),
  12 ≤ d →
    ∀ (pos : X ↪ I × Fin (64 * d)) (f : X → Bool),
      ∃ b G,
        (∀ (i : I), ∀ s ∈ G i, 1 ≤ s.card ∧ s.card ≤ d / 12) ∧
          ∑ i, (G i).length ≤ Fintype.card I + Fintype.card X / 2 / (d / 12) ∧
            ∀ (x : X), (b ^^ decide (RhoFloor.Track112.packetValue (G (pos x).1) (pos x).2 = 1)) = f x
RhoFloor.Track112.occupancy_card : ∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] (d : ℕ),
  12 ≤ d →
    ∀ (pos : X ↪ I × Fin (64 * d)),
      have library := fun g x => g.1 ^^ decide (RhoFloor.Track112.packetValue (g.2 (pos x).1) (pos x).2 = 1);
      ∃ codes,
        (∀ g ∈ codes, ∑ i, (g.2 i).length ≤ Fintype.card I + Fintype.card X / 2 / (d / 12)) ∧
          (Finset.image library codes).card = 2 ^ Fintype.card X
RhoFloor.Track112.library_cost : ∀ (d : ℕ), RhoFloor.Track107.masks (64 * d) (d / 12) ≤ d * 2 ^ (10 * (d / 12) + 2 * (d / 16 + 1))
RhoFloor.Track112.sparse_slack : ∀ (M d s rows extra : ℕ),
  8 * M ≤ 65 * s * d →
    0 < M →
      64 * d * rows ≤ M + 64 * d * extra →
        4096 * d * extra ≤ M →
          256 ≤ d / 12 →
            have T := rows + M / 128 / (d / 12) + extra;
            64 * d * T ≤ 7 * M + 128 * d * extra + 64 * 12 * (M / 128 / (d / 12)) ∧ T < s
RhoFloor.Track112.legal_bank : ∀ (s d B g i : ℕ),
  d + 2 < B →
    2 * B + g + 1 < s →
      i < B → d + 2 ≤ B + i ∧ B + i < 2 * B ∧ (B + i) % (d + 2 + 2 * B + g) = B + i ∧ 0 < s - g - 2 * B - 1
RhoFloor.Track112.exceptional_address : ∀ {u : ℕ} (x : RhoFloor.Track105.Cube u), ∏ j, x j = if x = fun x => 1 then 1 else 0
RhoFloor.Track112.odd_chain : ∀ {u t : ℕ}, 0 < t → 0 < u → ∑ x, RhoFloor.Track112.bankChain x = 1
RhoFloor.Track112.chain_degree : ∀ {u t : ℕ}, 0 < t → 0 < u → ∀ (d : ℕ), RhoFloor.Track105.Degree d RhoFloor.Track112.bankChain → t * u ≤ d
RhoFloor.Track112.chain_upper : ∀ (t u : ℕ), RhoFloor.Track105.Degree (t * u) RhoFloor.Track112.bankChain
RhoFloor.Track112.extension_degree : ∀ {u t : ℕ} {X : Type} [inst : AddCommGroup X] (c : X → RhoFloor.Track105.Bit)
  (embed : (Fin t → RhoFloor.Track105.Cube u) → X),
  (∀ (x y : Fin t → RhoFloor.Track105.Cube u), embed (x + y) = embed x + embed y) →
    ∀ (base : X),
      (∀ (x : Fin t → RhoFloor.Track105.Cube u), c (embed x + base) = RhoFloor.Track112.bankChain x) →
        0 < t → 0 < u → ∀ (e : ℕ), RhoFloor.Track105.Degree e c → t * u ≤ e
RhoFloor.Track112.pointer_multiplicity : ∀ {W : Type} [inst : DecidableEq W] (z : W) (extra : ℕ) (p : List W),
  RhoFloor.Track112.hist (p ++ List.replicate extra z) = RhoFloor.Track112.weight z extra (RhoFloor.Track112.hist p)
RhoFloor.Track112.update_hist : ∀ {W : Type} [inst : DecidableEq W] (v : W) (p : List W),
  RhoFloor.Track112.hist (p ++ [v]) = RhoFloor.Track112.bump (RhoFloor.Track112.hist p) v
RhoFloor.Track112.histogram_sum : ∀ {W : Type} [inst : Fintype W] [inst_1 : DecidableEq W] (p : List W) (f : W → ℕ),
  RhoFloor.Track112.sumPool p f = ∑ x, RhoFloor.Track112.hist p x * f x
RhoFloor.Track112.histogram_dp : ∀ {W : Type} [inst : Fintype W] [inst_1 : DecidableEq W] (op : Fin 16 → W → W → W) (z target : W) (finalExtra : ℕ)
  (es : List ℕ) (p : List W),
  RhoFloor.Track112.rawFold op z target finalExtra es p =
    RhoFloor.Track112.histFold op z target finalExtra es (RhoFloor.Track112.hist p)
RhoFloor.Track112.fair_truth_bit : ∀ (x y : Bool), {f | f x y = true}.card = 8
RhoFloor.Track112.one_row : ∀ {d s : ℕ} (P w₁ : ℕ) (w : Fin d → ℕ) (v : Fin s → ℕ) (x : RhoFloor.Track112.Row d) (gate : Fin s → ℕ),
  (∀ (i : Fin s), 2 * gate i = P) →
    2 * (P * w₁ + ∑ j, P * w j * (x j).toNat + ∑ i, gate i * v i) =
      P * (2 * w₁ + 2 * ∑ j, w j * (x j).toNat + ∑ i, v i)
RhoFloor.Track112.modular_overflow : have N := 1;
have s := 1;
have a := 2;
have b := 10;
have d := 5;
s ^ 10 = N ^ 11 ∧
  2 ^ (a - 1) < s + N + 2 ∧
    s + N + 2 ≤ 2 ^ a ∧
      b = (2 * s + 1) * a + 4 * s ∧
        2 ^ (d - 1) < 2 * b ∧
          2 * b ≤ 2 ^ d ∧
            2 ^ a < s + d + 2 ∧
              RhoFloor.Track112.modImage.eraseDups.length = 4 ∧
                4042322160 ∉ RhoFloor.Track112.modImage ∧
                  4042322160 ∈ RhoFloor.Track112.binaryImage ∧ RhoFloor.Track112.binaryImage.eraseDups.length = 112
RhoFloor.Track112.pair_classification : have codes := fun x y => RhoFloor.Track112.pairCode x y ++ List.map not (RhoFloor.Track112.pairCode x y);
∀ (f : Fin 4 → Bool),
  ∃ i,
    (codes false false)[↑i]? = some (f 0) ∧
      (codes true false)[↑i]? = some (f 1) ∧
        (codes false true)[↑i]? = some (f 2) ∧ (codes true true)[↑i]? = some (f 3)
RhoFloor.Track112.capacity_formula : ∀ (d s : ℕ),
  RhoFloor.Track112.capacity d s =
    2 * (d + 1) + 2 * ∑ t ∈ Finset.range s, ∏ i ∈ Finset.range (t + 1), 5 * (d + i).choose 2
RhoFloor.Track112.normalized_capacity : ∀ {X : Type} (d s : ℕ) (tables : Finset X) (direct : Fin (2 * (d + 1)) → X)
  (gates : (t : Fin s) → Bool × Fin (RhoFloor.Track112.reps d (↑t + 1)) → X),
  (∀ x ∈ tables, (∃ i, direct i = x) ∨ ∃ t i, gates t i = x) → tables.card ≤ RhoFloor.Track112.capacity d s
RhoFloor.Track112.tally_eq : ∀ (d s : ℕ), RhoFloor.Track112.tally d s = (RhoFloor.Track112.reps d s, RhoFloor.Track112.capacity d s)
RhoFloor.Track112.fallback_capacity : ∀ row ∈ RhoFloor.Track112.smallChecks, RhoFloor.Track112.capacity row.2.2.1 row.2.1 ≤ 2 ^ row.2.2.2
RhoFloor.Track112.total_decoder : ∀ {X : Type} [inst : Fintype X] [Nonempty X] (a b d s : ℕ) (modular : Fin (2 ^ b) → X),
  (s + d + 2 ≤ 2 ^ a → Function.Surjective modular) →
    (2 ^ a < s + d + 2 → Fintype.card X ≤ RhoFloor.Track112.capacity d s ∧ RhoFloor.Track112.capacity d s ≤ 2 ^ b) →
      ∃ decode, Function.Surjective decode ∧ (s + d + 2 ≤ 2 ^ a → decode = modular)
RhoFloor.Track112.first_one : ∀ {X : Type} (M : ℕ) (first : X → ℕ),
  (∀ (x : X), first x ≤ M) →
    ∀ (fallback : ℕ → X),
      (∀ (i : ℕ), first (fallback i) = min i M) →
        (∀ (x : X) (i : ℕ), first (RhoFloor.Track112.retag first fallback x i) = min i M) ∧
          ∀ (x : X), RhoFloor.Track112.retag first fallback x (first x) = x
RhoFloor.Track112.retag_count : ∀ (M l b d : ℕ),
  l ≤ M →
    ({i ∈ Finset.range (2 * M) | l ≤ min i M} ×ˢ Finset.range (2 ^ (b - d - 1))).card =
      (2 * M - l) * 2 ^ (b - d - 1)
RhoFloor.Track112.switched_count : ∀ (N h L m : ℕ) (F : RhoFloor.Track112.Row N → RhoFloor.Track112.Row m → Bool) (code : RhoFloor.Track112.Row N)
  (core : Finset (RhoFloor.Track112.Row L)),
  have hits := {p | p.1 = code ∧ F p.1 p.2 = true};
  have switched := hits ×ˢ Finset.range (2 ^ h - 1) ×ˢ Finset.range (2 ^ (L - N - m));
  switched.card + core.card = {x | F code x = true}.card * RhoFloor.Track112.switchUnit h L N m + core.card ∧
    core.card ≤ 2 ^ L
RhoFloor.Track112.exact_recovery : ∀ (Z R U L : ℕ), R ≤ 2 ^ L → 2 ^ L < U → (Z * U + R) / U = Z
RhoFloor.Track112.switch_threshold : ∀ (Z R U L r : ℕ),
  R ≤ 2 ^ L →
    0 < r →
      (2 ^ (L + (r + 1) / 2)) ^ 100 * 2 ^ (49 * r) < U ^ 100 →
        (Z = 0 → (Z * U + R) ^ 100 * 2 ^ (49 * r) < (2 ^ (L + (r + 1) / 2)) ^ 100) ∧
          (0 < Z → (2 ^ (L + (r + 1) / 2)) ^ 100 * 2 ^ (49 * r) < (Z * U + R) ^ 100)
RhoFloor.Track112.switch_gap : ∀ (h L N m r : ℕ),
  N + m ≤ L →
    N + m + 2 * r + 2 ≤ h →
      (2 ^ (L + (r + 1) / 2)) ^ 100 * 2 ^ (49 * r) < RhoFloor.Track112.switchUnit h L N m ^ 100
RhoFloor.Track112.approximate_decision : ∀ (count threshold : ℕ) (F estimate : ℝ),
  0 < F →
    ↑count ≤ F * estimate →
      estimate ≤ F * ↑count →
        (F * ↑count < ↑threshold → estimate < ↑threshold) ∧ (F * ↑threshold < ↑count → ↑threshold < estimate)
RhoFloor.Track112.sparse_prune : ∀ {X Y : Type} (first : Prop) (S : Finset X) (sat : X → Prop) (yes : Finset Y) (reduce : X → Y),
  (∀ x ∈ S, reduce x ∈ yes ↔ first ∨ sat x) →
    yes.card < S.card →
      Set.InjOn reduce ↑S ∧ ¬first ∨
        ∃ x ∈ S, ∃ w ∈ S, x ≠ w ∧ reduce x = reduce w ∧ ((first ∨ ∃ y ∈ S, sat y) ↔ first ∨ ∃ y ∈ S.erase x, sat y)
RhoFloor.Track112.sharp_lookup : ∀ (A B d L J P m : ℕ),
  1 ≤ L →
    J * L ≤ B + L →
      m * (d - L) ≤ L →
        8 * m * d ≤ B →
          2 * m * d * (2 * (A + B) + d + J * L * 2 ^ L + (3 * P - 2) * (2 * B) + 2 * P + d) ≤ A * B →
            m * d * (RhoFloor.Track112.lookupCost A B d L J 1 + (3 * P - 2) * (2 * B) + 2 * P + d) ≤
              (m + 2) * (A * B)
RhoFloor.Track112.sharp_dfs : ∀ (t M a d header m : ℕ),
  (m + 1) * t * d ≤ m * M → a ≤ d → (m + 1) * (d + 6 * t + header) < M → RhoFloor.Track112.coreLength t a header < M
RhoFloor.Track112.free_xor_price : ∀ (P H L d s m : ℕ), m * (6 * P * (H + L) + 3 * P + d) < s → m * (P * (2 * (H + L) + H + 1) + 2 * P + d) < s
RhoFloor.Track112.replication_slack : ∀ (P B d M m : ℕ),
  12 * m * d * P * B ≤ M → 2 * m * d * (2 * P + d) ≤ M → m * d * ((3 * P - 2) * (2 * B) + 2 * P + d) ≤ M
RhoFloor.Track112.quarter_wire : ∀ (H L J v d B M s : ℕ),
  H * B = 2 ^ v →
    v + 10 = d →
      10 ≤ v →
        M = 2 ^ d →
          M ≤ 16 * s * d →
            J * L ≤ B + L →
              3 * v ≤ 4 * L →
                2 * v * (B * Nat.clog 2 B + J * (L + 3) * 2 ^ L + H * (v + 1)) ≤ 2 ^ v →
                  B * Nat.clog 2 B + J * (L + 3) * 2 ^ L + H * (J + v) < s
RhoFloor.Track112.cover_saving : ∀ (Δ T W H d : ℕ), Δ ≤ T * d → 2 ^ d ≤ H * T * 2 ^ (2 * W) → Δ ≤ T * (2 * W + Nat.clog 2 (H * T))
RhoFloor.Track112.prefix_cost : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : Fintype X] [Nonempty X] (e l q : ℕ)
  (test : X → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree e test →
    (∃ x, test x ≠ 0) →
      {x | test x ≠ 0}.card ^ 100 * 2 ^ (51 * l) ≤ Fintype.card X ^ 100 * 2 ^ (49 * q) → 51 * l ≤ 100 * e + 49 * q
RhoFloor.Track112.extension_slots : ∀ (s g B u b ε : ℕ),
  s + ε * g ≤ ε * s → 2 * ε * (2 * B + 1) ≤ s → b ≤ 4 * s * u → b ≤ 8 * ε * ((s - g - 2 * B - 1) * u)
RhoFloor.Track112.sparse_obstruction : ∀ {I C X : Type} [inst : Fintype I] [inst_1 : Fintype C] [inst_2 : Fintype X] (addr : I → X → C)
  (post : I → X → Bool → Bool) (J : ℕ),
  0 < J →
    32 * J ≤ Fintype.card X →
      0 < Fintype.card C →
        Fintype.card I ≤ 2 ^ J →
          (8 / Real.exp 8) ^ J < 1 / 2 →
            ∃ frozen,
              ↑frozen.card ≤ 2 * (32 * ↑J / ↑(Fintype.card X)) * ↑(Fintype.card C) ∧
                have tables := fun i =>
                  Finset.image (fun c x => post i x (if addr i x ∈ frozen then false else c (addr i x)))
                    Finset.univ;
                (Finset.univ.biUnion tables).card * 2 ^ J ≤ 2 ^ Fintype.card X
RhoFloor.Track112.real_mixed_price : ∀ (D n s : ℕ), 2 ≤ n → 2 * n + D * n / Nat.log 2 n < s → 2 * ↑n + ↑D * ↑n / Real.logb 2 ↑n < ↑s
RhoFloor.Track112.degree_log : ∀ (K η F : ℝ) (e : ℕ),
  0 < K → 0 < η → 0 < F → K * η ≤ F * 2 ^ e → Real.logb 2 K + Real.logb 2 η - Real.logb 2 F ≤ ↑e
RhoFloor.Track112.rank_degree : ∀ {X : Type} [inst : AddCommGroup X] (u : ℕ) (g : X → RhoFloor.Track105.Cube u),
  (∀ (i : Fin u), RhoFloor.Track105.Degree 1 fun x => g x i) →
    ∀ (out : RhoFloor.Track105.Cube u → RhoFloor.Track105.Bit), RhoFloor.Track105.Degree u fun x => out (g x)
RhoFloor.Track112.affine_solve : ∀ {X Y : Type} [inst : AddCommGroup X] [inst_1 : Module RhoFloor.Track105.Bit X] [inst_2 : Fintype X]
  [inst_3 : AddCommGroup Y] [inst_4 : Module RhoFloor.Track105.Bit Y] (R : X →ₗ[RhoFloor.Track105.Bit] Y) (y : Y),
  {x | R x = y}.card =
    if y ∈ R.range then 2 ^ (Module.finrank RhoFloor.Track105.Bit X - Module.finrank RhoFloor.Track105.Bit ↥R.range)
    else 0
RhoFloor.Track112.projection_cover : ∀ {I V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track105.Bit V] [Fintype V] [inst_3 : Fintype I]
  (w H T d m : ℕ) (projMap : I → V →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube m)
  (allowed : I → Finset (RhoFloor.Track105.Cube m)),
  (∀ (i : I), Function.Injective ⇑(projMap i).dualMap) →
    (∀ (i : I), (allowed i).card * 2 ^ d ≤ 2 ^ m) →
      Fintype.card I ≤ H * T * 2 ^ (2 * w) →
        (∀ (v : V), ∃ i, (projMap i) v ∈ allowed i) → 2 ^ d ≤ H * T * 2 ^ (2 * w)
RhoFloor.Track112.universal_mixed_lower : ∀ (D : ℝ),
  ∃ table,
    ∀ (A : RhoFloor.Track112.Oracle),
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (b : List Bool) (s : ℕ),
          RhoFloor.Track112.Priced A (table A n) (RhoFloor.Track112.inputs n ++ List.map (fun v x => v) b) s →
            2 * ↑n + D * ↑n / Real.logb 2 ↑n < ↑s
RhoFloor.Track112.comparator_price : ∀ {X : Type} [inst : AddCommGroup X] (u t e : ℕ) (test : X → RhoFloor.Track105.Bit)
  (g : X → RhoFloor.Track105.Cube u) (aff : X → RhoFloor.Track105.Bit)
  (out : RhoFloor.Track105.Cube u → RhoFloor.Track105.Bit),
  (∀ (i : Fin u), RhoFloor.Track105.Degree 1 fun x => g x i) →
    RhoFloor.Track105.Degree 1 aff →
      (∀ (x : X), test x = aff x + out (g x)) →
        RhoFloor.Track106.Circuit t X test →
          u ≤ 2 * t →
            (∀ (j : ℕ), RhoFloor.Track105.Degree j test → e ≤ j) →
              e ≤ t + 1 ∧ e ≤ max 1 u ∧ 755 * (e - 1) ≤ min (2000 * u) (2287 * t - 766 * u)
RhoFloor.Track112.full_occupancy : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] (d M s extra : ℕ),
  256 ≤ d / 12 →
    64 * Fintype.card X = M →
      8 * M ≤ 65 * s * d →
        0 < M →
          64 * d * Fintype.card I ≤ M + 64 * d * extra →
            4096 * d * extra ≤ M →
              ∀ (whereAt : X ↪ I × Fin (64 * d)) (f : X → Bool),
                ∃ b G,
                  (∀ (i : I), ∀ g ∈ G i, 1 ≤ g.card ∧ g.card ≤ d / 12) ∧
                    ∑ i, (G i).length + extra < s ∧
                      ∀ (x : X),
                        (b ^^ decide (RhoFloor.Track112.packetValue (G (whereAt x).1) (whereAt x).2 = 1)) = f x
```
