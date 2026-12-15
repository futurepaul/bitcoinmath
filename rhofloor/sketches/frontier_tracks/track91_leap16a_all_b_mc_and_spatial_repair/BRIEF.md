# Track 91 · The Return Fare

Import `RhoFloor.Frontier.Track91` on Lean 4.36.0. The theorem `RhoFloor.Track91.track91_master_capstone` conjoins the 138 public component types. Each leaf uses the corresponding proof constant directly. The library root is unchanged.

## Main results

| Question | Result | Scope |
|---|---|---|
| Can sparse mixed history buy a linear saving? | A saving Δ requires Δ ≤ μ(c−ρ−1) and c > ρ+1. | Total Boolean maps with a common exact AND price c and output rank at least ρ modulo affine signals. |
| What do unequal blocks cost? | The historical non-affine dimension is at least ∑(rᵢ+1). | Every active block has positive output rank rᵢ modulo quadratics. Input and output types may vary. |
| What do independent copies cost? | GF(16) inversion costs 5b, inverse χ₅ costs 6b and the two-pass H₃ costs 4b. | Track 84 free affine wiring and paid products, every natural b including zero. H₃ is a fixed section. |
| Can peak mixed dimension stay small? | A cyclic schedule costs 5b Toffolis and 6b CNOTs, with peak 1 and history 2b. | b ≥ 2. Two unchanged controls, a third local bit, a target, and a zero-initialized scratch bit. Counts describe this witness only. |
| Can the planted transform be repaired? | S(x)+L(E(x))=Lx everywhere. E has at most min(2N,r(r−1)) active bits on the bit ball. | N=(3ᵏ)². The spatial correction adds 12N gates plus a solver at the reduced radius. |
| What do the crossed masks cost? | At most 71N through weight two and 89N through weight three, including the 25N direct plant. | One fixed binary XOR/AND circuit for each radius. The second rule fails on bits 0, 2, 4, 6 when k=1. |
| How many mask pairs suffice? | Exactly ⌊r/2⌋ for the formal off-diagonal matrix. | The lower bound concerns fixed linear slot masks. Arbitrary circuits have no such restriction. |
| How many trits must a sample use? | Some nonzero sample has weight at most ⌊log₂ u⌋. A product of j+1 differences first appears at weight j+1. | Nonzero four-element field data on k ternary coordinates with at most u nonzero symbols. Both nonzero signs work. |
| How sparse is the dense-basis shadow? | The proof gives 4s², hence 8s². A strict majority of 2s+1 disjoint translated views recovers b. | At most s nonzero symbols in each of a and b for x=a+L⁻¹b. The views use radius ⌊log₂(2s)⌋ and require disjointness. |

The audit and verifier cover different evidence. The kernel checks the mathematics and dependencies. The independent verifier counts binary gates on whole truth tables, checks small witnesses, checks frozen input bytes, and exercises the source scanners.

## Reading the statements

* `Grid I` holds all independent inputs. The active finite set selects available coordinates. `Program` retains every product, without depth, sharing, slack or cancellation restrictions. `debt` means d(W). The quotient map defining `mu` kills *all* sums of single-block signals. `historical_bound` bounds the number of deletions by both μ and b−1. A positive saving forces the integer inequality above. No clean reversible single-copy price is substituted for c.
* `V3 k` is the k-trit space. In the two-dimensional transform k denotes the number of trits per half. `Bits k` has two planes per site. `nz` counts nonzero entries of the indicated type. `spec` acts on symbols, `L` first encodes bits, and `unpack` recovers their two field coordinates.
* `Build` gives a gate upper bound with reuse, fan-out, constants, and padding. `Plant` records the prefix cost and the wires available at the interface. The repair extends that very pool. `Corrects` charges additional gates and requires a zero correction through weight min(r,1). An arbitrary planted schedule must expose the stated marginals, half-transform triples and S. The proof of `direct_plant` supplies one such schedule. The interface does not distinguish two prefixes that leave the same available signals.
* Slot theorems work for a list in any order. `ordered` selects the fixed enumeration for the charged circuit. `fourSlots` specifies the order used for the failure. The rectangle theorem assumes two distinct row indices and two distinct column indices.
* The graph count is a finite union bound for eight labelled edges per left vertex, allowing repeated cells. Existence follows when 4s ≤ K and the displayed counting bound is below the total number of graphs. The peeling theorem only needs expansion. Routing uses a common interval of width 2^(j+1) and equal low j rank bits at the switch.
* The translated recovery proof uses a mathematical choice of a sparse solution, with a default on inconsistent views. It proves uniqueness and exact voting. Graph synthesis time, disjoint-center construction, efficient prefix solving, asymptotic packing cost and full-domain circuit improvements are outside these statements.

## Complete signature record

The commands below follow the conjunction order. The first output block is the verbatim component output. The final output block contains the fully expanded capstone, with its message formatted by Lean at width 600 to fit the file limit. No term elision is used.

```lean
import RhoFloor.Frontier.Track91
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @RhoFloor.Track91.bank_le
#check @RhoFloor.Track91.bank_mem
#check @RhoFloor.Track91.unitA
#check @RhoFloor.Track91.separate
#check @RhoFloor.Track91.con
#check @RhoFloor.Track91.unary
#check @RhoFloor.Track91.project_bank
#check @RhoFloor.Track91.clear_bank
#check @RhoFloor.Track91.outside
#check @RhoFloor.Track91.rectangle
#check @RhoFloor.Track91.split_block
#check @RhoFloor.Track91.cut_gate
#check @RhoFloor.Track91.prefix_split
#check @RhoFloor.Track91.next_diff
#check @RhoFloor.Track91.borrow_identity
#check @RhoFloor.Track91.borrow_clean
#check @RhoFloor.Track91.independent_borrow
#check @RhoFloor.Track91.borrowing_history
#check @RhoFloor.Track91.borrowing_peak
#check @RhoFloor.Track91.ordered_bits
#check @RhoFloor.Track91.scan_cost
#check @RhoFloor.Track91.charged_two
#check @RhoFloor.Track91.charged_three
#check @RhoFloor.Track91.fixed_budgets
#check @RhoFloor.Track91.copy_program
#check @RhoFloor.Track91.copies_exact
#check @RhoFloor.Track91.inversion_copies
#check @RhoFloor.Track91.inverse_chi_copies
#check @RhoFloor.Track91.section_copies
#check @RhoFloor.Track91.plane_spectrum
#check @RhoFloor.Track91.axes
#check @RhoFloor.Track91.spectral_sparsity
#check @RhoFloor.Track91.translated_unique
#check @RhoFloor.Track91.majority
#check @RhoFloor.Track91.field_model
#check @RhoFloor.Track91.in_nz
#check @RhoFloor.Track91.phase_add
#check @RhoFloor.Track91.phase_symm
#check @RhoFloor.Track91.phase_prod
#check @RhoFloor.Track91.delta
#check @RhoFloor.Track91.orthogonality
#check @RhoFloor.Track91.inversion
#check @RhoFloor.Track91.slice_dft
#check @RhoFloor.Track91.vanishing_size
#check @RhoFloor.Track91.low_weight_sample
#check @RhoFloor.Track91.sampling_sharp
#check @RhoFloor.Track91.Build.le
#check @RhoFloor.Track91.Build.thenAdd
#check @RhoFloor.Track91.Build.union
#check @RhoFloor.Track91.Build.replayOn
#check @RhoFloor.Track91.batch_build
#check @RhoFloor.Track91.xor_sum
#check @RhoFloor.Track91.input_bits
#check @RhoFloor.Track91.slots
#check @RhoFloor.Track91.add_image
#check @RhoFloor.Track91.margins
#check @RhoFloor.Track91.project_all
#check @RhoFloor.Track91.eliminate_mixed
#check @RhoFloor.Track91.historical_bound
#check @RhoFloor.Track91.saving
#check @RhoFloor.Track91.pack_active
#check @RhoFloor.Track91.pack_cons
#check @RhoFloor.Track91.beta_add
#check @RhoFloor.Track91.beta_swap
#check @RhoFloor.Track91.beta_self
#check @RhoFloor.Track91.beta_zero
#check @RhoFloor.Track91.pair_step
#check @RhoFloor.Track91.cross_terms
#check @RhoFloor.Track91.mask_step
#check @RhoFloor.Track91.odd_repair
#check @RhoFloor.Track91.mask_two
#check @RhoFloor.Track91.mask_three
#check @RhoFloor.Track91.ball_two
#check @RhoFloor.Track91.ball_three
#check @RhoFloor.Track91.fourth_failure
#check @RhoFloor.Track91.rectangle_collision
#check @RhoFloor.Track91.no_marginal_repair
#check @RhoFloor.Track91.peeling_union
#check @RhoFloor.Track91.expander_exists
#check @RhoFloor.Track91.unique_neighbor
#check @RhoFloor.Track91.parallel_peeling
#check @RhoFloor.Track91.consecutive
#check @RhoFloor.Track91.aligned_distinct
#check @RhoFloor.Track91.switch_safe
#check @RhoFloor.Track91.cross_cost
#check @RhoFloor.Track91.extend_proj
#check @RhoFloor.Track91.direct_plant
#check @RhoFloor.Track91.error_cost
#check @RhoFloor.Track91.finish_plant
#check @RhoFloor.Track91.conditional_repair
#check @RhoFloor.Track91.cross_finish
#check @RhoFloor.Track91.solver_min
#check @RhoFloor.Track91.return_fare
#check @RhoFloor.Track91.split_rank
#check @RhoFloor.Track91.balance
#check @RhoFloor.Track91.historical_rank
#check @RhoFloor.Track91.unmixed_iff
#check @RhoFloor.Track91.input_loss
#check @RhoFloor.Track91.projection_gain
#check @RhoFloor.Track91.survives
#check @RhoFloor.Track91.restore
#check @RhoFloor.Track91.local_replay
#check @RhoFloor.Track91.local_charge
#check @RhoFloor.Track91.unmixed_bound
#check @RhoFloor.Track91.slot_rank
#check @RhoFloor.Track91.mask_optimal
#check @RhoFloor.Track91.slot_factorization
#check @RhoFloor.Track91.error_formula
#check @RhoFloor.Track91.error_support
#check @RhoFloor.Track91.encode_pair
#check @RhoFloor.Track91.unpack_encode
#check @RhoFloor.Track91.encode_unpack
#check @RhoFloor.Track91.spec_inverse
#check @RhoFloor.Track91.L_injective
#check @RhoFloor.Track91.L_add
#check @RhoFloor.Track91.L_zero
#check @RhoFloor.Track91.char_two
#check @RhoFloor.Track91.spatial_repair
#check @RhoFloor.Track91.half_product
#check @RhoFloor.Track91.H_left
#check @RhoFloor.Track91.H_right
#check @RhoFloor.Track91.polarize
#check @RhoFloor.Track91.row_atom
#check @RhoFloor.Track91.col_atom
#check @RhoFloor.Track91.single_outer
#check @RhoFloor.Track91.single_correct
#check @RhoFloor.Track91.first_exit
#check @RhoFloor.Track91.varying
#check @RhoFloor.Track91.fix_other
#check @RhoFloor.Track91.change_bank
#check @RhoFloor.Track91.replay
#check @RhoFloor.Track91.kill_factor
#check @RhoFloor.Track91.drop_mu
#check @RhoFloor.Track91.mixed_charge
#check @RhoFloor.Track91.trace_class
#check @RhoFloor.Track91.trace_dimensions
#check @RhoFloor.Track91.affine_elimination
#check @RhoFloor.Track91.unequal_bound
#check @RhoFloor.Track91.track91_master_capstone
```

### Component output

```text
@RhoFloor.Track91.bank_le : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))},
  1 ≤ W → (∀ i ∈ s, ∀ a ∈ V i, (RhoFloor.Track91.liftAt I i) a ∈ W) → RhoFloor.Track91.bank s V ≤ W
@RhoFloor.Track91.bank_mem : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {i : ι}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))},
  i ∈ s → ∀ {a : RhoFloor.Track84.SignalOn (I i)}, a ∈ V i → (RhoFloor.Track91.liftAt I i) a ∈ RhoFloor.Track91.bank s V
@RhoFloor.Track91.unitA : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}, 1 ≤ RhoFloor.Track91.A I s
@RhoFloor.Track91.separate : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}, RhoFloor.Track91.A I s ≤ RhoFloor.Track91.J I s
@RhoFloor.Track91.con : ∀ {X : Type} {U : RhoFloor.Track67.Space X},
  1 ≤ U → ∀ (c : RhoFloor.Track67.B), (fun x => c) ∈ U
@RhoFloor.Track91.unary : ∀ {X : Type} {U : RhoFloor.Track67.Space X} {a : RhoFloor.Track67.Word X},
  1 ≤ U → a ∈ U → ∀ (k : RhoFloor.Track67.B → RhoFloor.Track67.B), (fun x => k (a x)) ∈ U
@RhoFloor.Track91.project_bank : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {i : ι}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))} [inst : DecidableEq ι],
  i ∈ s →
    1 ≤ V i → Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) (RhoFloor.Track91.bank s V) = V i
@RhoFloor.Track91.clear_bank : ∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] (s : Finset ι) (i : ι)
  (V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))),
  Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) (RhoFloor.Track91.bank s V) =
    RhoFloor.Track91.bank (s.erase i) V
@RhoFloor.Track91.outside : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.bank s V →
    i ∉ s → ∀ (x : RhoFloor.Track91.Grid I) (v : RhoFloor.Track67.Word (I i)), f (Function.update x i v) = f x
@RhoFloor.Track91.rectangle : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.J I s →
    ∀ (i : ι) (x : RhoFloor.Track91.Grid I) (v : RhoFloor.Track67.Word (I i)),
      f (Function.update x i v) + f (RhoFloor.Track91.clearAt I i x) = f (RhoFloor.Track91.injectAt I i v) + f 0
@RhoFloor.Track91.split_block : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.J I s →
    ∀ (i : ι) (x : RhoFloor.Track91.Grid I),
      f x = f (RhoFloor.Track91.clearAt I i x) + (f (RhoFloor.Track91.injectAt I i (x i)) + f 0)
@RhoFloor.Track91.cut_gate : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f g : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)}
  [inst : DecidableEq ι],
  1 ≤ P →
    f ∈ P →
      g ∈ P →
        f ∈ RhoFloor.Track91.J I s →
          g ∈ RhoFloor.Track91.J I s →
            f * g ∈ RhoFloor.Track91.J I s →
              f * g ∉ P →
                ∀ (i : ι),
                  ((∀ (x : RhoFloor.Track91.Grid I), f (RhoFloor.Track91.clearAt I i x) = f 0) ∧
                      ∀ (x : RhoFloor.Track91.Grid I), g (RhoFloor.Track91.clearAt I i x) = g 0) ∨
                    (∀ (x : RhoFloor.Track91.Grid I), f (RhoFloor.Track91.clearAt I i x) = f x) ∧
                      ∀ (x : RhoFloor.Track91.Grid I), g (RhoFloor.Track91.clearAt I i x) = g x
@RhoFloor.Track91.prefix_split : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι],
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P →
    P ≤ RhoFloor.Track91.J I s → ∀ (i : ι), Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P ≤ P
@RhoFloor.Track91.next_diff : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n), RhoFloor.Track91.nextLane i ≠ i
RhoFloor.Track91.borrow_identity : ∀ (a z u v : RhoFloor.Track67.B), (a + u) * (z + v) + a * v + u * (z + v) = a * z
RhoFloor.Track91.borrow_clean : ∀ (x y : RhoFloor.Track67.Cube 4),
  (RhoFloor.Track91.borrowTrace x y).getLast? = some (true, 0, x 2, x 3 + RhoFloor.Track91.scratch x * x 2) ∧
    (List.filter Prod.fst (RhoFloor.Track91.borrowTrace x y)).length = 5 ∧
      (List.filter (fun p => !p.1) (RhoFloor.Track91.borrowTrace x y)).length = 6 ∧
        List.map (fun p => p.2.2.2) (RhoFloor.Track91.borrowTrace x y) =
          [x 3, x 3, x 3, RhoFloor.Track91.middle x y false, RhoFloor.Track91.middle x y false,
            RhoFloor.Track91.middle x y false, RhoFloor.Track91.middle x y true, RhoFloor.Track91.middle x y true,
            x 3 + RhoFloor.Track91.scratch x * x 2, x 3 + RhoFloor.Track91.scratch x * x 2,
            x 3 + RhoFloor.Track91.scratch x * x 2]
RhoFloor.Track91.independent_borrow : ∀ (n : ℕ),
  LinearIndependent RhoFloor.Track67.B fun p =>
    (Submodule.mkQ (RhoFloor.Track91.baseWords n)) (RhoFloor.Track91.mixedMon p)
RhoFloor.Track91.borrowing_history : ∀ (n : ℕ),
  ∀ W ≤ RhoFloor.Track91.baseWords n,
    RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) = 2 * (n + 2)
RhoFloor.Track91.borrowing_peak : ∀ (n : ℕ),
  ∀ W ≤ RhoFloor.Track91.baseWords n,
    ∀ (i : RhoFloor.Track91.Lane n),
      (∀ (p : RhoFloor.Track91.Lane n × Bool),
          RhoFloor.Track91.mu Finset.univ (RhoFloor.Track67.plus W (RhoFloor.Track91.stock p)) ≤ 1) ∧
        RhoFloor.Track91.mu Finset.univ (RhoFloor.Track67.plus W (RhoFloor.Track91.stock (i, true))) = 1 ∧
          RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) = 2 * (n + 2) ∧
            1 < RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) ∧
              ∀ (x : RhoFloor.Track91.Registers n),
                ∑ j,
                      (List.filter Prod.fst
                          (RhoFloor.Track91.borrowTrace (x j) (x (RhoFloor.Track91.nextLane j)))).length =
                    5 * (n + 2) ∧
                  ∑ j,
                      (List.filter (fun p => !p.1)
                          (RhoFloor.Track91.borrowTrace (x j) (x (RhoFloor.Track91.nextLane j)))).length =
                    6 * (n + 2)
@RhoFloor.Track91.ordered_bits : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.packed (RhoFloor.Track91.ordered x) = x ∧
    (RhoFloor.Track91.ordered x).length = (RhoFloor.Track91.nz x).card
RhoFloor.Track91.scan_cost : ∀ (k : ℕ) (d : Bool) {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Input k ⊆ W →
    ∃ V,
      RhoFloor.Track91.Build W (4 * (3 ^ k) ^ 2) V ∧
        RhoFloor.Track91.HasBits V fun x => RhoFloor.Track91.scanMask d (RhoFloor.Track91.ordered x)
@RhoFloor.Track91.charged_two : ∀ {k n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Plant k n W → RhoFloor.Track91.Corrects W 2 (46 * (3 ^ k) ^ 2)
@RhoFloor.Track91.charged_three : ∀ {k n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Plant k n W → RhoFloor.Track91.Corrects W 3 (64 * (3 ^ k) ^ 2)
RhoFloor.Track91.fixed_budgets : ∀ (k : ℕ),
  ∃ W p q r,
    RhoFloor.Track91.Plant k p W ∧
      RhoFloor.Track91.Corrects W 2 q ∧
        RhoFloor.Track91.Corrects W 3 r ∧ p + q ≤ 71 * (3 ^ k) ^ 2 ∧ p + r ≤ 89 * (3 ^ k) ^ 2
@RhoFloor.Track91.copy_program : ∀ {K L : Type} {F : RhoFloor.Track67.Word K → RhoFloor.Track67.Word L} {b t : ℕ},
  RhoFloor.Track84.Computes (RhoFloor.Track84.copies b F) t →
    ∃ W,
      RhoFloor.Track67.Program (RhoFloor.Track91.A (fun x => K) Finset.univ) t W ∧
        RhoFloor.Track91.Solves Finset.univ (fun x => F) W
@RhoFloor.Track91.copies_exact : ∀ {K L : Type} [Fintype K] {F : RhoFloor.Track67.Word K → RhoFloor.Track67.Word L}
  {r : ℕ} (b : ℕ),
  0 < r →
    r ≤ RhoFloor.Track84.cubicRank F →
      RhoFloor.Track84.Computes F (r + 1) → RhoFloor.Track84.Exact (RhoFloor.Track84.copies b F) ((r + 1) * b)
RhoFloor.Track91.inversion_copies : ∀ (b : ℕ),
  RhoFloor.Track84.Exact (RhoFloor.Track84.copies b RhoFloor.Track84.inv4) (5 * b)
RhoFloor.Track91.inverse_chi_copies : ∀ (b : ℕ),
  RhoFloor.Track84.Exact (RhoFloor.Track84.copies b ⇑(Equiv.symm (RhoFloor.Track84.chiPerm 2))) (6 * b)
RhoFloor.Track91.section_copies : ∀ (n : ℕ),
  RhoFloor.Track84.SectionOf (RhoFloor.Track84.copies n (RhoFloor.Track84.cyclic 3))
      (RhoFloor.Track84.copies n RhoFloor.Track84.H3) ∧
    RhoFloor.Track84.Exact (RhoFloor.Track84.copies n RhoFloor.Track84.H3) (4 * n)
@RhoFloor.Track91.plane_spectrum : ∀ {k : ℕ} (t : Bool) (d : RhoFloor.Track91.Image k) (f : RhoFloor.Track91.Site k),
  RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) f =
    (if t = true then 1 else RhoFloor.Frontier.Track52.f4Omega ^ 2) * RhoFloor.Track91.spec 1 d f +
      (if t = true then 1 else RhoFloor.Frontier.Track52.f4Omega) * RhoFloor.Track91.spec 1 d (-f) ^ 2
@RhoFloor.Track91.axes : ∀ {k : ℕ} (t : Bool) (d : RhoFloor.Track91.Image k) (f : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.halfFT (RhoFloor.Track91.rows (RhoFloor.Track91.unpack d) t) f =
      RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) (f, 0) ∧
    RhoFloor.Track91.halfFT (RhoFloor.Track91.cols (RhoFloor.Track91.unpack d) t) f =
      RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) (0, f)
@RhoFloor.Track91.spectral_sparsity : ∀ {k s : ℕ} (b : RhoFloor.Track91.Image k),
  (RhoFloor.Track91.nz b).card ≤ s →
    (RhoFloor.Track91.nz (RhoFloor.Track91.S (RhoFloor.Track91.unpack (RhoFloor.Track91.spec (-1) b)))).card ≤
        4 * s ^ 2 ∧
      (RhoFloor.Track91.nz (RhoFloor.Track91.S (RhoFloor.Track91.unpack (RhoFloor.Track91.spec (-1) b)))).card ≤
        8 * s ^ 2
@RhoFloor.Track91.translated_unique : ∀ {k s : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (c : RhoFloor.Frontier.Track52.V3 k) {a b : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4},
      (RhoFloor.Track91.nz a).card ≤ s →
        (RhoFloor.Track91.nz b).card ≤ s →
          (∀ f ∈ RhoFloor.Track91.tests k s c, RhoFloor.Track91.dft e a f = RhoFloor.Track91.dft e b f) → a = b
@RhoFloor.Track91.majority : ∀ {k s : ℕ} (c : Fin (2 * s + 1) → RhoFloor.Frontier.Track52.V3 k),
  (∀ (i j : Fin (2 * s + 1)), i ≠ j → Disjoint (RhoFloor.Track91.tests k s (c i)) (RhoFloor.Track91.tests k s (c j))) →
    ∀ (a b : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
      (RhoFloor.Track91.nz a).card ≤ s →
        (RhoFloor.Track91.nz b).card ≤ s →
          ∀ (z : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
            s < RhoFloor.Track91.votes s c (a + RhoFloor.Track91.dft (-1) b) z ↔ z = b
RhoFloor.Track91.field_model : Fintype.card RhoFloor.Frontier.Track52.F4 = 4 ∧
  RhoFloor.Frontier.Track52.f4Omega ^ 2 + RhoFloor.Frontier.Track52.f4Omega + 1 = 0 ∧
    RhoFloor.Frontier.Track52.f4Omega ≠ 1 ∧
      ∀ (a b c d : ZMod 2),
        { re := a, im := b } * { re := c, im := d } = { re := a * c + b * d, im := a * c + (a + b) * (c + d) }
@RhoFloor.Track91.in_nz : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Zero Y] [inst_2 : DecidableEq Y] {a : X → Y}
  {x : X}, x ∈ RhoFloor.Track91.nz a ↔ a x ≠ 0
@RhoFloor.Track91.phase_add : ∀ {k : ℕ} (e : ZMod 3) (f g x : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.phase e (f + g) x = RhoFloor.Track91.phase e f x * RhoFloor.Track91.phase e g x
@RhoFloor.Track91.phase_symm : ∀ {k : ℕ} (e : ZMod 3) (f x : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.phase e f x = RhoFloor.Track91.phase e x f
@RhoFloor.Track91.phase_prod : ∀ {k : ℕ} (e : ZMod 3) (f x : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.phase e f x = ∏ i, RhoFloor.Frontier.Track52.f4OmegaPow (e * (f i * x i))
@RhoFloor.Track91.delta : ∀ {e : ZMod 3},
  e ≠ 0 →
    ∀ (x a : ZMod 3),
      ∑ t, RhoFloor.Frontier.Track52.f4OmegaPow (e * (t * x)) * RhoFloor.Frontier.Track52.f4OmegaPow (-(e * (t * a))) =
        if x = a then 1 else 0
@RhoFloor.Track91.orthogonality : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (f g : RhoFloor.Frontier.Track52.V3 k),
      ∑ x, RhoFloor.Track91.phase e f x * RhoFloor.Track91.phase (-e) x g = if f = g then 1 else 0
@RhoFloor.Track91.inversion : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
      RhoFloor.Track91.dft e (RhoFloor.Track91.dft (-e) a) = a
@RhoFloor.Track91.slice_dft : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4) (i : Fin k) (z : ZMod 3)
      (f : RhoFloor.Frontier.Track52.V3 k),
      RhoFloor.Track91.dft e (RhoFloor.Track91.part a i z) f =
        ∑ t, RhoFloor.Track91.dft e a (f + Pi.single i t) * RhoFloor.Frontier.Track52.f4OmegaPow (-(e * (t * z)))
@RhoFloor.Track91.vanishing_size : ∀ {k j : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
      a ≠ 0 →
        (∀ (f : Fin k → ZMod 3), (RhoFloor.Track91.nz f).card ≤ j → RhoFloor.Track91.dft e a f = 0) →
          2 ^ (j + 1) ≤ (RhoFloor.Track91.nz a).card
@RhoFloor.Track91.low_weight_sample : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ {u : ℕ} {a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4},
      a ≠ 0 →
        (RhoFloor.Track91.nz a).card ≤ u →
          ∃ f, (RhoFloor.Track91.nz f).card ≤ Nat.log 2 u ∧ RhoFloor.Track91.dft e a f ≠ 0
RhoFloor.Track91.sampling_sharp : ∀ (j : ℕ) (e : ZMod 3),
  (RhoFloor.Track91.nz (RhoFloor.Track91.differences (j + 1))).card = 2 ^ (j + 1) ∧
    ∀ (f : Fin (j + 1) → ZMod 3),
      (RhoFloor.Track91.nz f).card ≤ j → RhoFloor.Track91.dft e (RhoFloor.Track91.differences (j + 1)) f = 0
@RhoFloor.Track91.Build.le : ∀ {X : Type} {n : ℕ} {W U : RhoFloor.Track91.Pool X}, RhoFloor.Track91.Build W n U → W ⊆ U
@RhoFloor.Track91.Build.thenAdd : ∀ {X : Type} {m n : ℕ} {W U V : RhoFloor.Track91.Pool X},
  RhoFloor.Track91.Build W n U → RhoFloor.Track91.Build U m V → RhoFloor.Track91.Build W (n + m) V
@RhoFloor.Track91.Build.union : ∀ {X : Type} {m n : ℕ} {W U V : RhoFloor.Track91.Pool X},
  RhoFloor.Track91.Build W n U → RhoFloor.Track91.Build W m V → RhoFloor.Track91.Build W (n + m) (U ∪ V)
@RhoFloor.Track91.Build.replayOn : ∀ {X Y : Type} {n : ℕ} {W V : RhoFloor.Track91.Pool X},
  RhoFloor.Track91.Build W n V →
    ∀ (e : Y → X) {A : RhoFloor.Track91.Pool Y},
      (∀ a ∈ W, a ∘ e ∈ A) → ∃ C, RhoFloor.Track91.Build A n C ∧ ∀ a ∈ V, a ∘ e ∈ C
@RhoFloor.Track91.batch_build : ∀ {X I : Type} {n : ℕ} {W : RhoFloor.Track91.Pool X} [inst : Fintype I]
  (Q : I → RhoFloor.Track91.Pool X → Prop),
  (∀ (i : I) (A B : RhoFloor.Track91.Pool X), A ⊆ B → Q i A → Q i B) →
    (∀ (i : I), ∃ V, RhoFloor.Track91.Build W n V ∧ Q i V) →
      ∃ V, RhoFloor.Track91.Build W (Fintype.card I * n) V ∧ ∀ (i : I), Q i V
@RhoFloor.Track91.xor_sum : ∀ {X I : Type} {W : RhoFloor.Track91.Pool X},
  0 ∈ W →
    ∀ (s : Finset I) (a : I → X → ZMod 2),
      (∀ (i : I), a i ∈ W) → ∃ V, RhoFloor.Track91.Build W (s.card - 1) V ∧ (fun x => ∑ i ∈ s, a i x) ∈ V
@RhoFloor.Track91.input_bits : ∀ {k : ℕ}, RhoFloor.Track91.HasBits (RhoFloor.Track91.Input k) id
RhoFloor.Track91.slots : ∀ (k : ℕ), Fintype.card (RhoFloor.Track91.Slot k) = 2 * (3 ^ k) ^ 2
@RhoFloor.Track91.add_image : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a b : X → RhoFloor.Track91.Image k},
  RhoFloor.Track91.HasImage W a →
    RhoFloor.Track91.HasImage W b →
      ∃ V, RhoFloor.Track91.Build W (2 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasImage V fun x => a x + b x
@RhoFloor.Track91.margins : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasBits W a →
    0 ∈ W → ∃ V, RhoFloor.Track91.Build W (4 * 3 ^ k * (3 ^ k - 1)) V ∧ RhoFloor.Track91.HasMargins V a
@RhoFloor.Track91.project_all : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasBits W a →
    0 ∈ W →
      ∃ V,
        RhoFloor.Track91.Build W (12 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasMargins V a ∧ RhoFloor.Track91.HasProj V a
@RhoFloor.Track91.eliminate_mixed : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      RhoFloor.Track91.mu s W ≠ 0 →
        ∃ i ∈ s,
          (s.erase i).Nonempty ∧
            ∃ v u f g j P,
              RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P ∧
                P ≤ RhoFloor.Track91.J I s ∧
                  P ≤ W ∧
                    f ∈ P ∧
                      g ∈ P ∧
                        f * g ∈ W ∧
                          f * g ∉ RhoFloor.Track91.J I s ∧
                            u = (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) f ∧
                              have T := RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u);
                              (∀ (a b : ((a : ι) → RhoFloor.Track67.Word (I a)) → RhoFloor.Track67.B),
                                  T (a * b) = T a * T b) ∧
                                T (f * g) = 0 ∧
                                  Submodule.map T (RhoFloor.Track91.J I s) ≤ RhoFloor.Track91.J I (s.erase i) ∧
                                    RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) (j + t)
                                        (Submodule.map T W) ∧
                                      RhoFloor.Track91.Solves (s.erase i) F (Submodule.map T W) ∧
                                        RhoFloor.Track91.mu (s.erase i) (Submodule.map T W) + 1 ≤
                                            RhoFloor.Track91.mu s W ∧
                                          RhoFloor.Track91.debt (s.erase i) (Submodule.map T W) +
                                                RhoFloor.Track91.rho (F i) +
                                              1 ≤
                                            RhoFloor.Track91.debt s W
@RhoFloor.Track91.historical_bound : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c r : ℕ},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) →
        (∀ i ∈ s, r ≤ RhoFloor.Track91.rho (F i)) →
          RhoFloor.Track91.debt s W ≤ t ∧
            ∃ l ≤ min (RhoFloor.Track91.mu s W) (s.card - 1), (s.card - l) * c + l * (r + 1) ≤ RhoFloor.Track91.debt s W
@RhoFloor.Track91.saving : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c r : ℕ},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) →
        (∀ i ∈ s, r ≤ RhoFloor.Track91.rho (F i)) →
          t < s.card * c → r + 1 < c ∧ s.card * c - t ≤ RhoFloor.Track91.mu s W * (c - r - 1)
@RhoFloor.Track91.pack_active : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.packed (RhoFloor.Track91.active x) = x ∧
    (RhoFloor.Track91.active x).length = (RhoFloor.Track91.nz x).card
@RhoFloor.Track91.pack_cons : ∀ {k : ℕ} (p : RhoFloor.Track91.Slot k) (l : List (RhoFloor.Track91.Slot k)),
  RhoFloor.Track91.packed (p :: l) = RhoFloor.Track91.atom p + RhoFloor.Track91.packed l
@RhoFloor.Track91.beta_add : ∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.beta a (b + c) = RhoFloor.Track91.beta a b + RhoFloor.Track91.beta a c
@RhoFloor.Track91.beta_swap : ∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.beta a b = RhoFloor.Track91.beta b a
@RhoFloor.Track91.beta_self : ∀ {k : ℕ} (a : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a a = 0
@RhoFloor.Track91.beta_zero : ∀ {k : ℕ} (a : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a 0 = 0
@RhoFloor.Track91.pair_step : ∀ {k : ℕ} (a : RhoFloor.Track91.Slot k) (l : List (RhoFloor.Track91.Slot k)),
  RhoFloor.Track91.pairs (a :: l) =
    RhoFloor.Track91.beta (RhoFloor.Track91.atom a) (RhoFloor.Track91.packed l) + RhoFloor.Track91.pairs l
@RhoFloor.Track91.cross_terms : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  RhoFloor.Track91.S (RhoFloor.Track91.packed l) =
    RhoFloor.Track91.L (RhoFloor.Track91.packed l) + RhoFloor.Track91.pairs l
@RhoFloor.Track91.mask_step : ∀ {k : ℕ} (a b z : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.beta (a + z) (b + z) = RhoFloor.Track91.beta a (b + z) + RhoFloor.Track91.beta b z
@RhoFloor.Track91.odd_repair : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  (RhoFloor.Track91.masks l).length = l.length / 2 ∧
    RhoFloor.Track91.S (RhoFloor.Track91.packed l) +
        (List.map (fun p => RhoFloor.Track91.beta p.1 p.2) (RhoFloor.Track91.masks l)).sum =
      RhoFloor.Track91.L (RhoFloor.Track91.packed l)
@RhoFloor.Track91.mask_two : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  l.length ≤ 2 →
    RhoFloor.Track91.S (RhoFloor.Track91.packed l) +
        RhoFloor.Track91.beta (RhoFloor.Track91.firstMask l) (RhoFloor.Track91.packed l) =
      RhoFloor.Track91.L (RhoFloor.Track91.packed l)
@RhoFloor.Track91.mask_three : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  l.length ≤ 3 →
    RhoFloor.Track91.S (RhoFloor.Track91.packed l) +
        RhoFloor.Track91.beta (RhoFloor.Track91.oddMask l) (RhoFloor.Track91.packed l.tail) =
      RhoFloor.Track91.L (RhoFloor.Track91.packed l)
@RhoFloor.Track91.ball_two : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  (RhoFloor.Track91.nz x).card ≤ 2 →
    RhoFloor.Track91.S x + RhoFloor.Track91.beta (RhoFloor.Track91.firstMask (RhoFloor.Track91.active x)) x =
      RhoFloor.Track91.L x
@RhoFloor.Track91.ball_three : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  (RhoFloor.Track91.nz x).card ≤ 3 →
    RhoFloor.Track91.S x +
        RhoFloor.Track91.beta (RhoFloor.Track91.oddMask (RhoFloor.Track91.active x))
          (RhoFloor.Track91.packed (RhoFloor.Track91.active x).tail) =
      RhoFloor.Track91.L x
RhoFloor.Track91.fourth_failure : (RhoFloor.Track91.nz (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots)).card = 4 ∧
  RhoFloor.Track91.S (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots) +
      RhoFloor.Track91.beta (RhoFloor.Track91.oddMask RhoFloor.Track91.fourSlots)
        (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots.tail) ≠
    RhoFloor.Track91.L (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots)
@RhoFloor.Track91.rectangle_collision : ∀ {k : ℕ} {u w v z : RhoFloor.Frontier.Track52.V3 k},
  u ≠ w →
    v ≠ z →
      have a := RhoFloor.Track91.atom (false, u, v) + RhoFloor.Track91.atom (false, w, z);
      have b := RhoFloor.Track91.atom (false, u, z) + RhoFloor.Track91.atom (false, w, v);
      (RhoFloor.Track91.nz a).card ≤ 2 ∧
        (RhoFloor.Track91.nz b).card ≤ 2 ∧
          RhoFloor.Track91.rows a = RhoFloor.Track91.rows b ∧
            RhoFloor.Track91.cols a = RhoFloor.Track91.cols b ∧ RhoFloor.Track91.L a ≠ RhoFloor.Track91.L b
@RhoFloor.Track91.no_marginal_repair : ∀ {k : ℕ} (u w v z : RhoFloor.Frontier.Track52.V3 k),
  u ≠ w →
    v ≠ z →
      ¬∃ D,
          ∀ (x : RhoFloor.Track91.Bits k),
            (RhoFloor.Track91.nz x).card ≤ 2 →
              RhoFloor.Track91.S x + D (RhoFloor.Track91.rows x) (RhoFloor.Track91.cols x) = RhoFloor.Track91.L x
@RhoFloor.Track91.peeling_union : ∀ {D K s : ℕ},
  4 * s ≤ K → (RhoFloor.Track91.badGraphs D K s).card ≤ RhoFloor.Track91.unionCost D K s
@RhoFloor.Track91.expander_exists : ∀ {D K s : ℕ},
  4 * s ≤ K → RhoFloor.Track91.unionCost D K s < K ^ (8 * D) → ∃ g, RhoFloor.Track91.Expands g s
@RhoFloor.Track91.unique_neighbor : ∀ {D K : ℕ} {g : RhoFloor.Track91.Graph D K} {a : Finset (Fin D)},
  4 * a.card < (RhoFloor.Track91.neighbors g a).card →
    ∃ p ∈ RhoFloor.Track91.edges a, RhoFloor.Track91.degree g a (g p) = 1
@RhoFloor.Track91.parallel_peeling : ∀ {D K s : ℕ} {g : RhoFloor.Track91.Graph D K},
  RhoFloor.Track91.Expands g s →
    ∀ (a : Finset (Fin D)), a.card ≤ s → ∀ (n : ℕ), a.card ≤ n → (RhoFloor.Track91.peel g)^[n] a = ∅
RhoFloor.Track91.consecutive : ∀ (a : Finset ℕ) {i j : ℕ},
  i ∈ a →
    i < j →
      RhoFloor.Track91.rankAt a i < RhoFloor.Track91.rankAt a j ∧
        RhoFloor.Track91.rankAt a j ≤ RhoFloor.Track91.rankAt a i + (j - i)
RhoFloor.Track91.aligned_distinct : ∀ (a : Finset ℕ) {i j lo w : ℕ},
  i ∈ a → i < j → lo ≤ i → j < lo + w → RhoFloor.Track91.rankAt a i % w ≠ RhoFloor.Track91.rankAt a j % w
RhoFloor.Track91.switch_safe : ∀ (a : Finset ℕ) {i j lo stage : ℕ},
  i ∈ a →
    i < j →
      lo ≤ i →
        j < lo + 2 ^ (stage + 1) →
          RhoFloor.Track91.rankAt a i % 2 ^ stage = RhoFloor.Track91.rankAt a j % 2 ^ stage →
            RhoFloor.Track91.rankAt a i / 2 ^ stage % 2 ≠ RhoFloor.Track91.rankAt a j / 2 ^ stage % 2
@RhoFloor.Track91.cross_cost : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a b : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasProj W a →
    RhoFloor.Track91.HasProj W b →
      ∃ V,
        RhoFloor.Track91.Build W (13 * (3 ^ k) ^ 2) V ∧
          RhoFloor.Track91.HasImage V fun x => RhoFloor.Track91.H (a x) (b x)
@RhoFloor.Track91.extend_proj : ∀ {X : Type} {k : ℕ} {W V : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  W ⊆ V → RhoFloor.Track91.HasProj W a → RhoFloor.Track91.HasProj V a
RhoFloor.Track91.direct_plant : ∀ (k : ℕ), ∃ W, RhoFloor.Track91.Plant k (25 * (3 ^ k) ^ 2) W
@RhoFloor.Track91.error_cost : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasBits W a →
    RhoFloor.Track91.HasMargins W a →
      ∃ V, RhoFloor.Track91.Build W (10 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasBits V fun x => RhoFloor.Track91.E (a x)
@RhoFloor.Track91.finish_plant : ∀ {k m n : ℕ} {W V : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)}
  {d : RhoFloor.Track91.Bits k → RhoFloor.Track91.Image k} {r : ℕ},
  RhoFloor.Track91.HasImage W RhoFloor.Track91.S →
    RhoFloor.Track91.Build W n V →
      RhoFloor.Track91.HasImage V d →
        (∀ (x : RhoFloor.Track91.Slot k → ZMod 2),
            (RhoFloor.Track91.nz x).card ≤ r → RhoFloor.Track91.S x + d x = RhoFloor.Track91.L x) →
          n + 2 * (3 ^ k) ^ 2 ≤ m → RhoFloor.Track91.Corrects W r m
@RhoFloor.Track91.conditional_repair : ∀ {k m n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)} {r : ℕ},
  RhoFloor.Track91.Plant k n W →
    RhoFloor.Track91.Solver k (min (2 * (3 ^ k) ^ 2) (r * (r - 1))) m →
      RhoFloor.Track91.Corrects W r (12 * (3 ^ k) ^ 2 + m)
@RhoFloor.Track91.cross_finish : ∀ {k m n : ℕ} {W V : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)} {r : ℕ}
  {a b : RhoFloor.Track91.Bits k → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasImage W RhoFloor.Track91.S →
    RhoFloor.Track91.Build W n V →
      RhoFloor.Track91.HasProj V a →
        RhoFloor.Track91.HasProj V b →
          (∀ (x : RhoFloor.Track91.Slot k → ZMod 2),
              (RhoFloor.Track91.nz x).card ≤ r →
                RhoFloor.Track91.S x + RhoFloor.Track91.beta (a x) (b x) = RhoFloor.Track91.L x) →
            n + 30 * (3 ^ k) ^ 2 ≤ m → RhoFloor.Track91.Corrects W r m
RhoFloor.Track91.solver_min : ∀ (k r : ℕ), RhoFloor.Track91.Solver k r (RhoFloor.Track91.uncond k r)
@RhoFloor.Track91.return_fare : ∀ {k p : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Plant k p W →
    ∀ (r : ℕ),
      RhoFloor.Track91.cond p W r ≤
        p + 12 * (3 ^ k) ^ 2 + RhoFloor.Track91.uncond k (min (2 * (3 ^ k) ^ 2) (r * (r - 1)))
@RhoFloor.Track91.split_rank : ∀ {X Y : Type} [Fintype X] [inst : AddCommGroup Y] [inst_1 : Module RhoFloor.Track67.B Y]
  (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] Y) (U : RhoFloor.Track67.Space X),
  Module.finrank RhoFloor.Track67.B ↥(Submodule.map D U) + RhoFloor.Track67.dim (U ⊓ D.ker) = RhoFloor.Track67.dim U
@RhoFloor.Track91.balance : ∀ {X Y : Type} [Fintype X] [inst : AddCommGroup Y] [inst_1 : Module RhoFloor.Track67.B Y]
  (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] Y) {U V : RhoFloor.Track67.Space X},
  U ≤ V →
    Module.finrank RhoFloor.Track67.B ↥(Submodule.map D V) + RhoFloor.Track67.dim U ≤
      Module.finrank RhoFloor.Track67.B ↥(Submodule.map D U) + RhoFloor.Track67.dim V
@RhoFloor.Track91.historical_rank : ∀ {ι : Type} {I : ι → Type} [Fintype ι] [(i : ι) → Fintype (I i)] (s : Finset ι)
  (W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)),
  RhoFloor.Track91.mu s W + RhoFloor.Track67.dim (W ⊓ RhoFloor.Track91.J I s) = RhoFloor.Track67.dim W ∧
    RhoFloor.Track91.mu s W + RhoFloor.Track67.dim (RhoFloor.Track91.J I s) =
      RhoFloor.Track67.dim (W ⊔ RhoFloor.Track91.J I s)
@RhoFloor.Track91.unmixed_iff : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)],
  RhoFloor.Track91.mu s W = 0 ↔ W ≤ RhoFloor.Track91.J I s
@RhoFloor.Track91.input_loss : ∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  (s : Finset ι) (i : ι),
  RhoFloor.Track67.dim (RhoFloor.Track91.A I s) + 1 ≤
    RhoFloor.Track67.dim (RhoFloor.Track91.A I (s.erase i)) + RhoFloor.Track67.dim (RhoFloor.Track84.vars (I i))
@RhoFloor.Track91.projection_gain : ∀ {X Y : Type} [Fintype X] [Fintype Y] {U V : RhoFloor.Track67.Space X}
  {S : RhoFloor.Track67.Space Y} (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word Y),
  U ≤ V →
    Submodule.map D U ≤ S →
      RhoFloor.Track67.dim U +
          Module.finrank RhoFloor.Track67.B ↥(Submodule.map (Submodule.mkQ S) (Submodule.map D V)) ≤
        RhoFloor.Track67.dim V
@RhoFloor.Track91.survives : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track91.Solves s F W →
    ∀ (i : ι) (v : RhoFloor.Track91.Grid I → RhoFloor.Track67.Word (I i)),
      RhoFloor.Track91.Solves (s.erase i) F (Submodule.map (RhoFloor.Track91.pull fun x => Function.update x i (v x)) W)
@RhoFloor.Track91.restore : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] (i : ι),
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P →
    P ≤ RhoFloor.Track91.J I s →
      ∀ {a : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
        a ∈ P → (RhoFloor.Track91.liftAt I i) ((RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) a) ∈ P
@RhoFloor.Track91.local_replay : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
  i ∈ s →
    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P →
      P ≤ RhoFloor.Track91.J I s →
        RhoFloor.Track67.Program (RhoFloor.Track84.vars (I i)) t
            (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) P) ∧
          RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) t
              (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P) ∧
            P =
                Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P ⊔
                  Submodule.map (RhoFloor.Track91.liftAt I i)
                    (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) P) ∧
              Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i))
                  (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P) =
                1
@RhoFloor.Track91.local_charge : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι] [Fintype ι]
  [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c : ℕ},
  i ∈ s →
    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
      W ≤ RhoFloor.Track91.J I s →
        RhoFloor.Track91.Solves s F W →
          RhoFloor.Track84.Exact (F i) c →
            RhoFloor.Track91.debt (s.erase i) (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) W) +
                c ≤
              RhoFloor.Track91.debt s W
@RhoFloor.Track91.unmixed_bound : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c : ℕ},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.mu s W = 0 →
      RhoFloor.Track91.Solves s F W → (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) → s.card * c ≤ RhoFloor.Track91.debt s W
RhoFloor.Track91.slot_rank : ∀ (r : ℕ), RhoFloor.Track67.dim (RhoFloor.Track91.off r).range = 2 * (r / 2)
@RhoFloor.Track91.mask_optimal : ∀ {r n : ℕ} (a b : Fin n → RhoFloor.Track67.Cube r),
  (∀ (i j : Fin r), (if i = j then 0 else 1) = ∑ k, (a k i * b k j + b k i * a k j)) → r / 2 ≤ n
RhoFloor.Track91.slot_factorization : ∀ (r : ℕ) (i j : Fin r),
  (if i = j then 0 else 1) =
    ∑ q,
      (RhoFloor.Track91.oddLeft r q i * RhoFloor.Track91.oddRight r q j +
        RhoFloor.Track91.oddRight r q i * RhoFloor.Track91.oddLeft r q j)
@RhoFloor.Track91.error_formula : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.E x = RhoFloor.Track91.outerBits x x + x
@RhoFloor.Track91.error_support : ∀ {k r : ℕ} (x : RhoFloor.Track91.Bits k),
  (RhoFloor.Track91.nz x).card ≤ r →
    (RhoFloor.Track91.nz (RhoFloor.Track91.E x)).card ≤ min (2 * (3 ^ k) ^ 2) (r * (r - 1))
@RhoFloor.Track91.encode_pair : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k) (p : RhoFloor.Track91.Site k),
  RhoFloor.Track91.encode x p = { re := x (false, p), im := x (true, p) }
@RhoFloor.Track91.unpack_encode : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.unpack (RhoFloor.Track91.encode x) = x
@RhoFloor.Track91.encode_unpack : ∀ {k : ℕ} (x : RhoFloor.Track91.Image k),
  RhoFloor.Track91.encode (RhoFloor.Track91.unpack x) = x
@RhoFloor.Track91.spec_inverse : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 → ∀ (a : RhoFloor.Track91.Image k), RhoFloor.Track91.spec e (RhoFloor.Track91.spec (-e) a) = a
@RhoFloor.Track91.L_injective : ∀ {k : ℕ}, Function.Injective RhoFloor.Track91.L
@RhoFloor.Track91.L_add : ∀ {k : ℕ} (x y : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.L (x + y) = RhoFloor.Track91.L x + RhoFloor.Track91.L y
@RhoFloor.Track91.L_zero : ∀ {k : ℕ}, RhoFloor.Track91.L 0 = 0
@RhoFloor.Track91.char_two : ∀ {k : ℕ} (x : RhoFloor.Track91.Image k), x + x = 0
@RhoFloor.Track91.spatial_repair : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.S x + RhoFloor.Track91.L (RhoFloor.Track91.E x) = RhoFloor.Track91.L x
@RhoFloor.Track91.half_product : ∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k) (f g : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.H a b (f, g) =
    ∑ t,
      RhoFloor.Track91.basisBit t *
        (RhoFloor.Track91.halfFT (RhoFloor.Track91.rows a t) f * RhoFloor.Track91.halfFT (RhoFloor.Track91.cols b t) g)
@RhoFloor.Track91.H_left : ∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.H (a + b) c = RhoFloor.Track91.H a c + RhoFloor.Track91.H b c
@RhoFloor.Track91.H_right : ∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.H a (b + c) = RhoFloor.Track91.H a b + RhoFloor.Track91.H a c
@RhoFloor.Track91.polarize : ∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.S (a + b) = RhoFloor.Track91.S a + RhoFloor.Track91.S b + RhoFloor.Track91.beta a b
@RhoFloor.Track91.row_atom : ∀ {k : ℕ} (a c : Bool) (u v i : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.rows (RhoFloor.Track91.atom (a, u, v)) c i = if c = a ∧ i = u then 1 else 0
@RhoFloor.Track91.col_atom : ∀ {k : ℕ} (a c : Bool) (u v j : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.cols (RhoFloor.Track91.atom (a, u, v)) c j = if c = a ∧ j = v then 1 else 0
@RhoFloor.Track91.single_outer : ∀ {k : ℕ} (p q : RhoFloor.Track91.Slot k),
  RhoFloor.Track91.outerBits (RhoFloor.Track91.atom p) (RhoFloor.Track91.atom q) =
    if p.1 = q.1 then RhoFloor.Track91.atom (p.1, p.2.1, q.2.2) else 0
@RhoFloor.Track91.single_correct : ∀ {k : ℕ} (p : RhoFloor.Track91.Slot k),
  RhoFloor.Track91.S (RhoFloor.Track91.atom p) = RhoFloor.Track91.L (RhoFloor.Track91.atom p)
@RhoFloor.Track91.first_exit : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {W U : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)},
  RhoFloor.Track91.A I s ≤ U →
    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
      ¬W ≤ U →
        ∃ j P,
          RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P ∧
            P ≤ U ∧ P ≤ W ∧ ∃ a ∈ P, ∃ b ∈ P, a * b ∈ W ∧ a * b ∉ U
@RhoFloor.Track91.varying : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι],
  f ∈ RhoFloor.Track91.J I s → (f ≠ fun x => f 0) → ∃ i ∈ s, ∃ v, f (RhoFloor.Track91.injectAt I i v) + f 0 = 1
@RhoFloor.Track91.fix_other : ∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] (i : ι)
  (v : RhoFloor.Track67.Word (I i)) (u a : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)),
  (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u))
      ((RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) a) =
    (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) a
@RhoFloor.Track91.change_bank : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι]
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))}
  {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} (v : RhoFloor.Track67.Word (I i)),
  RhoFloor.Track91.bank (s.erase i) V ≤ P →
    u ∈ P → Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) (RhoFloor.Track91.bank s V) ≤ P
@RhoFloor.Track91.replay : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
  i ∈ s →
    ∀ (v : RhoFloor.Track67.Word (I i)),
      RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
        ∀ {j : ℕ},
          RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P →
            P ≤ RhoFloor.Track91.J I s →
              P ≤ W →
                ∀ {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
                  u ∈ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P →
                    RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) (j + t)
                        (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) W) ∧
                      Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u))
                          (RhoFloor.Track91.J I s) ≤
                        RhoFloor.Track91.J I (s.erase i)
@RhoFloor.Track91.kill_factor : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.J I s →
    ∀ {v : RhoFloor.Track67.Word (I i)},
      f (RhoFloor.Track91.injectAt I i v) + f 0 = 1 →
        ∀ (g : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)),
          (RhoFloor.Track91.pull
                (RhoFloor.Track91.replaceBit i v ((RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) f)))
              (f * g) =
            0
@RhoFloor.Track91.drop_mu : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι}
  [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {D :
    RhoFloor.Track67.Word (RhoFloor.Track91.Grid I) →ₗ[RhoFloor.Track67.B]
      RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
  Submodule.map D (RhoFloor.Track91.J I s) ≤ RhoFloor.Track91.J I (s.erase i) →
    f ∈ W →
      f ∉ RhoFloor.Track91.J I s →
        D f = 0 → RhoFloor.Track91.mu (s.erase i) (Submodule.map D W) + 1 ≤ RhoFloor.Track91.mu s W
@RhoFloor.Track91.mixed_charge : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι}
  {P W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι}
  [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  i ∈ s →
    ∀ (v : RhoFloor.Track67.Word (I i)) {j : ℕ},
      RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P →
        P ≤ RhoFloor.Track91.J I s →
          P ≤ W →
            RhoFloor.Track91.Solves s F W →
              ∀ {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
                u ∈ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P →
                  f ∈ W →
                    f ∉ RhoFloor.Track91.J I s →
                      (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) f = 0 →
                        RhoFloor.Track91.debt (s.erase i)
                                (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) W) +
                              RhoFloor.Track91.rho (F i) +
                            1 ≤
                          RhoFloor.Track91.debt s W
@RhoFloor.Track91.trace_class : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n) (t : Fin 11),
  ∀ W ≤ RhoFloor.Track91.baseWords n,
    RhoFloor.Track91.live W i t ≤ RhoFloor.Track91.baseWords n ∨
      ∃ b,
        RhoFloor.Track91.live W i t ≤
            RhoFloor.Track67.plus (RhoFloor.Track91.baseWords n) (RhoFloor.Track91.stock (i, b)) ∧
          RhoFloor.Track91.stock (i, b) ∈ RhoFloor.Track91.live W i t
@RhoFloor.Track91.trace_dimensions : ∀ {n : ℕ}
  (W : RhoFloor.Track91.Lane n → RhoFloor.Track67.Space (RhoFloor.Track91.Registers n)),
  (∀ (i : RhoFloor.Track91.Lane n), W i ≤ RhoFloor.Track91.baseWords n) →
    (∀ (i : RhoFloor.Track91.Lane n) (t : Fin 11),
        RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.live (W i) i t) ≤ 1) ∧
      (∀ (i : RhoFloor.Track91.Lane n), RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.live (W i) i 6) = 1) ∧
        RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.fullHistory W) = 2 * (n + 2)
@RhoFloor.Track91.affine_elimination : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      ¬W ≤ RhoFloor.Track91.A I s →
        ∃ i ∈ s,
          ∃ k u a b,
            a ∈ RhoFloor.Track91.A I s ∧
              b ∈ RhoFloor.Track91.A I s ∧
                a * b ∈ W ∧
                  a * b ∉ RhoFloor.Track91.A I s ∧
                    u ∈ RhoFloor.Track91.A I (s.erase i) ∧
                      have T := RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i (Pi.single k 1) u);
                      T (a * b) = 0 ∧
                        (∀ (l : O i),
                            T ((RhoFloor.Track91.liftAt I i) (RhoFloor.Track67.coords (F i) l)) ∈
                              RhoFloor.Track91.A I (s.erase i)) ∧
                          RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) t (Submodule.map T W) ∧
                            RhoFloor.Track91.Solves (s.erase i) F (Submodule.map T W) ∧
                              RhoFloor.Track91.debt (s.erase i) (Submodule.map T W) +
                                  (RhoFloor.Track84.cubicRank (F i) + 1) ≤
                                RhoFloor.Track91.debt s W
@RhoFloor.Track91.unequal_bound : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      (∀ i ∈ s, 0 < RhoFloor.Track84.cubicRank (F i)) →
        RhoFloor.Track91.debt s W ≤ t ∧ ∑ i ∈ s, (RhoFloor.Track84.cubicRank (F i) + 1) ≤ RhoFloor.Track91.debt s W
```

### Capstone output

This is the message from the last command. The rendering driver is included for reproducibility.

```lean
import RhoFloor.Frontier.Track91
import Lean
open Lean Elab Command
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option Elab.async false
run_cmd do
  let original ← get
  elabCommand (← `(#check @RhoFloor.Track91.track91_master_capstone))
  for msg in (← get).messages.toList do
    let fmt ← msg.data.format
    IO.println (fmt.pretty 600)
  set original
```

```text
RhoFloor.Track91.track91_master_capstone : (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))}, 1 ≤ W → (∀ i ∈ s, ∀ a ∈ V i, (RhoFloor.Track91.liftAt I i) a ∈ W) → RhoFloor.Track91.bank s V ≤ W) ∧
  (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {i : ι} {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))}, i ∈ s → ∀ {a : RhoFloor.Track84.SignalOn (I i)}, a ∈ V i → (RhoFloor.Track91.liftAt I i) a ∈ RhoFloor.Track91.bank s V) ∧
    (∀ {ι : Type} {I : ι → Type} {s : Finset ι}, 1 ≤ RhoFloor.Track91.A I s) ∧
      (∀ {ι : Type} {I : ι → Type} {s : Finset ι}, RhoFloor.Track91.A I s ≤ RhoFloor.Track91.J I s) ∧
        (∀ {X : Type} {U : RhoFloor.Track67.Space X}, 1 ≤ U → ∀ (c : RhoFloor.Track67.B), (fun x => c) ∈ U) ∧
          (∀ {X : Type} {U : RhoFloor.Track67.Space X} {a : RhoFloor.Track67.Word X}, 1 ≤ U → a ∈ U → ∀ (k : RhoFloor.Track67.B → RhoFloor.Track67.B), (fun x => k (a x)) ∈ U) ∧
            (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {i : ι} {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))} [inst : DecidableEq ι], i ∈ s → 1 ≤ V i → Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) (RhoFloor.Track91.bank s V) = V i) ∧
              (∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] (s : Finset ι) (i : ι) (V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))), Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) (RhoFloor.Track91.bank s V) = RhoFloor.Track91.bank (s.erase i) V) ∧
                (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))} [inst : DecidableEq ι], f ∈ RhoFloor.Track91.bank s V → i ∉ s → ∀ (x : RhoFloor.Track91.Grid I) (v : RhoFloor.Track67.Word (I i)), f (Function.update x i v) = f x) ∧
                  (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι], f ∈ RhoFloor.Track91.J I s → ∀ (i : ι) (x : RhoFloor.Track91.Grid I) (v : RhoFloor.Track67.Word (I i)), f (Function.update x i v) + f (RhoFloor.Track91.clearAt I i x) = f (RhoFloor.Track91.injectAt I i v) + f 0) ∧
                    (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι], f ∈ RhoFloor.Track91.J I s → ∀ (i : ι) (x : RhoFloor.Track91.Grid I), f x = f (RhoFloor.Track91.clearAt I i x) + (f (RhoFloor.Track91.injectAt I i (x i)) + f 0)) ∧
                      (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f g : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι],
                          1 ≤ P → f ∈ P → g ∈ P → f ∈ RhoFloor.Track91.J I s → g ∈ RhoFloor.Track91.J I s → f * g ∈ RhoFloor.Track91.J I s → f * g ∉ P → ∀ (i : ι), ((∀ (x : RhoFloor.Track91.Grid I), f (RhoFloor.Track91.clearAt I i x) = f 0) ∧ ∀ (x : RhoFloor.Track91.Grid I), g (RhoFloor.Track91.clearAt I i x) = g 0) ∨ (∀ (x : RhoFloor.Track91.Grid I), f (RhoFloor.Track91.clearAt I i x) = f x) ∧ ∀ (x : RhoFloor.Track91.Grid I), g (RhoFloor.Track91.clearAt I i x) = g x) ∧
                        (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ} {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι], RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P → P ≤ RhoFloor.Track91.J I s → ∀ (i : ι), Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P ≤ P) ∧
                          (∀ {n : ℕ} (i : RhoFloor.Track91.Lane n), RhoFloor.Track91.nextLane i ≠ i) ∧
                            (∀ (a z u v : RhoFloor.Track67.B), (a + u) * (z + v) + a * v + u * (z + v) = a * z) ∧
                              (∀ (x y : RhoFloor.Track67.Cube 4),
                                  (RhoFloor.Track91.borrowTrace x y).getLast? = some (true, 0, x 2, x 3 + RhoFloor.Track91.scratch x * x 2) ∧
                                    (List.filter Prod.fst (RhoFloor.Track91.borrowTrace x y)).length = 5 ∧ (List.filter (fun p => !p.1) (RhoFloor.Track91.borrowTrace x y)).length = 6 ∧ List.map (fun p => p.2.2.2) (RhoFloor.Track91.borrowTrace x y) = [x 3, x 3, x 3, RhoFloor.Track91.middle x y false, RhoFloor.Track91.middle x y false, RhoFloor.Track91.middle x y false, RhoFloor.Track91.middle x y true, RhoFloor.Track91.middle x y true, x 3 + RhoFloor.Track91.scratch x * x 2, x 3 + RhoFloor.Track91.scratch x * x 2, x 3 + RhoFloor.Track91.scratch x * x 2]) ∧
                                (∀ (n : ℕ), LinearIndependent RhoFloor.Track67.B fun p => (Submodule.mkQ (RhoFloor.Track91.baseWords n)) (RhoFloor.Track91.mixedMon p)) ∧
                                  (∀ (n : ℕ), ∀ W ≤ RhoFloor.Track91.baseWords n, RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) = 2 * (n + 2)) ∧
                                    (∀ (n : ℕ),
                                        ∀ W ≤ RhoFloor.Track91.baseWords n,
                                          ∀ (i : RhoFloor.Track91.Lane n),
                                            (∀ (p : RhoFloor.Track91.Lane n × Bool), RhoFloor.Track91.mu Finset.univ (RhoFloor.Track67.plus W (RhoFloor.Track91.stock p)) ≤ 1) ∧
                                              RhoFloor.Track91.mu Finset.univ (RhoFloor.Track67.plus W (RhoFloor.Track91.stock (i, true))) = 1 ∧
                                                RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) = 2 * (n + 2) ∧ 1 < RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) ∧ ∀ (x : RhoFloor.Track91.Registers n), ∑ j, (List.filter Prod.fst (RhoFloor.Track91.borrowTrace (x j) (x (RhoFloor.Track91.nextLane j)))).length = 5 * (n + 2) ∧ ∑ j, (List.filter (fun p => !p.1) (RhoFloor.Track91.borrowTrace (x j) (x (RhoFloor.Track91.nextLane j)))).length = 6 * (n + 2)) ∧
                                      (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k), RhoFloor.Track91.packed (RhoFloor.Track91.ordered x) = x ∧ (RhoFloor.Track91.ordered x).length = (RhoFloor.Track91.nz x).card) ∧
                                        (∀ (k : ℕ) (d : Bool) {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)}, RhoFloor.Track91.Input k ⊆ W → ∃ V, RhoFloor.Track91.Build W (4 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasBits V fun x => RhoFloor.Track91.scanMask d (RhoFloor.Track91.ordered x)) ∧
                                          (∀ {k n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)}, RhoFloor.Track91.Plant k n W → RhoFloor.Track91.Corrects W 2 (46 * (3 ^ k) ^ 2)) ∧
                                            (∀ {k n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)}, RhoFloor.Track91.Plant k n W → RhoFloor.Track91.Corrects W 3 (64 * (3 ^ k) ^ 2)) ∧
                                              (∀ (k : ℕ), ∃ W p q r, RhoFloor.Track91.Plant k p W ∧ RhoFloor.Track91.Corrects W 2 q ∧ RhoFloor.Track91.Corrects W 3 r ∧ p + q ≤ 71 * (3 ^ k) ^ 2 ∧ p + r ≤ 89 * (3 ^ k) ^ 2) ∧
                                                (∀ {K L : Type} {F : RhoFloor.Track67.Word K → RhoFloor.Track67.Word L} {b t : ℕ}, RhoFloor.Track84.Computes (RhoFloor.Track84.copies b F) t → ∃ W, RhoFloor.Track67.Program (RhoFloor.Track91.A (fun x => K) Finset.univ) t W ∧ RhoFloor.Track91.Solves Finset.univ (fun x => F) W) ∧
                                                  (∀ {K L : Type} [Fintype K] {F : RhoFloor.Track67.Word K → RhoFloor.Track67.Word L} {r : ℕ} (b : ℕ), 0 < r → r ≤ RhoFloor.Track84.cubicRank F → RhoFloor.Track84.Computes F (r + 1) → RhoFloor.Track84.Exact (RhoFloor.Track84.copies b F) ((r + 1) * b)) ∧
                                                    (∀ (b : ℕ), RhoFloor.Track84.Exact (RhoFloor.Track84.copies b RhoFloor.Track84.inv4) (5 * b)) ∧
                                                      (∀ (b : ℕ), RhoFloor.Track84.Exact (RhoFloor.Track84.copies b ⇑(Equiv.symm (RhoFloor.Track84.chiPerm 2))) (6 * b)) ∧
                                                        (∀ (n : ℕ), RhoFloor.Track84.SectionOf (RhoFloor.Track84.copies n (RhoFloor.Track84.cyclic 3)) (RhoFloor.Track84.copies n RhoFloor.Track84.H3) ∧ RhoFloor.Track84.Exact (RhoFloor.Track84.copies n RhoFloor.Track84.H3) (4 * n)) ∧
                                                          (∀ {k : ℕ} (t : Bool) (d : RhoFloor.Track91.Image k) (f : RhoFloor.Track91.Site k), RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) f = (if t = true then 1 else RhoFloor.Frontier.Track52.f4Omega ^ 2) * RhoFloor.Track91.spec 1 d f + (if t = true then 1 else RhoFloor.Frontier.Track52.f4Omega) * RhoFloor.Track91.spec 1 d (-f) ^ 2) ∧
                                                            (∀ {k : ℕ} (t : Bool) (d : RhoFloor.Track91.Image k) (f : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.halfFT (RhoFloor.Track91.rows (RhoFloor.Track91.unpack d) t) f = RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) (f, 0) ∧ RhoFloor.Track91.halfFT (RhoFloor.Track91.cols (RhoFloor.Track91.unpack d) t) f = RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) (0, f)) ∧
                                                              (∀ {k s : ℕ} (b : RhoFloor.Track91.Image k), (RhoFloor.Track91.nz b).card ≤ s → (RhoFloor.Track91.nz (RhoFloor.Track91.S (RhoFloor.Track91.unpack (RhoFloor.Track91.spec (-1) b)))).card ≤ 4 * s ^ 2 ∧ (RhoFloor.Track91.nz (RhoFloor.Track91.S (RhoFloor.Track91.unpack (RhoFloor.Track91.spec (-1) b)))).card ≤ 8 * s ^ 2) ∧
                                                                (∀ {k s : ℕ} {e : ZMod 3}, e ≠ 0 → ∀ (c : RhoFloor.Frontier.Track52.V3 k) {a b : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4}, (RhoFloor.Track91.nz a).card ≤ s → (RhoFloor.Track91.nz b).card ≤ s → (∀ f ∈ RhoFloor.Track91.tests k s c, RhoFloor.Track91.dft e a f = RhoFloor.Track91.dft e b f) → a = b) ∧
                                                                  (∀ {k s : ℕ} (c : Fin (2 * s + 1) → RhoFloor.Frontier.Track52.V3 k), (∀ (i j : Fin (2 * s + 1)), i ≠ j → Disjoint (RhoFloor.Track91.tests k s (c i)) (RhoFloor.Track91.tests k s (c j))) → ∀ (a b : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4), (RhoFloor.Track91.nz a).card ≤ s → (RhoFloor.Track91.nz b).card ≤ s → ∀ (z : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4), s < RhoFloor.Track91.votes s c (a + RhoFloor.Track91.dft (-1) b) z ↔ z = b) ∧
                                                                    (Fintype.card RhoFloor.Frontier.Track52.F4 = 4 ∧ RhoFloor.Frontier.Track52.f4Omega ^ 2 + RhoFloor.Frontier.Track52.f4Omega + 1 = 0 ∧ RhoFloor.Frontier.Track52.f4Omega ≠ 1 ∧ ∀ (a b c d : ZMod 2), { re := a, im := b } * { re := c, im := d } = { re := a * c + b * d, im := a * c + (a + b) * (c + d) }) ∧
                                                                      (∀ {X Y : Type} [inst : Fintype X] [inst_1 : Zero Y] [inst_2 : DecidableEq Y] {a : X → Y} {x : X}, x ∈ RhoFloor.Track91.nz a ↔ a x ≠ 0) ∧
                                                                        (∀ {k : ℕ} (e : ZMod 3) (f g x : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.phase e (f + g) x = RhoFloor.Track91.phase e f x * RhoFloor.Track91.phase e g x) ∧
                                                                          (∀ {k : ℕ} (e : ZMod 3) (f x : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.phase e f x = RhoFloor.Track91.phase e x f) ∧
                                                                            (∀ {k : ℕ} (e : ZMod 3) (f x : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.phase e f x = ∏ i, RhoFloor.Frontier.Track52.f4OmegaPow (e * (f i * x i))) ∧
                                                                              (∀ {e : ZMod 3}, e ≠ 0 → ∀ (x a : ZMod 3), ∑ t, RhoFloor.Frontier.Track52.f4OmegaPow (e * (t * x)) * RhoFloor.Frontier.Track52.f4OmegaPow (-(e * (t * a))) = if x = a then 1 else 0) ∧
                                                                                (∀ {k : ℕ} {e : ZMod 3}, e ≠ 0 → ∀ (f g : RhoFloor.Frontier.Track52.V3 k), ∑ x, RhoFloor.Track91.phase e f x * RhoFloor.Track91.phase (-e) x g = if f = g then 1 else 0) ∧
                                                                                  (∀ {k : ℕ} {e : ZMod 3}, e ≠ 0 → ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4), RhoFloor.Track91.dft e (RhoFloor.Track91.dft (-e) a) = a) ∧
                                                                                    (∀ {k : ℕ} {e : ZMod 3}, e ≠ 0 → ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4) (i : Fin k) (z : ZMod 3) (f : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.dft e (RhoFloor.Track91.part a i z) f = ∑ t, RhoFloor.Track91.dft e a (f + Pi.single i t) * RhoFloor.Frontier.Track52.f4OmegaPow (-(e * (t * z)))) ∧
                                                                                      (∀ {k j : ℕ} {e : ZMod 3}, e ≠ 0 → ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4), a ≠ 0 → (∀ (f : Fin k → ZMod 3), (RhoFloor.Track91.nz f).card ≤ j → RhoFloor.Track91.dft e a f = 0) → 2 ^ (j + 1) ≤ (RhoFloor.Track91.nz a).card) ∧
                                                                                        (∀ {k : ℕ} {e : ZMod 3}, e ≠ 0 → ∀ {u : ℕ} {a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4}, a ≠ 0 → (RhoFloor.Track91.nz a).card ≤ u → ∃ f, (RhoFloor.Track91.nz f).card ≤ Nat.log 2 u ∧ RhoFloor.Track91.dft e a f ≠ 0) ∧
                                                                                          (∀ (j : ℕ) (e : ZMod 3), (RhoFloor.Track91.nz (RhoFloor.Track91.differences (j + 1))).card = 2 ^ (j + 1) ∧ ∀ (f : Fin (j + 1) → ZMod 3), (RhoFloor.Track91.nz f).card ≤ j → RhoFloor.Track91.dft e (RhoFloor.Track91.differences (j + 1)) f = 0) ∧
                                                                                            (∀ {X : Type} {n : ℕ} {W U : RhoFloor.Track91.Pool X}, RhoFloor.Track91.Build W n U → W ⊆ U) ∧
                                                                                              (∀ {X : Type} {m n : ℕ} {W U V : RhoFloor.Track91.Pool X}, RhoFloor.Track91.Build W n U → RhoFloor.Track91.Build U m V → RhoFloor.Track91.Build W (n + m) V) ∧
                                                                                                (∀ {X : Type} {m n : ℕ} {W U V : RhoFloor.Track91.Pool X}, RhoFloor.Track91.Build W n U → RhoFloor.Track91.Build W m V → RhoFloor.Track91.Build W (n + m) (U ∪ V)) ∧
                                                                                                  (∀ {X Y : Type} {n : ℕ} {W V : RhoFloor.Track91.Pool X}, RhoFloor.Track91.Build W n V → ∀ (e : Y → X) {A : RhoFloor.Track91.Pool Y}, (∀ a ∈ W, a ∘ e ∈ A) → ∃ C, RhoFloor.Track91.Build A n C ∧ ∀ a ∈ V, a ∘ e ∈ C) ∧
                                                                                                    (∀ {X I : Type} {n : ℕ} {W : RhoFloor.Track91.Pool X} [inst : Fintype I] (Q : I → RhoFloor.Track91.Pool X → Prop), (∀ (i : I) (A B : RhoFloor.Track91.Pool X), A ⊆ B → Q i A → Q i B) → (∀ (i : I), ∃ V, RhoFloor.Track91.Build W n V ∧ Q i V) → ∃ V, RhoFloor.Track91.Build W (Fintype.card I * n) V ∧ ∀ (i : I), Q i V) ∧
                                                                                                      (∀ {X I : Type} {W : RhoFloor.Track91.Pool X}, 0 ∈ W → ∀ (s : Finset I) (a : I → X → ZMod 2), (∀ (i : I), a i ∈ W) → ∃ V, RhoFloor.Track91.Build W (s.card - 1) V ∧ (fun x => ∑ i ∈ s, a i x) ∈ V) ∧
                                                                                                        (∀ {k : ℕ}, RhoFloor.Track91.HasBits (RhoFloor.Track91.Input k) id) ∧
                                                                                                          (∀ (k : ℕ), Fintype.card (RhoFloor.Track91.Slot k) = 2 * (3 ^ k) ^ 2) ∧
                                                                                                            (∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a b : X → RhoFloor.Track91.Image k}, RhoFloor.Track91.HasImage W a → RhoFloor.Track91.HasImage W b → ∃ V, RhoFloor.Track91.Build W (2 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasImage V fun x => a x + b x) ∧
                                                                                                              (∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k}, RhoFloor.Track91.HasBits W a → 0 ∈ W → ∃ V, RhoFloor.Track91.Build W (4 * 3 ^ k * (3 ^ k - 1)) V ∧ RhoFloor.Track91.HasMargins V a) ∧
                                                                                                                (∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k}, RhoFloor.Track91.HasBits W a → 0 ∈ W → ∃ V, RhoFloor.Track91.Build W (12 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasMargins V a ∧ RhoFloor.Track91.HasProj V a) ∧
                                                                                                                  (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
                                                                                                                      RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
                                                                                                                        RhoFloor.Track91.Solves s F W →
                                                                                                                          RhoFloor.Track91.mu s W ≠ 0 →
                                                                                                                            ∃ i ∈ s,
                                                                                                                              (s.erase i).Nonempty ∧
                                                                                                                                ∃ v u f g j P,
                                                                                                                                  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P ∧
                                                                                                                                    P ≤ RhoFloor.Track91.J I s ∧
                                                                                                                                      P ≤ W ∧
                                                                                                                                        f ∈ P ∧
                                                                                                                                          g ∈ P ∧
                                                                                                                                            f * g ∈ W ∧
                                                                                                                                              f * g ∉ RhoFloor.Track91.J I s ∧
                                                                                                                                                u = (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) f ∧
                                                                                                                                                  have T := RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u);
                                                                                                                                                  (∀ (a b : ((a : ι) → RhoFloor.Track67.Word (I a)) → RhoFloor.Track67.B), T (a * b) = T a * T b) ∧
                                                                                                                                                    T (f * g) = 0 ∧ Submodule.map T (RhoFloor.Track91.J I s) ≤ RhoFloor.Track91.J I (s.erase i) ∧ RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) (j + t) (Submodule.map T W) ∧ RhoFloor.Track91.Solves (s.erase i) F (Submodule.map T W) ∧ RhoFloor.Track91.mu (s.erase i) (Submodule.map T W) + 1 ≤ RhoFloor.Track91.mu s W ∧ RhoFloor.Track91.debt (s.erase i) (Submodule.map T W) + RhoFloor.Track91.rho (F i) + 1 ≤ RhoFloor.Track91.debt s W) ∧
                                                                                                                    (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c r : ℕ},
                                                                                                                        RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W → RhoFloor.Track91.Solves s F W → (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) → (∀ i ∈ s, r ≤ RhoFloor.Track91.rho (F i)) → RhoFloor.Track91.debt s W ≤ t ∧ ∃ l ≤ min (RhoFloor.Track91.mu s W) (s.card - 1), (s.card - l) * c + l * (r + 1) ≤ RhoFloor.Track91.debt s W) ∧
                                                                                                                      (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c r : ℕ},
                                                                                                                          RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W → RhoFloor.Track91.Solves s F W → (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) → (∀ i ∈ s, r ≤ RhoFloor.Track91.rho (F i)) → t < s.card * c → r + 1 < c ∧ s.card * c - t ≤ RhoFloor.Track91.mu s W * (c - r - 1)) ∧
                                                                                                                        (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k), RhoFloor.Track91.packed (RhoFloor.Track91.active x) = x ∧ (RhoFloor.Track91.active x).length = (RhoFloor.Track91.nz x).card) ∧
                                                                                                                          (∀ {k : ℕ} (p : RhoFloor.Track91.Slot k) (l : List (RhoFloor.Track91.Slot k)), RhoFloor.Track91.packed (p :: l) = RhoFloor.Track91.atom p + RhoFloor.Track91.packed l) ∧
                                                                                                                            (∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a (b + c) = RhoFloor.Track91.beta a b + RhoFloor.Track91.beta a c) ∧
                                                                                                                              (∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a b = RhoFloor.Track91.beta b a) ∧
                                                                                                                                (∀ {k : ℕ} (a : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a a = 0) ∧
                                                                                                                                  (∀ {k : ℕ} (a : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a 0 = 0) ∧
                                                                                                                                    (∀ {k : ℕ} (a : RhoFloor.Track91.Slot k) (l : List (RhoFloor.Track91.Slot k)), RhoFloor.Track91.pairs (a :: l) = RhoFloor.Track91.beta (RhoFloor.Track91.atom a) (RhoFloor.Track91.packed l) + RhoFloor.Track91.pairs l) ∧
                                                                                                                                      (∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)), RhoFloor.Track91.S (RhoFloor.Track91.packed l) = RhoFloor.Track91.L (RhoFloor.Track91.packed l) + RhoFloor.Track91.pairs l) ∧
                                                                                                                                        (∀ {k : ℕ} (a b z : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta (a + z) (b + z) = RhoFloor.Track91.beta a (b + z) + RhoFloor.Track91.beta b z) ∧
                                                                                                                                          (∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)), (RhoFloor.Track91.masks l).length = l.length / 2 ∧ RhoFloor.Track91.S (RhoFloor.Track91.packed l) + (List.map (fun p => RhoFloor.Track91.beta p.1 p.2) (RhoFloor.Track91.masks l)).sum = RhoFloor.Track91.L (RhoFloor.Track91.packed l)) ∧
                                                                                                                                            (∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)), l.length ≤ 2 → RhoFloor.Track91.S (RhoFloor.Track91.packed l) + RhoFloor.Track91.beta (RhoFloor.Track91.firstMask l) (RhoFloor.Track91.packed l) = RhoFloor.Track91.L (RhoFloor.Track91.packed l)) ∧
                                                                                                                                              (∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)), l.length ≤ 3 → RhoFloor.Track91.S (RhoFloor.Track91.packed l) + RhoFloor.Track91.beta (RhoFloor.Track91.oddMask l) (RhoFloor.Track91.packed l.tail) = RhoFloor.Track91.L (RhoFloor.Track91.packed l)) ∧
                                                                                                                                                (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k), (RhoFloor.Track91.nz x).card ≤ 2 → RhoFloor.Track91.S x + RhoFloor.Track91.beta (RhoFloor.Track91.firstMask (RhoFloor.Track91.active x)) x = RhoFloor.Track91.L x) ∧
                                                                                                                                                  (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k), (RhoFloor.Track91.nz x).card ≤ 3 → RhoFloor.Track91.S x + RhoFloor.Track91.beta (RhoFloor.Track91.oddMask (RhoFloor.Track91.active x)) (RhoFloor.Track91.packed (RhoFloor.Track91.active x).tail) = RhoFloor.Track91.L x) ∧
                                                                                                                                                    ((RhoFloor.Track91.nz (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots)).card = 4 ∧ RhoFloor.Track91.S (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots) + RhoFloor.Track91.beta (RhoFloor.Track91.oddMask RhoFloor.Track91.fourSlots) (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots.tail) ≠ RhoFloor.Track91.L (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots)) ∧
                                                                                                                                                      (∀ {k : ℕ} {u w v z : RhoFloor.Frontier.Track52.V3 k},
                                                                                                                                                          u ≠ w →
                                                                                                                                                            v ≠ z →
                                                                                                                                                              have a := RhoFloor.Track91.atom (false, u, v) + RhoFloor.Track91.atom (false, w, z);
                                                                                                                                                              have b := RhoFloor.Track91.atom (false, u, z) + RhoFloor.Track91.atom (false, w, v);
                                                                                                                                                              (RhoFloor.Track91.nz a).card ≤ 2 ∧ (RhoFloor.Track91.nz b).card ≤ 2 ∧ RhoFloor.Track91.rows a = RhoFloor.Track91.rows b ∧ RhoFloor.Track91.cols a = RhoFloor.Track91.cols b ∧ RhoFloor.Track91.L a ≠ RhoFloor.Track91.L b) ∧
                                                                                                                                                        (∀ {k : ℕ} (u w v z : RhoFloor.Frontier.Track52.V3 k), u ≠ w → v ≠ z → ¬∃ D, ∀ (x : RhoFloor.Track91.Bits k), (RhoFloor.Track91.nz x).card ≤ 2 → RhoFloor.Track91.S x + D (RhoFloor.Track91.rows x) (RhoFloor.Track91.cols x) = RhoFloor.Track91.L x) ∧
                                                                                                                                                          (∀ {D K s : ℕ}, 4 * s ≤ K → (RhoFloor.Track91.badGraphs D K s).card ≤ RhoFloor.Track91.unionCost D K s) ∧
                                                                                                                                                            (∀ {D K s : ℕ}, 4 * s ≤ K → RhoFloor.Track91.unionCost D K s < K ^ (8 * D) → ∃ g, RhoFloor.Track91.Expands g s) ∧
                                                                                                                                                              (∀ {D K : ℕ} {g : RhoFloor.Track91.Graph D K} {a : Finset (Fin D)}, 4 * a.card < (RhoFloor.Track91.neighbors g a).card → ∃ p ∈ RhoFloor.Track91.edges a, RhoFloor.Track91.degree g a (g p) = 1) ∧
                                                                                                                                                                (∀ {D K s : ℕ} {g : RhoFloor.Track91.Graph D K}, RhoFloor.Track91.Expands g s → ∀ (a : Finset (Fin D)), a.card ≤ s → ∀ (n : ℕ), a.card ≤ n → (RhoFloor.Track91.peel g)^[n] a = ∅) ∧
                                                                                                                                                                  (∀ (a : Finset ℕ) {i j : ℕ}, i ∈ a → i < j → RhoFloor.Track91.rankAt a i < RhoFloor.Track91.rankAt a j ∧ RhoFloor.Track91.rankAt a j ≤ RhoFloor.Track91.rankAt a i + (j - i)) ∧
                                                                                                                                                                    (∀ (a : Finset ℕ) {i j lo w : ℕ}, i ∈ a → i < j → lo ≤ i → j < lo + w → RhoFloor.Track91.rankAt a i % w ≠ RhoFloor.Track91.rankAt a j % w) ∧
                                                                                                                                                                      (∀ (a : Finset ℕ) {i j lo stage : ℕ}, i ∈ a → i < j → lo ≤ i → j < lo + 2 ^ (stage + 1) → RhoFloor.Track91.rankAt a i % 2 ^ stage = RhoFloor.Track91.rankAt a j % 2 ^ stage → RhoFloor.Track91.rankAt a i / 2 ^ stage % 2 ≠ RhoFloor.Track91.rankAt a j / 2 ^ stage % 2) ∧
                                                                                                                                                                        (∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a b : X → RhoFloor.Track91.Bits k}, RhoFloor.Track91.HasProj W a → RhoFloor.Track91.HasProj W b → ∃ V, RhoFloor.Track91.Build W (13 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasImage V fun x => RhoFloor.Track91.H (a x) (b x)) ∧
                                                                                                                                                                          (∀ {X : Type} {k : ℕ} {W V : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k}, W ⊆ V → RhoFloor.Track91.HasProj W a → RhoFloor.Track91.HasProj V a) ∧
                                                                                                                                                                            (∀ (k : ℕ), ∃ W, RhoFloor.Track91.Plant k (25 * (3 ^ k) ^ 2) W) ∧
                                                                                                                                                                              (∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k}, RhoFloor.Track91.HasBits W a → RhoFloor.Track91.HasMargins W a → ∃ V, RhoFloor.Track91.Build W (10 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasBits V fun x => RhoFloor.Track91.E (a x)) ∧
                                                                                                                                                                                (∀ {k m n : ℕ} {W V : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)} {d : RhoFloor.Track91.Bits k → RhoFloor.Track91.Image k} {r : ℕ},
                                                                                                                                                                                    RhoFloor.Track91.HasImage W RhoFloor.Track91.S → RhoFloor.Track91.Build W n V → RhoFloor.Track91.HasImage V d → (∀ (x : RhoFloor.Track91.Slot k → ZMod 2), (RhoFloor.Track91.nz x).card ≤ r → RhoFloor.Track91.S x + d x = RhoFloor.Track91.L x) → n + 2 * (3 ^ k) ^ 2 ≤ m → RhoFloor.Track91.Corrects W r m) ∧
                                                                                                                                                                                  (∀ {k m n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)} {r : ℕ}, RhoFloor.Track91.Plant k n W → RhoFloor.Track91.Solver k (min (2 * (3 ^ k) ^ 2) (r * (r - 1))) m → RhoFloor.Track91.Corrects W r (12 * (3 ^ k) ^ 2 + m)) ∧
                                                                                                                                                                                    (∀ {k m n : ℕ} {W V : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)} {r : ℕ} {a b : RhoFloor.Track91.Bits k → RhoFloor.Track91.Bits k},
                                                                                                                                                                                        RhoFloor.Track91.HasImage W RhoFloor.Track91.S → RhoFloor.Track91.Build W n V → RhoFloor.Track91.HasProj V a → RhoFloor.Track91.HasProj V b → (∀ (x : RhoFloor.Track91.Slot k → ZMod 2), (RhoFloor.Track91.nz x).card ≤ r → RhoFloor.Track91.S x + RhoFloor.Track91.beta (a x) (b x) = RhoFloor.Track91.L x) → n + 30 * (3 ^ k) ^ 2 ≤ m → RhoFloor.Track91.Corrects W r m) ∧
                                                                                                                                                                                      (∀ (k r : ℕ), RhoFloor.Track91.Solver k r (RhoFloor.Track91.uncond k r)) ∧
                                                                                                                                                                                        (∀ {k p : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)}, RhoFloor.Track91.Plant k p W → ∀ (r : ℕ), RhoFloor.Track91.cond p W r ≤ p + 12 * (3 ^ k) ^ 2 + RhoFloor.Track91.uncond k (min (2 * (3 ^ k) ^ 2) (r * (r - 1)))) ∧
                                                                                                                                                                                          (∀ {X Y : Type} [Fintype X] [inst : AddCommGroup Y] [inst_1 : _root_.Module RhoFloor.Track67.B Y] (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] Y) (U : RhoFloor.Track67.Space X), Module.finrank RhoFloor.Track67.B ↥(Submodule.map D U) + RhoFloor.Track67.dim (U ⊓ D.ker) = RhoFloor.Track67.dim U) ∧
                                                                                                                                                                                            (∀ {X Y : Type} [Fintype X] [inst : AddCommGroup Y] [inst_1 : _root_.Module RhoFloor.Track67.B Y] (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] Y) {U V : RhoFloor.Track67.Space X}, U ≤ V → Module.finrank RhoFloor.Track67.B ↥(Submodule.map D V) + RhoFloor.Track67.dim U ≤ Module.finrank RhoFloor.Track67.B ↥(Submodule.map D U) + RhoFloor.Track67.dim V) ∧
                                                                                                                                                                                              (∀ {ι : Type} {I : ι → Type} [Fintype ι] [(i : ι) → Fintype (I i)] (s : Finset ι) (W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)), RhoFloor.Track91.mu s W + RhoFloor.Track67.dim (W ⊓ RhoFloor.Track91.J I s) = RhoFloor.Track67.dim W ∧ RhoFloor.Track91.mu s W + RhoFloor.Track67.dim (RhoFloor.Track91.J I s) = RhoFloor.Track67.dim (W ⊔ RhoFloor.Track91.J I s)) ∧
                                                                                                                                                                                                (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)], RhoFloor.Track91.mu s W = 0 ↔ W ≤ RhoFloor.Track91.J I s) ∧
                                                                                                                                                                                                  (∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)] (s : Finset ι) (i : ι), RhoFloor.Track67.dim (RhoFloor.Track91.A I s) + 1 ≤ RhoFloor.Track67.dim (RhoFloor.Track91.A I (s.erase i)) + RhoFloor.Track67.dim (RhoFloor.Track84.vars (I i))) ∧
                                                                                                                                                                                                    (∀ {X Y : Type} [Fintype X] [Fintype Y] {U V : RhoFloor.Track67.Space X} {S : RhoFloor.Track67.Space Y} (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word Y), U ≤ V → Submodule.map D U ≤ S → RhoFloor.Track67.dim U + Module.finrank RhoFloor.Track67.B ↥(Submodule.map (Submodule.mkQ S) (Submodule.map D V)) ≤ RhoFloor.Track67.dim V) ∧
                                                                                                                                                                                                      (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
                                                                                                                                                                                                          RhoFloor.Track91.Solves s F W → ∀ (i : ι) (v : RhoFloor.Track91.Grid I → RhoFloor.Track67.Word (I i)), RhoFloor.Track91.Solves (s.erase i) F (Submodule.map (RhoFloor.Track91.pull fun x => Function.update x i (v x)) W)) ∧
                                                                                                                                                                                                        (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ} {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] (i : ι), RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P → P ≤ RhoFloor.Track91.J I s → ∀ {a : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)}, a ∈ P → (RhoFloor.Track91.liftAt I i) ((RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) a) ∈ P) ∧
                                                                                                                                                                                                          (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ} {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
                                                                                                                                                                                                              i ∈ s →
                                                                                                                                                                                                                RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P →
                                                                                                                                                                                                                  P ≤ RhoFloor.Track91.J I s →
                                                                                                                                                                                                                    RhoFloor.Track67.Program (RhoFloor.Track84.vars (I i)) t (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) P) ∧
                                                                                                                                                                                                                      RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) t (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P) ∧
                                                                                                                                                                                                                        P = Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P ⊔ Submodule.map (RhoFloor.Track91.liftAt I i) (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) P) ∧ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P) = 1) ∧
                                                                                                                                                                                                            (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c : ℕ},
                                                                                                                                                                                                                i ∈ s → RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W → W ≤ RhoFloor.Track91.J I s → RhoFloor.Track91.Solves s F W → RhoFloor.Track84.Exact (F i) c → RhoFloor.Track91.debt (s.erase i) (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) W) + c ≤ RhoFloor.Track91.debt s W) ∧
                                                                                                                                                                                                              (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c : ℕ},
                                                                                                                                                                                                                  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W → RhoFloor.Track91.mu s W = 0 → RhoFloor.Track91.Solves s F W → (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) → s.card * c ≤ RhoFloor.Track91.debt s W) ∧
                                                                                                                                                                                                                (∀ (r : ℕ), RhoFloor.Track67.dim (RhoFloor.Track91.off r).range = 2 * (r / 2)) ∧
                                                                                                                                                                                                                  (∀ {r n : ℕ} (a b : Fin n → RhoFloor.Track67.Cube r), (∀ (i j : Fin r), (if i = j then 0 else 1) = ∑ k, (a k i * b k j + b k i * a k j)) → r / 2 ≤ n) ∧
                                                                                                                                                                                                                    (∀ (r : ℕ) (i j : Fin r), (if i = j then 0 else 1) = ∑ q, (RhoFloor.Track91.oddLeft r q i * RhoFloor.Track91.oddRight r q j + RhoFloor.Track91.oddRight r q i * RhoFloor.Track91.oddLeft r q j)) ∧
                                                                                                                                                                                                                      (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k), RhoFloor.Track91.E x = RhoFloor.Track91.outerBits x x + x) ∧
                                                                                                                                                                                                                        (∀ {k r : ℕ} (x : RhoFloor.Track91.Bits k), (RhoFloor.Track91.nz x).card ≤ r → (RhoFloor.Track91.nz (RhoFloor.Track91.E x)).card ≤ min (2 * (3 ^ k) ^ 2) (r * (r - 1))) ∧
                                                                                                                                                                                                                          (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k) (p : RhoFloor.Track91.Site k), RhoFloor.Track91.encode x p = { re := x (false, p), im := x (true, p) }) ∧
                                                                                                                                                                                                                            (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k), RhoFloor.Track91.unpack (RhoFloor.Track91.encode x) = x) ∧
                                                                                                                                                                                                                              (∀ {k : ℕ} (x : RhoFloor.Track91.Image k), RhoFloor.Track91.encode (RhoFloor.Track91.unpack x) = x) ∧
                                                                                                                                                                                                                                (∀ {k : ℕ} {e : ZMod 3}, e ≠ 0 → ∀ (a : RhoFloor.Track91.Image k), RhoFloor.Track91.spec e (RhoFloor.Track91.spec (-e) a) = a) ∧
                                                                                                                                                                                                                                  (∀ {k : ℕ}, Function.Injective RhoFloor.Track91.L) ∧
                                                                                                                                                                                                                                    (∀ {k : ℕ} (x y : RhoFloor.Track91.Bits k), RhoFloor.Track91.L (x + y) = RhoFloor.Track91.L x + RhoFloor.Track91.L y) ∧
                                                                                                                                                                                                                                      (∀ {k : ℕ}, RhoFloor.Track91.L 0 = 0) ∧
                                                                                                                                                                                                                                        (∀ {k : ℕ} (x : RhoFloor.Track91.Image k), x + x = 0) ∧
                                                                                                                                                                                                                                          (∀ {k : ℕ} (x : RhoFloor.Track91.Bits k), RhoFloor.Track91.S x + RhoFloor.Track91.L (RhoFloor.Track91.E x) = RhoFloor.Track91.L x) ∧
                                                                                                                                                                                                                                            (∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k) (f g : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.H a b (f, g) = ∑ t, RhoFloor.Track91.basisBit t * (RhoFloor.Track91.halfFT (RhoFloor.Track91.rows a t) f * RhoFloor.Track91.halfFT (RhoFloor.Track91.cols b t) g)) ∧
                                                                                                                                                                                                                                              (∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k), RhoFloor.Track91.H (a + b) c = RhoFloor.Track91.H a c + RhoFloor.Track91.H b c) ∧
                                                                                                                                                                                                                                                (∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k), RhoFloor.Track91.H a (b + c) = RhoFloor.Track91.H a b + RhoFloor.Track91.H a c) ∧
                                                                                                                                                                                                                                                  (∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k), RhoFloor.Track91.S (a + b) = RhoFloor.Track91.S a + RhoFloor.Track91.S b + RhoFloor.Track91.beta a b) ∧
                                                                                                                                                                                                                                                    (∀ {k : ℕ} (a c : Bool) (u v i : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.rows (RhoFloor.Track91.atom (a, u, v)) c i = if c = a ∧ i = u then 1 else 0) ∧
                                                                                                                                                                                                                                                      (∀ {k : ℕ} (a c : Bool) (u v j : RhoFloor.Frontier.Track52.V3 k), RhoFloor.Track91.cols (RhoFloor.Track91.atom (a, u, v)) c j = if c = a ∧ j = v then 1 else 0) ∧
                                                                                                                                                                                                                                                        (∀ {k : ℕ} (p q : RhoFloor.Track91.Slot k), RhoFloor.Track91.outerBits (RhoFloor.Track91.atom p) (RhoFloor.Track91.atom q) = if p.1 = q.1 then RhoFloor.Track91.atom (p.1, p.2.1, q.2.2) else 0) ∧
                                                                                                                                                                                                                                                          (∀ {k : ℕ} (p : RhoFloor.Track91.Slot k), RhoFloor.Track91.S (RhoFloor.Track91.atom p) = RhoFloor.Track91.L (RhoFloor.Track91.atom p)) ∧
                                                                                                                                                                                                                                                            (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ} {W U : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)}, RhoFloor.Track91.A I s ≤ U → RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W → ¬W ≤ U → ∃ j P, RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P ∧ P ≤ U ∧ P ≤ W ∧ ∃ a ∈ P, ∃ b ∈ P, a * b ∈ W ∧ a * b ∉ U) ∧
                                                                                                                                                                                                                                                              (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι], f ∈ RhoFloor.Track91.J I s → (f ≠ fun x => f 0) → ∃ i ∈ s, ∃ v, f (RhoFloor.Track91.injectAt I i v) + f 0 = 1) ∧
                                                                                                                                                                                                                                                                (∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] (i : ι) (v : RhoFloor.Track67.Word (I i)) (u a : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)), (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) ((RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) a) = (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) a) ∧
                                                                                                                                                                                                                                                                  (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι] {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))} {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} (v : RhoFloor.Track67.Word (I i)),
                                                                                                                                                                                                                                                                      RhoFloor.Track91.bank (s.erase i) V ≤ P → u ∈ P → Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) (RhoFloor.Track91.bank s V) ≤ P) ∧
                                                                                                                                                                                                                                                                    (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ} {P W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
                                                                                                                                                                                                                                                                        i ∈ s →
                                                                                                                                                                                                                                                                          ∀ (v : RhoFloor.Track67.Word (I i)),
                                                                                                                                                                                                                                                                            RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
                                                                                                                                                                                                                                                                              ∀ {j : ℕ},
                                                                                                                                                                                                                                                                                RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P →
                                                                                                                                                                                                                                                                                  P ≤ RhoFloor.Track91.J I s →
                                                                                                                                                                                                                                                                                    P ≤ W →
                                                                                                                                                                                                                                                                                      ∀ {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
                                                                                                                                                                                                                                                                                        u ∈ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P →
                                                                                                                                                                                                                                                                                          RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) (j + t) (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) W) ∧ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) (RhoFloor.Track91.J I s) ≤ RhoFloor.Track91.J I (s.erase i)) ∧
                                                                                                                                                                                                                                                                      (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
                                                                                                                                                                                                                                                                          f ∈ RhoFloor.Track91.J I s → ∀ {v : RhoFloor.Track67.Word (I i)}, f (RhoFloor.Track91.injectAt I i v) + f 0 = 1 → ∀ (g : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)), (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v ((RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) f))) (f * g) = 0) ∧
                                                                                                                                                                                                                                                                        (∀ {ι : Type} {I : ι → Type} {s : Finset ι} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
                                                                                                                                                                                                                                                                            {D : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I) →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
                                                                                                                                                                                                                                                                            Submodule.map D (RhoFloor.Track91.J I s) ≤ RhoFloor.Track91.J I (s.erase i) → f ∈ W → f ∉ RhoFloor.Track91.J I s → D f = 0 → RhoFloor.Track91.mu (s.erase i) (Submodule.map D W) + 1 ≤ RhoFloor.Track91.mu s W) ∧
                                                                                                                                                                                                                                                                          (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {P W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
                                                                                                                                                                                                                                                                              i ∈ s →
                                                                                                                                                                                                                                                                                ∀ (v : RhoFloor.Track67.Word (I i)) {j : ℕ},
                                                                                                                                                                                                                                                                                  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P →
                                                                                                                                                                                                                                                                                    P ≤ RhoFloor.Track91.J I s →
                                                                                                                                                                                                                                                                                      P ≤ W →
                                                                                                                                                                                                                                                                                        RhoFloor.Track91.Solves s F W →
                                                                                                                                                                                                                                                                                          ∀ {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
                                                                                                                                                                                                                                                                                            u ∈ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P →
                                                                                                                                                                                                                                                                                              f ∈ W → f ∉ RhoFloor.Track91.J I s → (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) f = 0 → RhoFloor.Track91.debt (s.erase i) (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) W) + RhoFloor.Track91.rho (F i) + 1 ≤ RhoFloor.Track91.debt s W) ∧
                                                                                                                                                                                                                                                                            (∀ {n : ℕ} (i : RhoFloor.Track91.Lane n) (t : Fin 11),
                                                                                                                                                                                                                                                                                ∀ W ≤ RhoFloor.Track91.baseWords n, RhoFloor.Track91.live W i t ≤ RhoFloor.Track91.baseWords n ∨ ∃ b, RhoFloor.Track91.live W i t ≤ RhoFloor.Track67.plus (RhoFloor.Track91.baseWords n) (RhoFloor.Track91.stock (i, b)) ∧ RhoFloor.Track91.stock (i, b) ∈ RhoFloor.Track91.live W i t) ∧
                                                                                                                                                                                                                                                                              (∀ {n : ℕ} (W : RhoFloor.Track91.Lane n → RhoFloor.Track67.Space (RhoFloor.Track91.Registers n)),
                                                                                                                                                                                                                                                                                  (∀ (i : RhoFloor.Track91.Lane n), W i ≤ RhoFloor.Track91.baseWords n) →
                                                                                                                                                                                                                                                                                    (∀ (i : RhoFloor.Track91.Lane n) (t : Fin 11), RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.live (W i) i t) ≤ 1) ∧ (∀ (i : RhoFloor.Track91.Lane n), RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.live (W i) i 6) = 1) ∧ RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.fullHistory W) = 2 * (n + 2)) ∧
                                                                                                                                                                                                                                                                                (∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
                                                                                                                                                                                                                                                                                    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
                                                                                                                                                                                                                                                                                      RhoFloor.Track91.Solves s F W →
                                                                                                                                                                                                                                                                                        ¬W ≤ RhoFloor.Track91.A I s →
                                                                                                                                                                                                                                                                                          ∃ i ∈ s,
                                                                                                                                                                                                                                                                                            ∃ k u a b,
                                                                                                                                                                                                                                                                                              a ∈ RhoFloor.Track91.A I s ∧
                                                                                                                                                                                                                                                                                                b ∈ RhoFloor.Track91.A I s ∧
                                                                                                                                                                                                                                                                                                  a * b ∈ W ∧
                                                                                                                                                                                                                                                                                                    a * b ∉ RhoFloor.Track91.A I s ∧
                                                                                                                                                                                                                                                                                                      u ∈ RhoFloor.Track91.A I (s.erase i) ∧
                                                                                                                                                                                                                                                                                                        have T := RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i (Pi.single k 1) u);
                                                                                                                                                                                                                                                                                                        T (a * b) = 0 ∧
                                                                                                                                                                                                                                                                                                          (∀ (l : O i), T ((RhoFloor.Track91.liftAt I i) (RhoFloor.Track67.coords (F i) l)) ∈ RhoFloor.Track91.A I (s.erase i)) ∧
                                                                                                                                                                                                                                                                                                            RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) t (Submodule.map T W) ∧ RhoFloor.Track91.Solves (s.erase i) F (Submodule.map T W) ∧ RhoFloor.Track91.debt (s.erase i) (Submodule.map T W) + (RhoFloor.Track84.cubicRank (F i) + 1) ≤ RhoFloor.Track91.debt s W) ∧
                                                                                                                                                                                                                                                                                  ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
                                                                                                                                                                                                                                                                                    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W → RhoFloor.Track91.Solves s F W → (∀ i ∈ s, 0 < RhoFloor.Track84.cubicRank (F i)) → RhoFloor.Track91.debt s W ≤ t ∧ ∑ i ∈ s, (RhoFloor.Track84.cubicRank (F i) + 1) ≤ RhoFloor.Track91.debt s W
```
