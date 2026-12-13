module

public import RhoFloor.ResolutionProofFloor
public import RhoFloor.Secp256k1
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Sym.Sym2
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Spectral Graph Theory, Discrete Cheeger, Expander Mixing, Rapid Mixing, Explicit Paley Expanders, and `2^(Ω(N))` Linear-Exponent General-DAG Tseitin Resolution

This module develops spectral expansion over finite `d`-regular graphs from first principles
and wires it end-to-end into `RhoFloor.ResolutionProofFloor` and `RhoFloor.Secp256k1`:

1. **`d`-Regular Graphs & Spectral Expansion (`IsSpectralExpander`):**
   `RegGraph V d`, adjacency operator `adjOp`, normalized random-walk operator `walkOp`,
   real inner product `innerR` / `normSqR`, symmetry (`adjOp_symm`), Cauchy–Schwarz
   (`innerR_sq_le`), operator-norm spectral gap `IsSpectralExpander`, Rayleigh bound
   (`rayleigh_le_of_spectralExpander`), graph-isomorphism invariance
   (`isSpectralExpander_of_equiv`), and automatic `3 ≤ |V|` (`three_le_card_of_spectralExpander`).

2. **Expander Mixing Lemma & Discrete Cheeger Edge Expansion:**
   Sharp and standard Expander Mixing Lemma (`expander_mixing_lemma_sharp`,
   `expander_mixing_lemma`), sharp quadratic edge expansion (`cheeger_edge_expansion_sharp`),
   classic Cheeger bound (`cheeger_edge_expansion_lower`), balanced-cut expansion
   (`cheeger_balanced_cut`), and spectral connectivity (`cutEdges_pos_of_spectralExpander`).

3. **Explicit Spectral Expanders — Paley Graphs over `ZMod q` (`q ≡ 1 (mod 4)` prime):**
   Exact regularity `d = (q - 1) / 2`, elementary character-shift sum (`quadraticChar_shift_sum`),
   strongly-regular quadratic operator identity `A² f + A f = ((q - 1) / 4) f` on mean-zero
   vectors (`paley_adj_sq_eq`), `‖A f‖ ≤ ((√q + 1) / 2) ‖f‖` (`paley_adjOp_normSqR_le`),
   full spectral expansion `paleyGraph_isSpectralExpander` with `λ = (√q + 1) / (q - 1) < 1`,
   and concrete instantiations for `q = 5, 13, 17, 29`.

4. **Rapid Random-Walk Mixing (`λ^t`) & `secp256k1` Cayley Instantiations:**
   `L²` decay (`l2_mixing_decay`), Total Variation decay (`tv_mixing_decay`,
   `tv_mixing_decay_pointMass`), logarithmic mixing time (`tv_mixing_time_log`), general
   finite abelian symmetric Cayley graphs (`cayleyGraph`), `secp256k1` Cayley graphs
   (`secp256k1CayleyGraph`, explicit 4-regular GLV Cayley graph `secp256k1GLVCayley`),
   `≤ 256`-step mixing and `Ω(n)` edge expansion on `secp256k1`, plus the unconditional
   explicit Paley Cayley expander `secp256k1PaleyCayley` directly on `Secp256k1.Subgroup`
   (exploiting `Secp256k1.n % 4 = 1`) with proved `λ < 2⁻¹²⁷`.

5. **Optimal `2^(Ω(N))` Linear-Exponent General-DAG Tseitin Resolution:**
   Undirected edge indexing via `Sym2 V` with exact handshaking identity (`two_mul_edgeCount`),
   `tseitinExpanderParity`, `expander_tseitin_initWidth`, `expander_tseitin_unsat`, exact
   `boundary = cutEdges` bijection (`expander_boundary_card_eq_cutEdges`), linear Resolution
   width `Ω((1 - λ) d N)` (`expander_tseitin_width_lower`), linear-exponent general-DAG
   size floor `2^(Ω((1 - λ)² d N))` (`expander_tseitin_dag_size_lower`, upgrading Wave 8's
   3D-grid `2^(Ω(N^(1/3)))`), unconditional Paley Tseitin bounds (`paley_tseitin_dag_size_lower`),
   and `secp256k1` point-sum Tseitin lifts (`secp256k1_expander_tseitin_dag_size_lower`,
   vertex-labeled `secp256k1` Paley expander family `secp256k1_labeled_paley_dag_size_lower`,
   and full-subgroup `secp256k1_paley_cayley_tseitin_dag_size_lower`).
-/

@[expose] public section

namespace RhoFloor.ExpanderSpectralFloor

open RhoFloor.ResolutionProofFloor
open RhoFloor.Secp256k1

/-! ## Part 1: `d`-Regular Graphs, Walk Operator, & Spectral Expansion -/

/-- A finite simple `d`-regular undirected graph on vertex type `V`. -/
structure RegGraph (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) where
  adj : V → V → Prop
  decAdj : DecidableRel adj
  symm : ∀ {u v : V}, adj u v → adj v u
  loopless : ∀ v : V, ¬ adj v v
  reg : ∀ v : V, letI := decAdj; (Finset.univ.filter (adj v)).card = d

attribute [instance] RegGraph.decAdj

section RegGraphBasics

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The finset of neighbors of a vertex `v` in `G`. -/
def RegGraph.neighborFinset (G : RegGraph V d) (v : V) : Finset V :=
  Finset.univ.filter (G.adj v)

@[simp]
theorem RegGraph.mem_neighborFinset (G : RegGraph V d) {v u : V} :
    u ∈ G.neighborFinset v ↔ G.adj v u := by
  simp [RegGraph.neighborFinset]

@[simp]
theorem RegGraph.card_neighborFinset (G : RegGraph V d) (v : V) :
    (G.neighborFinset v).card = d :=
  G.reg v

theorem RegGraph.adj_comm (G : RegGraph V d) (u v : V) : G.adj u v ↔ G.adj v u :=
  ⟨fun h => G.symm h, fun h => G.symm h⟩

theorem RegGraph.ne_of_adj (G : RegGraph V d) {u v : V} (h : G.adj u v) : u ≠ v := by
  rintro rfl
  exact G.loopless u h

/-- Cast the degree parameter of a `RegGraph` along a definitional-adjacency-preserving equality. -/
def RegGraph.castDeg {d₁ d₂ : ℕ} (G : RegGraph V d₁) (h : d₁ = d₂) : RegGraph V d₂ where
  adj := G.adj
  decAdj := G.decAdj
  symm := G.symm
  loopless := G.loopless
  reg v := (G.reg v).trans h

/-- Transport a `d`-regular graph along a bijection of vertex sets. -/
def RegGraph.mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (G : RegGraph V d) (e : V ≃ W) : RegGraph W d where
  adj x y := G.adj (e.symm x) (e.symm y)
  decAdj x y := G.decAdj (e.symm x) (e.symm y)
  symm h := G.symm h
  loopless x := G.loopless (e.symm x)
  reg w := by
    let _ : DecidableRel (fun x y : W => G.adj (e.symm x) (e.symm y)) :=
      fun x y => G.decAdj (e.symm x) (e.symm y)
    have hset :
        Finset.univ.filter (fun y : W => G.adj (e.symm w) (e.symm y)) =
          (G.neighborFinset (e.symm w)).map e.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RegGraph.mem_neighborFinset, Equiv.toEmbedding_apply]
      constructor
      · intro hy
        exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨u, hu, rfl⟩
        simpa using hu
    rw [hset, Finset.card_map, G.card_neighborFinset]

end RegGraphBasics

section InnerProductAndOperators

variable {V : Type*} [Fintype V]

/-- Standard real inner product on `V → ℝ`. -/
def innerR (f g : V → ℝ) : ℝ := ∑ v : V, f v * g v

/-- Squared Euclidean norm on `V → ℝ`. -/
def normSqR (f : V → ℝ) : ℝ := innerR f f

theorem innerR_comm (f g : V → ℝ) : innerR f g = innerR g f := by
  unfold innerR
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem innerR_add_left (f₁ f₂ g : V → ℝ) :
    innerR (fun v => f₁ v + f₂ v) g = innerR f₁ g + innerR f₂ g := by
  simp only [innerR, add_mul, Finset.sum_add_distrib]

theorem innerR_add_right (f g₁ g₂ : V → ℝ) :
    innerR f (fun v => g₁ v + g₂ v) = innerR f g₁ + innerR f g₂ := by
  simp only [innerR, mul_add, Finset.sum_add_distrib]

theorem innerR_sub_left (f₁ f₂ g : V → ℝ) :
    innerR (fun v => f₁ v - f₂ v) g = innerR f₁ g - innerR f₂ g := by
  simp only [innerR, sub_mul, Finset.sum_sub_distrib]

theorem innerR_sub_right (f g₁ g₂ : V → ℝ) :
    innerR f (fun v => g₁ v - g₂ v) = innerR f g₁ - innerR f g₂ := by
  simp only [innerR, mul_sub, Finset.sum_sub_distrib]

theorem innerR_smul_left (c : ℝ) (f g : V → ℝ) :
    innerR (fun v => c * f v) g = c * innerR f g := by
  simp only [innerR, mul_assoc, Finset.mul_sum]

theorem innerR_smul_right (c : ℝ) (f g : V → ℝ) :
    innerR f (fun v => c * g v) = c * innerR f g := by
  rw [innerR_comm, innerR_smul_left, innerR_comm]

theorem normSqR_eq_sum_sq (f : V → ℝ) : normSqR f = ∑ v : V, (f v) ^ 2 := by
  unfold normSqR innerR
  exact Finset.sum_congr rfl fun _ _ => (sq _).symm

theorem normSqR_nonneg (f : V → ℝ) : 0 ≤ normSqR f := by
  rw [normSqR_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSqR_smul (c : ℝ) (f : V → ℝ) :
    normSqR (fun v => c * f v) = c ^ 2 * normSqR f := by
  unfold normSqR
  rw [innerR_smul_left, innerR_smul_right]
  ring

theorem normSqR_sub (f g : V → ℝ) :
    normSqR (fun v => f v - g v) = normSqR f - 2 * innerR f g + normSqR g := by
  unfold normSqR
  rw [innerR_sub_left, innerR_sub_right, innerR_sub_right, innerR_comm g f]
  ring

theorem normSqR_eq_zero_iff (f : V → ℝ) : normSqR f = 0 ↔ ∀ v : V, f v = 0 := by
  rw [normSqR_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h v
    exact sq_eq_zero_iff.mp (h v (Finset.mem_univ v))
  · intro h v _
    rw [h v, zero_pow two_ne_zero]

/-- Finite-dimensional Cauchy–Schwarz inequality on `V → ℝ`. -/
theorem innerR_sq_le (f g : V → ℝ) : (innerR f g) ^ 2 ≤ normSqR f * normSqR g := by
  by_cases hg : normSqR g = 0
  · have hg0 : ∀ v, g v = 0 := (normSqR_eq_zero_iff g).mp hg
    have hfg : innerR f g = 0 := by
      unfold innerR
      exact Finset.sum_eq_zero fun v _ => by simp [hg0 v]
    rw [hfg, hg]
    simp
  · have hg_pos : 0 < normSqR g := lt_of_le_of_ne (normSqR_nonneg g) (Ne.symm hg)
    have hnn : 0 ≤ normSqR (fun v => normSqR g * f v - innerR f g * g v) := normSqR_nonneg _
    rw [normSqR_sub, normSqR_smul, normSqR_smul, innerR_smul_left, innerR_smul_right] at hnn
    have hfac :
        (normSqR g) ^ 2 * normSqR f - 2 * (normSqR g * (innerR f g * innerR f g)) +
            (innerR f g) ^ 2 * normSqR g =
          normSqR g * (normSqR f * normSqR g - (innerR f g) ^ 2) := by
      ring
    rw [hfac] at hnn
    have hdiff : 0 ≤ normSqR f * normSqR g - (innerR f g) ^ 2 :=
      nonneg_of_mul_nonneg_right hnn hg_pos
    linarith

theorem abs_innerR_le (f g : V → ℝ) :
    |innerR f g| ≤ Real.sqrt (normSqR f * normSqR g) := by
  have hsq : (innerR f g) ^ 2 ≤ (Real.sqrt (normSqR f * normSqR g)) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (normSqR_nonneg f) (normSqR_nonneg g))]
    exact innerR_sq_le f g
  exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

theorem abs_innerR_le_mul_sqrt (f g : V → ℝ) :
    |innerR f g| ≤ Real.sqrt (normSqR f) * Real.sqrt (normSqR g) := by
  rw [← Real.sqrt_mul (normSqR_nonneg f)]
  exact abs_innerR_le f g

variable [DecidableEq V] {d : ℕ}

/-- Adjacency operator `(A f)(v) = ∑_{u ~ v} f(u)`. -/
def adjOp (G : RegGraph V d) (f : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, f u

/-- Normalized random-walk operator `(P f)(v) = (1/d) ∑_{u ~ v} f(u)`. -/
noncomputable def walkOp (G : RegGraph V d) (f : V → ℝ) (v : V) : ℝ :=
  (1 / (d : ℝ)) * adjOp G f v

theorem adjOp_add (G : RegGraph V d) (f g : V → ℝ) :
    adjOp G (fun v => f v + g v) = fun v => adjOp G f v + adjOp G g v := by
  funext v
  simp only [adjOp, Finset.sum_add_distrib]

theorem adjOp_sub (G : RegGraph V d) (f g : V → ℝ) :
    adjOp G (fun v => f v - g v) = fun v => adjOp G f v - adjOp G g v := by
  funext v
  simp only [adjOp, Finset.sum_sub_distrib]

theorem adjOp_smul (G : RegGraph V d) (c : ℝ) (f : V → ℝ) :
    adjOp G (fun v => c * f v) = fun v => c * adjOp G f v := by
  funext v
  simp only [adjOp, Finset.mul_sum]

theorem adjOp_const (G : RegGraph V d) (c : ℝ) :
    adjOp G (fun _ => c) = fun _ => (d : ℝ) * c := by
  funext v
  simp [adjOp, Finset.sum_const, nsmul_eq_mul]

theorem adjOp_one (G : RegGraph V d) :
    adjOp G (fun _ => (1 : ℝ)) = fun _ => (d : ℝ) := by
  simpa using adjOp_const G 1

/-- Self-adjointness of `adjOp G` with respect to `innerR`. -/
theorem adjOp_symm (G : RegGraph V d) (f g : V → ℝ) :
    innerR f (adjOp G g) = innerR (adjOp G f) g := by
  unfold innerR adjOp
  have hL :
      ∀ v : V,
        f v * (∑ u ∈ G.neighborFinset v, g u) =
          ∑ u : V, if G.adj v u then f v * g u else 0 := by
    intro v
    rw [Finset.mul_sum, RegGraph.neighborFinset, Finset.sum_filter]
  have hR :
      ∀ u : V,
        (∑ v ∈ G.neighborFinset u, f v) * g u =
          ∑ v : V, if G.adj u v then f v * g u else 0 := by
    intro u
    rw [Finset.sum_mul, RegGraph.neighborFinset, Finset.sum_filter]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.adj v u
  · simp [h, G.symm h]
  · have h' : ¬ G.adj u v := fun huv => h (G.symm huv)
    simp [h, h']

theorem sum_adjOp (G : RegGraph V d) (f : V → ℝ) :
    ∑ v : V, adjOp G f v = (d : ℝ) * ∑ v : V, f v := by
  have h := adjOp_symm G (fun _ => (1 : ℝ)) f
  simp only [innerR, one_mul, adjOp_one] at h
  rw [h, ← Finset.mul_sum]

theorem walkOp_sub (G : RegGraph V d) (f g : V → ℝ) :
    walkOp G (f - g) = walkOp G f - walkOp G g := by
  funext v
  simp only [Pi.sub_apply, walkOp]
  have hsub : adjOp G (fun x => f x - g x) v = adjOp G f v - adjOp G g v :=
    congrFun (adjOp_sub G f g) v
  rw [show adjOp G (f - g) v = adjOp G (fun x => f x - g x) v from rfl, hsub]
  ring

theorem walkOp_const (G : RegGraph V d) (hd : 0 < d) (c : ℝ) :
    walkOp G (fun _ => c) = fun _ => c := by
  funext v
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  simp only [walkOp, adjOp_const]
  field_simp [hd']

theorem sum_walkOp (G : RegGraph V d) (hd : 0 < d) (f : V → ℝ) :
    ∑ v : V, walkOp G f v = ∑ v : V, f v := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  simp only [walkOp, ← Finset.mul_sum, sum_adjOp]
  field_simp [hd']

/-- A `d`-regular graph `G` is a `λ`-spectral expander if `0 ≤ λ` and the adjacency operator
contracts every mean-zero function `f : V → ℝ` by at most `λ · d` in `L²`. -/
def IsSpectralExpander (G : RegGraph V d) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ f : V → ℝ, (∑ v : V, f v = 0) →
    normSqR (adjOp G f) ≤ (lam * (d : ℝ)) ^ 2 * normSqR f

/-- Spectral expansion is invariant under graph isomorphism. -/
theorem isSpectralExpander_of_equiv {W : Type*} [Fintype W] [DecidableEq W]
    {G : RegGraph V d} {H : RegGraph W d} {lam : ℝ}
    (e : V ≃ W) (hadj : ∀ u v : V, H.adj (e u) (e v) ↔ G.adj u v)
    (hG : IsSpectralExpander G lam) : IsSpectralExpander H lam := by
  refine ⟨hG.1, fun g hg => ?_⟩
  let f : V → ℝ := g ∘ e
  have hf_sum : ∑ v : V, f v = 0 := by
    simpa [f] using (Equiv.sum_comp e g).trans hg
  have hf_norm : normSqR f = normSqR g := by
    simpa [normSqR, innerR, f] using Equiv.sum_comp e (fun w => g w * g w)
  have hadj_eq : ∀ v : V, adjOp H g (e v) = adjOp G f v := by
    intro v
    unfold adjOp
    have hnb : H.neighborFinset (e v) = (G.neighborFinset v).map e.toEmbedding := by
      ext w
      simp only [RegGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        exact (hadj v (e.symm w)).mp (by simpa using hw)
      · rintro ⟨u, hu, rfl⟩
        exact (hadj v u).mpr hu
    rw [hnb, Finset.sum_map]
    rfl
  have hnorm_adj : normSqR (adjOp H g) = normSqR (adjOp G f) := by
    have hcomp := Equiv.sum_comp e (fun w => adjOp H g w * adjOp H g w)
    calc
      normSqR (adjOp H g) = ∑ v : V, adjOp H g (e v) * adjOp H g (e v) := hcomp.symm
      _ = ∑ v : V, adjOp G f v * adjOp G f v := by simp_rw [hadj_eq]
      _ = normSqR (adjOp G f) := rfl
  rw [hnorm_adj, ← hf_norm]
  exact hG.2 f hf_sum

theorem mapEquiv_isSpectralExpander {W : Type*} [Fintype W] [DecidableEq W]
    {G : RegGraph V d} {lam : ℝ} (e : V ≃ W) (hG : IsSpectralExpander G lam) :
    IsSpectralExpander (G.mapEquiv e) lam :=
  isSpectralExpander_of_equiv e (fun u v => by simp [RegGraph.mapEquiv]) hG

/-- Rayleigh-quotient spectral bound for mean-zero functions on a `λ`-spectral expander. -/
theorem rayleigh_le_of_spectralExpander {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) {f : V → ℝ} (hf : ∑ v : V, f v = 0) :
    |innerR f (adjOp G f)| ≤ lam * (d : ℝ) * normSqR f := by
  have hcs := innerR_sq_le f (adjOp G f)
  have hexp := hG.2 f hf
  have hsq : (innerR f (adjOp G f)) ^ 2 ≤ (lam * (d : ℝ) * normSqR f) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hexp (normSqR_nonneg f)
    nlinarith
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hG.1 (Nat.cast_nonneg d)) (normSqR_nonneg f))

/-- Every nonempty `d`-regular spectral expander with `0 < d` and `λ < 1` has at least 3 vertices
(since `K_1` has `d = 0` and `K_2` has second eigenvalue `-1`, forcing `λ ≥ 1`). -/
theorem three_le_card_of_spectralExpander {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (v₀ : V) :
    3 ≤ Fintype.card V := by
  have hnb_pos : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset]
    exact hd
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hnb_pos
  have hadj01 : G.adj v₀ v₁ := (G.mem_neighborFinset).mp hv₁
  have hne : v₀ ≠ v₁ := G.ne_of_adj hadj01
  have hpair_sub : ({v₀, v₁} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have h2 : 2 ≤ Fintype.card V := by
    have hcard := Finset.card_le_card hpair_sub
    rw [Finset.card_pair hne, Finset.card_univ] at hcard
    exact hcard
  by_contra hlt
  have hcard2 : Fintype.card V = 2 := by omega
  have huniv : (Finset.univ : Finset V) = {v₀, v₁} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard2, Finset.card_pair hne]
  have hsub0 : G.neighborFinset v₀ ⊆ {v₁} := by
    intro u hu
    have hmem : u ∈ ({v₀, v₁} : Finset V) := by
      rw [← huniv]
      exact Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl
    · exact absurd ((G.mem_neighborFinset).mp hu) (G.loopless u)
    · rfl
  have hd1 : d = 1 := by
    have hle := Finset.card_le_card hsub0
    rw [G.card_neighborFinset, Finset.card_singleton] at hle
    omega
  have hnb0 : G.neighborFinset v₀ = {v₁} := by
    apply Finset.eq_of_subset_of_card_le hsub0
    rw [G.card_neighborFinset, Finset.card_singleton, hd1]
  have hsub1 : G.neighborFinset v₁ ⊆ {v₀} := by
    intro u hu
    have hmem : u ∈ ({v₀, v₁} : Finset V) := by
      rw [← huniv]
      exact Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl
    · rfl
    · exact absurd ((G.mem_neighborFinset).mp hu) (G.loopless u)
  have hnb1 : G.neighborFinset v₁ = {v₀} := by
    apply Finset.eq_of_subset_of_card_le hsub1
    rw [G.card_neighborFinset, Finset.card_singleton, hd1]
  let f : V → ℝ := fun v => if v = v₀ then 1 else -1
  have hsum : ∑ v : V, f v = 0 := by
    rw [huniv, Finset.sum_pair hne]
    simp [f, hne.symm]
  have hnorm_f : normSqR f = 2 := by
    rw [normSqR_eq_sum_sq, huniv, Finset.sum_pair hne]
    simp [f, hne.symm]
    norm_num
  have hnorm_Af : normSqR (adjOp G f) = 2 := by
    rw [normSqR_eq_sum_sq, huniv, Finset.sum_pair hne]
    simp [adjOp, hnb0, hnb1, f, hne.symm]
    norm_num
  have hbound := hG.2 f hsum
  rw [hnorm_Af, hnorm_f, hd1, Nat.cast_one, mul_one] at hbound
  have hlam2 : lam ^ 2 < 1 := by nlinarith [hG.1]
  nlinarith

end InnerProductAndOperators

/-! ## Part 2: Expander Mixing Lemma & Discrete Cheeger Edge-Expansion Inequality -/

section MixingAndCheeger

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Directed edge count from `S` to `T`: `e(S, T) = ∑_{v ∈ S} |N(v) ∩ T|`. -/
def cutEdges (G : RegGraph V d) (S T : Finset V) : ℕ :=
  ∑ v ∈ S, ((G.neighborFinset v) ∩ T).card

/-- Real indicator function of a vertex subset `S`. -/
def indR (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

theorem sum_indR (S : Finset V) : ∑ v : V, indR S v = (S.card : ℝ) := by
  simp [indR]

theorem normSqR_indR (S : Finset V) : normSqR (indR S) = (S.card : ℝ) := by
  rw [normSqR_eq_sum_sq]
  have h : ∀ v : V, (indR S v) ^ 2 = indR S v := by
    intro v
    by_cases hv : v ∈ S <;> simp [indR, hv]
  simp_rw [h]
  exact sum_indR S

theorem innerR_ind_adjOp_ind (G : RegGraph V d) (S T : Finset V) :
    innerR (indR S) (adjOp G (indR T)) = (cutEdges G S T : ℝ) := by
  unfold innerR adjOp cutEdges indR
  rw [Nat.cast_sum]
  have hfilter :
      (∑ v : V, (if v ∈ S then (1 : ℝ) else 0) * ∑ u ∈ G.neighborFinset v, if u ∈ T then 1 else 0) =
        ∑ v ∈ S, ∑ u ∈ G.neighborFinset v, if u ∈ T then (1 : ℝ) else 0 := by
    calc
      (∑ v : V, (if v ∈ S then (1 : ℝ) else 0) * ∑ u ∈ G.neighborFinset v, if u ∈ T then 1 else 0)
          = ∑ v : V, if v ∈ S then ∑ u ∈ G.neighborFinset v, if u ∈ T then (1 : ℝ) else 0 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ S <;> simp [hv]
      _ = ∑ v ∈ S, ∑ u ∈ G.neighborFinset v, if u ∈ T then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp
  rw [hfilter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1

theorem cutEdges_symm (G : RegGraph V d) (S T : Finset V) :
    cutEdges G S T = cutEdges G T S := by
  have h : (cutEdges G S T : ℝ) = (cutEdges G T S : ℝ) := by
    rw [← innerR_ind_adjOp_ind, adjOp_symm, innerR_comm, innerR_ind_adjOp_ind]
  exact_mod_cast h

theorem cutEdges_add_compl (G : RegGraph V d) (S : Finset V) :
    cutEdges G S S + cutEdges G S Sᶜ = d * S.card := by
  unfold cutEdges
  rw [← Finset.sum_add_distrib]
  have hstep : ∀ v ∈ S,
      (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ Sᶜ).card = d := by
    intro v _
    have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Sᶜ) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu2).2) (Finset.mem_inter.mp hu1).2
    have hunion : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ Sᶜ) = G.neighborFinset v := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset]
  rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem meanZero_ind_sum (S : Finset V) (hN : 0 < Fintype.card V) :
    ∑ v : V, (indR S v - (S.card : ℝ) / (Fintype.card V : ℝ)) = 0 := by
  have hN' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [Finset.sum_sub_distrib, sum_indR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN']
  ring

private theorem meanZero_ind_normSqR (S : Finset V) (hN : 0 < Fintype.card V) :
    normSqR (fun v => indR S v - (S.card : ℝ) / (Fintype.card V : ℝ)) =
      (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ) := by
  have hN' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [normSqR_sub, normSqR_indR]
  have hinner :
      innerR (indR S) (fun _ => (S.card : ℝ) / (Fintype.card V : ℝ)) =
        (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
    unfold innerR
    rw [← Finset.sum_mul, sum_indR]
    ring
  have hconst :
      normSqR (fun _ : V => (S.card : ℝ) / (Fintype.card V : ℝ)) =
        (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
    rw [normSqR_eq_sum_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN']
  rw [hinner, hconst]
  field_simp [hN']
  ring

private theorem cutEdges_centered_eq (G : RegGraph V d) (S T : Finset V)
    (hN : 0 < Fintype.card V) :
    (cutEdges G S T : ℝ) -
        (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ) =
      innerR (fun v => indR S v - (S.card : ℝ) / (Fintype.card V : ℝ))
        (adjOp G (fun v => indR T v - (T.card : ℝ) / (Fintype.card V : ℝ))) := by
  have hN' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  set α : ℝ := (S.card : ℝ) / (Fintype.card V : ℝ)
  set β : ℝ := (T.card : ℝ) / (Fintype.card V : ℝ)
  set fS : V → ℝ := fun v => indR S v - α
  set fT : V → ℝ := fun v => indR T v - β
  have hfS : ∑ v : V, fS v = 0 := meanZero_ind_sum S hN
  have hfT : ∑ v : V, fT v = 0 := meanZero_ind_sum T hN
  have hdecomp :
      innerR (indR S) (adjOp G (indR T)) =
        innerR fS (adjOp G fT) +
          (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ) := by
    have h1 : indR S = fun v => fS v + α := by
      funext v; dsimp [fS]; ring
    have h2 : indR T = fun v => fT v + β := by
      funext v; dsimp [fT]; ring
    rw [h1, h2, adjOp_add, adjOp_const, innerR_add_left, innerR_add_right, innerR_add_right]
    have h01 : innerR fS (fun _ => (d : ℝ) * β) = 0 := by
      unfold innerR
      rw [← Finset.sum_mul, hfS, zero_mul]
    have h02 : innerR (fun _ => α) (adjOp G fT) = 0 := by
      rw [adjOp_symm, adjOp_const]
      unfold innerR
      rw [← Finset.mul_sum, hfT, mul_zero]
    have h11 :
        innerR (fun _ : V => α) (fun _ : V => (d : ℝ) * β) =
          (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ) := by
      unfold innerR
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [α, β]
      have hrearr :
          (Fintype.card V : ℝ) *
              ((S.card : ℝ) / (Fintype.card V : ℝ) *
                ((d : ℝ) * ((T.card : ℝ) / (Fintype.card V : ℝ)))) =
            ((Fintype.card V : ℝ) * ((S.card : ℝ) / (Fintype.card V : ℝ))) *
              ((d : ℝ) / (Fintype.card V : ℝ) * (T.card : ℝ)) := by ring
      rw [hrearr, mul_div_cancel₀ _ hN']
      ring
    rw [h01, h02, h11]
    ring
  rw [← innerR_ind_adjOp_ind, hdecomp]
  ring

/-- Sharp Expander Mixing Lemma retaining the `(1 - |S|/N)(1 - |T|/N)` variance factors. -/
theorem expander_mixing_lemma_sharp {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hN : 0 < Fintype.card V) (S T : Finset V) :
    |(cutEdges G S T : ℝ) -
        (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam * (d : ℝ) *
        Real.sqrt
          (((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ)) *
            ((T.card : ℝ) * ((Fintype.card V : ℝ) - (T.card : ℝ)) / (Fintype.card V : ℝ))) := by
  set fS : V → ℝ := fun v => indR S v - (S.card : ℝ) / (Fintype.card V : ℝ)
  set fT : V → ℝ := fun v => indR T v - (T.card : ℝ) / (Fintype.card V : ℝ)
  rw [cutEdges_centered_eq G S T hN]
  have hfT_sum : ∑ v : V, fT v = 0 := meanZero_ind_sum T hN
  have hcs := abs_innerR_le fS (adjOp G fT)
  have hexp := hG.2 fT hfT_sum
  have hmul :
      normSqR fS * normSqR (adjOp G fT) ≤
        (lam * (d : ℝ)) ^ 2 * (normSqR fS * normSqR fT) := by
    have := mul_le_mul_of_nonneg_left hexp (normSqR_nonneg fS)
    linarith
  have hsqrt :
      Real.sqrt (normSqR fS * normSqR (adjOp G fT)) ≤
        lam * (d : ℝ) * Real.sqrt (normSqR fS * normSqR fT) := by
    calc
      Real.sqrt (normSqR fS * normSqR (adjOp G fT))
          ≤ Real.sqrt ((lam * (d : ℝ)) ^ 2 * (normSqR fS * normSqR fT)) :=
        Real.sqrt_le_sqrt hmul
      _ = Real.sqrt ((lam * (d : ℝ)) ^ 2) * Real.sqrt (normSqR fS * normSqR fT) :=
        Real.sqrt_mul (sq_nonneg _) _
      _ = lam * (d : ℝ) * Real.sqrt (normSqR fS * normSqR fT) := by
        rw [Real.sqrt_sq (mul_nonneg hG.1 (Nat.cast_nonneg d))]
  have hfinal := hcs.trans hsqrt
  rw [meanZero_ind_normSqR S hN, meanZero_ind_normSqR T hN] at hfinal
  exact hfinal

/-- **Expander Mixing Lemma:** for any `(V, d, λ)`-spectral expander and any `S, T ⊆ V`,
`|e(S, T) - (d / N) |S| |T|| ≤ λ · d · √(|S| |T|)`. -/
theorem expander_mixing_lemma {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hN : 0 < Fintype.card V) (S T : Finset V) :
    |(cutEdges G S T : ℝ) -
        (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam * (d : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  have hsharp := expander_mixing_lemma_sharp hG hN S T
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
  have hbound : ∀ A : Finset V,
      (A.card : ℝ) * ((Fintype.card V : ℝ) - (A.card : ℝ)) / (Fintype.card V : ℝ) ≤
        (A.card : ℝ) := by
    intro A
    rw [div_le_iff₀ hNpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  have hnn : ∀ A : Finset V,
      0 ≤ (A.card : ℝ) * ((Fintype.card V : ℝ) - (A.card : ℝ)) / (Fintype.card V : ℝ) := by
    intro A
    have hle : (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ A
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)) hNpos.le
  have hprod :
      ((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ)) *
          ((T.card : ℝ) * ((Fintype.card V : ℝ) - (T.card : ℝ)) / (Fintype.card V : ℝ)) ≤
        (S.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul (hbound S) (hbound T) (hnn T) (Nat.cast_nonneg _)
  exact hsharp.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod)
      (mul_nonneg hG.1 (Nat.cast_nonneg d)))

/-- Sharp discrete Cheeger / quadratic edge-expansion inequality:
`e(S, Sᶜ) ≥ (1 - λ) · d · |S| · (N - |S|) / N`. -/
theorem cheeger_edge_expansion_sharp {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hN : 0 < Fintype.card V) (S : Finset V) :
    (1 - lam) * (d : ℝ) * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
        (Fintype.card V : ℝ) ≤
      (cutEdges G S Sᶜ : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hcast : ((Fintype.card V - S.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) :=
    Nat.cast_sub hle
  rw [hcast]
  have hsum : (cutEdges G S S : ℝ) + (cutEdges G S Sᶜ : ℝ) = (d : ℝ) * (S.card : ℝ) := by
    exact_mod_cast cutEdges_add_compl G S
  set fS : V → ℝ := fun v => indR S v - (S.card : ℝ) / (Fintype.card V : ℝ)
  have hcent := cutEdges_centered_eq G S S hN
  have hray := rayleigh_le_of_spectralExpander hG (meanZero_ind_sum S hN)
  have hupper : innerR fS (adjOp G fS) ≤ lam * (d : ℝ) * normSqR fS :=
    (le_abs_self _).trans hray
  rw [meanZero_ind_normSqR S hN] at hupper
  have hSS :
      (cutEdges G S S : ℝ) ≤
        (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (S.card : ℝ) +
          lam * (d : ℝ) *
            ((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ)) := by
    linarith
  have hident :
      (d : ℝ) * (S.card : ℝ) -
          ((d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (S.card : ℝ) +
            lam * (d : ℝ) *
              ((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ))) =
        (1 - lam) * (d : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) /
          (Fintype.card V : ℝ) := by
    field_simp [hNpos.ne']
    ring
  linarith

/-- Classic discrete Cheeger lower bound: for every `S ⊆ V` with `2 |S| ≤ |V|`,
`e(S, Sᶜ) ≥ ((1 - λ) d / 2) |S|`. -/
theorem cheeger_edge_expansion_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hN : 0 < Fintype.card V) (S : Finset V)
    (hS : 2 * S.card ≤ Fintype.card V) :
    ((1 - lam) * (d : ℝ) / 2) * (S.card : ℝ) ≤ (cutEdges G S Sᶜ : ℝ) := by
  by_cases hlam : lam ≤ 1
  · have hsharp := cheeger_edge_expansion_sharp hG hN S
    have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hcast : ((Fintype.card V - S.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) :=
      Nat.cast_sub hle
    have hhalf : (Fintype.card V : ℝ) ≤ 2 * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
      have : (2 : ℝ) * (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hS
      linarith
    have hcoeff : 0 ≤ (1 - lam) * (d : ℝ) * (S.card : ℝ) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hstep :
        ((1 - lam) * (d : ℝ) / 2) * (S.card : ℝ) ≤
          (1 - lam) * (d : ℝ) * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
            (Fintype.card V : ℝ) := by
      rw [hcast, le_div_iff₀ hNpos]
      nlinarith
    exact hstep.trans hsharp
  · have hneg : ((1 - lam) * (d : ℝ) / 2) * (S.card : ℝ) ≤ 0 := by
      have h1 : 1 - lam ≤ 0 := by linarith
      have h2 : 0 ≤ (d : ℝ) * (S.card : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    exact hneg.trans (Nat.cast_nonneg _)

/-- Balanced-cut edge expansion: if `N / 3 ≤ |S| ≤ 2 N / 3`, then
`e(S, Sᶜ) ≥ (2 (1 - λ) d / 9) N`. -/
theorem cheeger_balanced_cut {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hN : 0 < Fintype.card V) (S : Finset V)
    (hlo : Fintype.card V ≤ 3 * S.card) (hhi : 3 * S.card ≤ 2 * Fintype.card V) :
    (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ) ≤ (cutEdges G S Sᶜ : ℝ) := by
  by_cases hlam : lam ≤ 1
  · have hsharp := cheeger_edge_expansion_sharp hG hN S
    have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hcast : ((Fintype.card V - S.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) :=
      Nat.cast_sub hle
    have hlo' : (Fintype.card V : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hlo
    have hhi' : 3 * (S.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast hhi
    have hquad :
        2 * (Fintype.card V : ℝ) ^ 2 ≤
          9 * ((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ))) := by
      have hprod : 0 ≤ (3 * (S.card : ℝ) - (Fintype.card V : ℝ)) *
          (2 * (Fintype.card V : ℝ) - 3 * (S.card : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hcoeff : 0 ≤ (1 - lam) * (d : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hlam) (Nat.cast_nonneg _)
    have hstep :
        (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ) ≤
          (1 - lam) * (d : ℝ) * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
            (Fintype.card V : ℝ) := by
      rw [hcast, le_div_iff₀ hNpos]
      have hmul := mul_le_mul_of_nonneg_left hquad hcoeff
      linarith
    exact hstep.trans hsharp
  · have hneg : (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ) ≤ 0 := by
      have h1 : 1 - lam ≤ 0 := by linarith
      have h2 : 0 ≤ (d : ℝ) * (Fintype.card V : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    exact hneg.trans (Nat.cast_nonneg _)

/-- Every spectral expander with `0 < d` and `λ < 1` is connected: every nontrivial cut has
strictly positive edge boundary. -/
theorem cutEdges_pos_of_spectralExpander {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1)
    {S : Finset V} (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    0 < cutEdges G S Sᶜ := by
  have hSpos : 0 < S.card := Finset.card_pos.mpr hne
  have hSlt : S.card < Fintype.card V := by
    have hle := Finset.card_le_univ S
    exact lt_of_le_of_ne hle fun heq => hproper (Finset.eq_univ_of_card S heq)
  have hNpos : 0 < Fintype.card V := lt_trans hSpos hSlt
  have hsharp := cheeger_edge_expansion_sharp hG hNpos S
  have hposR :
      0 < (1 - lam) * (d : ℝ) * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
        (Fintype.card V : ℝ) := by
    have h1 : 0 < 1 - lam := sub_pos.mpr hlam
    have h2 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h3 : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
    have h4 : (0 : ℝ) < ((Fintype.card V - S.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h5 : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hNpos
    positivity
  have hcutR : (0 : ℝ) < (cutEdges G S Sᶜ : ℝ) := lt_of_lt_of_le hposR hsharp
  exact_mod_cast hcutR

end MixingAndCheeger

/-! ## Part 3: Explicit Spectral Expanders — Paley Graphs over `ZMod q` (`q ≡ 1 (mod 4)` prime) -/

section PaleyExpanders

/-- Paley adjacency on `ZMod q`: `u ~ v` iff `u - v` is a nonzero quadratic residue mod `q`. -/
def paleyAdj (q : ℕ) [Fact q.Prime] (u v : ZMod q) : Prop :=
  quadraticChar (ZMod q) (u - v) = 1

instance paleyAdj_decidable (q : ℕ) [Fact q.Prime] : DecidableRel (paleyAdj q) :=
  fun u v => inferInstanceAs (Decidable (quadraticChar (ZMod q) (u - v) = 1))

theorem paleyAdj_iff_isSquare {q : ℕ} [Fact q.Prime] (u v : ZMod q) :
    paleyAdj q u v ↔ u ≠ v ∧ IsSquare (u - v) := by
  unfold paleyAdj
  by_cases huv : u = v
  · subst huv
    simp
  · have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    rw [quadraticChar_one_iff_isSquare hne]
    simp [huv]

private theorem prime_ge_five_of_mod_four_eq_one {q : ℕ} [hq : Fact q.Prime]
    (hq4 : q % 4 = 1) : 5 ≤ q := by
  have h2 : 2 ≤ q := hq.out.two_le
  have hne2 : q ≠ 2 := by omega
  have hne3 : q ≠ 3 := by omega
  have hne4 : q ≠ 4 := by omega
  omega

private theorem ringChar_zmod_ne_two {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n q]
  omega

private theorem quadraticChar_neg_one_eq_one {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    quadraticChar (ZMod q) (-1) = 1 := by
  have hne : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [quadraticChar_one_iff_isSquare hne, FiniteField.isSquare_neg_one_iff, ZMod.card]
  omega

private theorem quadraticChar_neg_eq {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1) (a : ZMod q) :
    quadraticChar (ZMod q) (-a) = quadraticChar (ZMod q) a := by
  rw [show -a = (-1 : ZMod q) * a by ring, map_mul, quadraticChar_neg_one_eq_one hq4, one_mul]

private theorem quadraticChar_sub_symm {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (u v : ZMod q) :
    quadraticChar (ZMod q) (u - v) = quadraticChar (ZMod q) (v - u) := by
  rw [show u - v = -(v - u) by ring, quadraticChar_neg_eq hq4]

/-- Elementary character-shift sum over `ZMod q`: for every `c ≠ 0`,
`∑_{x : ZMod q} χ(x) χ(x + c) = -1`. -/
theorem quadraticChar_shift_sum {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {c : ZMod q} (hc : c ≠ 0) :
    ∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + c) = -1 := by
  have hchar : ringChar (ZMod q) ≠ 2 := ringChar_zmod_ne_two hq4
  have hsplit :
      (∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + c)) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod q),
          quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), quadraticChar_zero,
      zero_mul, zero_add]
  rw [hsplit]
  have hrew :
      ∀ x ∈ Finset.univ.erase (0 : ZMod q),
        quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + c) =
          quadraticChar (ZMod q) (1 + c * x⁻¹) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hinv_eq : quadraticChar (ZMod q) x⁻¹ = quadraticChar (ZMod q) x := by
      have hmul : quadraticChar (ZMod q) x * quadraticChar (ZMod q) x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      rcases quadraticChar_dichotomy hx0 with h | h <;>
        · rw [h] at hmul ⊢
          linarith
    rw [← hinv_eq, ← map_mul]
    congr 1
    field_simp [hx0]
  rw [Finset.sum_congr rfl hrew]
  have hbij :
      ∑ x ∈ Finset.univ.erase (0 : ZMod q), quadraticChar (ZMod q) (1 + c * x⁻¹) =
        ∑ y ∈ Finset.univ.erase (1 : ZMod q), quadraticChar (ZMod q) y := by
    refine Finset.sum_bij (fun x _ => 1 + c * x⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hcx : c * x⁻¹ = 0 := by linear_combination heq
      exact mul_ne_zero hc (inv_ne_zero hx0) hcx
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁0 : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
      have hx₂0 : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
      have hcx : c * x₁⁻¹ = c * x₂⁻¹ := by linear_combination heq
      have hinv : x₁⁻¹ = x₂⁻¹ := mul_left_cancel₀ hc hcx
      exact inv_injective hinv
    · intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      refine ⟨c * (y - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hc (inv_ne_zero hy1'),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hc, hy1']
      ring
  rw [hbij]
  have htot := quadraticChar_sum_zero (F := ZMod q) hchar
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod q)), map_one] at htot
  linarith

/-- Explicit Paley graph on `ZMod q` for any prime `q ≡ 1 (mod 4)`, with exact degree `(q - 1) / 2`. -/
def paleyGraph (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    RegGraph (ZMod q) ((q - 1) / 2) where
  adj := paleyAdj q
  decAdj := paleyAdj_decidable q
  symm h := by
    unfold paleyAdj at h ⊢
    rwa [quadraticChar_sub_symm hq4]
  loopless v h := by
    unfold paleyAdj at h
    simp at h
  reg v := by
    have hchar : ringChar (ZMod q) ≠ 2 := ringChar_zmod_ne_two hq4
    have hsum_char : ∑ u : ZMod q, quadraticChar (ZMod q) (v - u) = 0 := by
      have hcomp := Equiv.sum_comp (Equiv.subLeft v) (fun x : ZMod q => quadraticChar (ZMod q) x)
      simpa [Equiv.subLeft_apply] using hcomp.trans (quadraticChar_sum_zero (F := ZMod q) hchar)
    have hsum_one_plus :
        ∑ u : ZMod q, (1 + quadraticChar (ZMod q) (v - u)) = (q : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, hsum_char, add_zero]
    have hterm :
        ∀ u : ZMod q,
          (1 + quadraticChar (ZMod q) (v - u) : ℤ) =
            (if u = v then 1 else 0) + (if paleyAdj q v u then 2 else 0) := by
      intro u
      by_cases huv : u = v
      · subst huv
        simp [paleyAdj]
      · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
        rcases quadraticChar_dichotomy hne with h1 | hm1
        · simp [paleyAdj, huv, h1]
        · simp [paleyAdj, huv, hm1]
    have hsum_deg :
        ∑ u : ZMod q, (1 + quadraticChar (ZMod q) (v - u)) =
          1 + 2 * ((Finset.univ.filter (paleyAdj q v)).card : ℤ) := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ u : ZMod q, if u = v then (1 : ℤ) else 0) = 1 := by simp
      have h2 :
          (∑ u : ZMod q, if paleyAdj q v u then (2 : ℤ) else 0) =
            2 * ((Finset.univ.filter (paleyAdj q v)).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, h2]
    rw [hsum_deg] at hsum_one_plus
    have hnat : 1 + 2 * (Finset.univ.filter (paleyAdj q v)).card = q := by
      exact_mod_cast hsum_one_plus
    omega

/-- Character convolution operator `(T f)(v) = ∑_u χ(v - u) f(u)` on `ZMod q → ℝ`. -/
private def paleyCharOp (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ) (v : ZMod q) : ℝ :=
  ∑ u : ZMod q, (quadraticChar (ZMod q) (v - u) : ℝ) * f u

private theorem paley_two_adjOp_add_eq {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {f : ZMod q → ℝ} (hf : ∑ u : ZMod q, f u = 0) (v : ZMod q) :
    2 * adjOp (paleyGraph q hq4) f v + f v = paleyCharOp q f v := by
  have hterm :
      ∀ u : ZMod q,
        2 * (if paleyAdj q v u then f u else 0) =
          (1 + (quadraticChar (ZMod q) (v - u) : ℝ) - (if u = v then (1 : ℝ) else 0)) * f u := by
    intro u
    by_cases huv : u = v
    · subst huv
      simp [paleyAdj]
    · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      rcases quadraticChar_dichotomy hne with h1 | hm1
      · simp only [paleyAdj, huv, h1, ↓reduceIte, Int.cast_one, sub_zero]; ring
      · simp [paleyAdj, huv, hm1]
  have hadj :
      2 * adjOp (paleyGraph q hq4) f v =
        ∑ u : ZMod q, 2 * (if paleyAdj q v u then f u else 0) := by
    unfold adjOp RegGraph.neighborFinset
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change 2 * (if paleyAdj q v u then f u else 0) = _
    rfl
  rw [hadj]
  simp_rw [hterm]
  have hsplit :
      (∑ u : ZMod q,
        (1 + (quadraticChar (ZMod q) (v - u) : ℝ) - (if u = v then (1 : ℝ) else 0)) * f u) =
      (∑ u : ZMod q, f u) +
        (∑ u : ZMod q, (quadraticChar (ZMod q) (v - u) : ℝ) * f u) -
        (∑ u : ZMod q, if u = v then f u else 0) := by
    have hpt :
        ∀ u : ZMod q,
          (1 + (quadraticChar (ZMod q) (v - u) : ℝ) - (if u = v then (1 : ℝ) else 0)) * f u =
            f u + (quadraticChar (ZMod q) (v - u) : ℝ) * f u - (if u = v then f u else 0) := by
      intro u
      by_cases huv : u = v
      · simp [huv]
      · simp [huv]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, hf, zero_add]
  have hdirac : (∑ u : ZMod q, if u = v then f u else 0) = f v := by simp
  rw [hdirac]
  unfold paleyCharOp
  ring

private theorem paleyCharOp_symm {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (f g : ZMod q → ℝ) :
    innerR f (paleyCharOp q g) = innerR (paleyCharOp q f) g := by
  unfold innerR paleyCharOp
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [quadraticChar_sub_symm hq4 v u]
  ring

private theorem paleyCharOp_sq {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {f : ZMod q → ℝ} (hf : ∑ u : ZMod q, f u = 0) (v : ZMod q) :
    paleyCharOp q (paleyCharOp q f) v = (q : ℝ) * f v := by
  unfold paleyCharOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      ∀ u : ZMod q,
        (∑ w : ZMod q,
            (quadraticChar (ZMod q) (v - w) : ℝ) *
              ((quadraticChar (ZMod q) (w - u) : ℝ) * f u)) =
          ((if u = v then (q : ℝ) else 0) - 1) * f u := by
    intro u
    have hpull :
        (∑ w : ZMod q,
            (quadraticChar (ZMod q) (v - w) : ℝ) *
              ((quadraticChar (ZMod q) (w - u) : ℝ) * f u)) =
          (∑ w : ZMod q,
            (quadraticChar (ZMod q) (v - w) : ℝ) * (quadraticChar (ZMod q) (w - u) : ℝ)) * f u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hpull]
    congr 1
    have hshift :
        (∑ w : ZMod q,
            (quadraticChar (ZMod q) (v - w) : ℝ) * (quadraticChar (ZMod q) (w - u) : ℝ)) =
          ((∑ x : ZMod q,
              quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x + (v - u)) : ℤ) : ℝ) := by
      push_cast
      have hsym :
          ∀ w : ZMod q,
            (quadraticChar (ZMod q) (v - w) : ℝ) * (quadraticChar (ZMod q) (w - u) : ℝ) =
              (quadraticChar (ZMod q) (w - v) : ℝ) *
                (quadraticChar (ZMod q) ((w - v) + (v - u)) : ℝ) := by
        intro w
        rw [quadraticChar_sub_symm hq4 v w, show (w - v) + (v - u) = w - u by ring]
      simp_rw [hsym]
      exact Equiv.sum_comp (Equiv.subRight v)
        (fun x : ZMod q => (quadraticChar (ZMod q) x : ℝ) *
          (quadraticChar (ZMod q) (x + (v - u)) : ℝ))
    rw [hshift]
    by_cases huv : u = v
    · subst huv
      simp only [sub_self, add_zero, ↓reduceIte]
      have hsq :
          (∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) x) = (q : ℤ) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), quadraticChar_zero,
          mul_zero, zero_add]
        have hone :
            ∀ x ∈ Finset.univ.erase (0 : ZMod q),
              quadraticChar (ZMod q) x * quadraticChar (ZMod q) x = 1 := by
          intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          rw [← sq]
          exact quadraticChar_sq_one hx0
        rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        have hqpos : 1 ≤ q := hq.out.one_le
        omega
      rw [hsq]
      push_cast
      ring
    · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      rw [quadraticChar_shift_sum hq4 hne]
      simp [huv]
  simp_rw [hinner]
  have hpt :
      ∀ u : ZMod q, ((if u = v then (q : ℝ) else 0) - 1) * f u =
        (if u = v then (q : ℝ) * f u else 0) - f u := by
    intro u
    by_cases huv : u = v
    · simp [huv]; ring
    · simp [huv]
  simp_rw [hpt, Finset.sum_sub_distrib, hf, sub_zero]
  simp

/-- Strongly-regular operator equation of the Paley graph on the mean-zero subspace:
`A² f + A f = ((q - 1) / 4) f`. -/
theorem paley_adj_sq_eq {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {f : ZMod q → ℝ} (hf : ∑ u : ZMod q, f u = 0) (v : ZMod q) :
    adjOp (paleyGraph q hq4) (adjOp (paleyGraph q hq4) f) v + adjOp (paleyGraph q hq4) f v =
      (((q : ℝ) - 1) / 4) * f v := by
  have hAf_sum : ∑ u : ZMod q, adjOp (paleyGraph q hq4) f u = 0 := by
    rw [sum_adjOp, hf, mul_zero]
  have hTf : paleyCharOp q f = fun u => 2 * adjOp (paleyGraph q hq4) f u + f u := by
    funext u
    exact (paley_two_adjOp_add_eq hq4 hf u).symm
  have hTTf : paleyCharOp q (paleyCharOp q f) v = (q : ℝ) * f v := paleyCharOp_sq hq4 hf v
  have hlin :
      paleyCharOp q (fun u => 2 * adjOp (paleyGraph q hq4) f u + f u) v =
        2 * paleyCharOp q (adjOp (paleyGraph q hq4) f) v + paleyCharOp q f v := by
    unfold paleyCharOp
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hTf, hlin, ← paley_two_adjOp_add_eq hq4 hAf_sum v, ← paley_two_adjOp_add_eq hq4 hf v] at hTTf
  linarith

/-- Sharp `L²` contraction of the Paley adjacency operator on mean-zero vectors:
`‖A f‖₂² ≤ ((√q + 1) / 2)² ‖f‖₂²`. -/
theorem paley_adjOp_normSqR_le {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {f : ZMod q → ℝ} (hf : ∑ u : ZMod q, f u = 0) :
    normSqR (adjOp (paleyGraph q hq4) f) ≤ ((Real.sqrt (q : ℝ) + 1) / 2) ^ 2 * normSqR f := by
  have hT_norm : normSqR (paleyCharOp q f) = (q : ℝ) * normSqR f := by
    unfold normSqR
    rw [paleyCharOp_symm hq4]
    unfold innerR
    have hsq : ∀ v : ZMod q, paleyCharOp q (paleyCharOp q f) v = (q : ℝ) * f v :=
      paleyCharOp_sq hq4 hf
    simp_rw [hsq, mul_assoc]
    rw [← Finset.mul_sum]
  have h2A : (fun v => 2 * adjOp (paleyGraph q hq4) f v) = fun v => paleyCharOp q f v - f v := by
    funext v
    have h := paley_two_adjOp_add_eq hq4 hf v
    linarith
  have hnorm4 :
      4 * normSqR (adjOp (paleyGraph q hq4) f) =
        normSqR (paleyCharOp q f) - 2 * innerR (paleyCharOp q f) f + normSqR f := by
    have h1 := normSqR_smul 2 (adjOp (paleyGraph q hq4) f)
    rw [h2A, normSqR_sub] at h1
    linarith
  have hcs := abs_innerR_le_mul_sqrt (paleyCharOp q f) f
  have hneg_inner : -innerR (paleyCharOp q f) f ≤ Real.sqrt (q : ℝ) * normSqR f := by
    have h1 : -innerR (paleyCharOp q f) f ≤ |innerR (paleyCharOp q f) f| := neg_le_abs _
    have h2 :
        Real.sqrt (normSqR (paleyCharOp q f)) * Real.sqrt (normSqR f) =
          Real.sqrt (q : ℝ) * normSqR f := by
      rw [hT_norm, Real.sqrt_mul (Nat.cast_nonneg q), mul_assoc,
        Real.mul_self_sqrt (normSqR_nonneg f)]
    linarith
  have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hgoal :
      ((Real.sqrt (q : ℝ) + 1) / 2) ^ 2 * normSqR f =
        ((q : ℝ) + 2 * Real.sqrt (q : ℝ) + 1) / 4 * normSqR f := by
    have h1 :
        ((Real.sqrt (q : ℝ) + 1) / 2) ^ 2 =
          (Real.sqrt (q : ℝ) ^ 2 + 2 * Real.sqrt (q : ℝ) + 1) / 4 := by ring
    rw [h1, hsq]
  rw [hgoal]
  linarith

/-- Spectral expansion parameter `λ(q) = (√q + 1) / (q - 1)` of the Paley graph on `ZMod q`. -/
noncomputable def paleyLambda (q : ℕ) : ℝ :=
  (Real.sqrt (q : ℝ) + 1) / ((q : ℝ) - 1)

theorem paleyLambda_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ paleyLambda q := by
  unfold paleyLambda
  have hden : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  exact div_nonneg (by positivity) hden.le

theorem paleyLambda_lt_one {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    paleyLambda q < 1 := by
  have hq5 : 5 ≤ q := prime_ge_five_of_mod_four_eq_one hq4
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  unfold paleyLambda
  rw [div_lt_one (by linarith)]
  have hsq : Real.sqrt (q : ℝ) < (q : ℝ) - 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

/-- Asymptotic `O(1 / √q)` spectral decay of Paley expanders: `λ(q) < 2 / √q`. -/
theorem paleyLambda_lt_two_div_sqrt {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    paleyLambda q < 2 / Real.sqrt (q : ℝ) := by
  have hq5 : 5 ≤ q := prime_ge_five_of_mod_four_eq_one hq4
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  unfold paleyLambda
  rw [div_lt_div_iff₀ (by linarith) hsqrt_pos]
  have hsq : Real.sqrt (q : ℝ) < (q : ℝ) - 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hsq_eq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  nlinarith

/-- **Explicit Spectral Expanders:** for every prime `q ≡ 1 (mod 4)`, `paleyGraph q hq4` is a
`((q - 1) / 2)`-regular spectral expander with `λ = (√q + 1) / (q - 1) < 1`. -/
theorem paleyGraph_isSpectralExpander (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    IsSpectralExpander (paleyGraph q hq4) (paleyLambda q) := by
  have hq5 : 5 ≤ q := prime_ge_five_of_mod_four_eq_one hq4
  refine ⟨paleyLambda_nonneg (by omega), fun f hf => ?_⟩
  have hq1_ne : ((q : ℝ) - 1) ≠ 0 := by
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    linarith
  have hd_cast : (((q - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
    have h2 : 2 * ((q - 1) / 2) = q - 1 := by omega
    have h2R : (2 : ℝ) * (((q - 1) / 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have hcast : ((2 * ((q - 1) / 2) : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hcast
      exact hcast
    linarith
  have hprod : paleyLambda q * (((q - 1) / 2 : ℕ) : ℝ) = (Real.sqrt (q : ℝ) + 1) / 2 := by
    rw [hd_cast, paleyLambda]
    field_simp [hq1_ne]
  rw [hprod]
  exact paley_adjOp_normSqR_le hq4 hf

/-! ### Concrete verified Paley expander instantiations (`q = 5, 13, 17, 29`) -/

theorem fact_prime_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
theorem fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
theorem fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
theorem fact_prime_29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩

theorem paley5_isSpectralExpander :
    IsSpectralExpander (@paleyGraph 5 fact_prime_5 (by decide)) (paleyLambda 5) ∧
      paleyLambda 5 < 1 :=
  ⟨@paleyGraph_isSpectralExpander 5 fact_prime_5 (by decide),
   @paleyLambda_lt_one 5 fact_prime_5 (by decide)⟩

theorem paley13_isSpectralExpander :
    IsSpectralExpander (@paleyGraph 13 fact_prime_13 (by decide)) (paleyLambda 13) ∧
      paleyLambda 13 < 1 :=
  ⟨@paleyGraph_isSpectralExpander 13 fact_prime_13 (by decide),
   @paleyLambda_lt_one 13 fact_prime_13 (by decide)⟩

theorem paley17_isSpectralExpander :
    IsSpectralExpander (@paleyGraph 17 fact_prime_17 (by decide)) (paleyLambda 17) ∧
      paleyLambda 17 < 1 :=
  ⟨@paleyGraph_isSpectralExpander 17 fact_prime_17 (by decide),
   @paleyLambda_lt_one 17 fact_prime_17 (by decide)⟩

theorem paley29_isSpectralExpander :
    IsSpectralExpander (@paleyGraph 29 fact_prime_29 (by decide)) (paleyLambda 29) ∧
      paleyLambda 29 < 1 :=
  ⟨@paleyGraph_isSpectralExpander 29 fact_prime_29 (by decide),
   @paleyLambda_lt_one 29 fact_prime_29 (by decide)⟩

end PaleyExpanders

/-! ## Part 4: Rapid Random-Walk Mixing (`λ^t`) & `secp256k1` Cayley Instantiations -/

section RandomWalkMixing

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `t`-step random-walk distribution `P^t f`. -/
noncomputable def walkPow (G : RegGraph V d) (t : ℕ) (f : V → ℝ) : V → ℝ :=
  (walkOp G)^[t] f

/-- Uniform probability distribution `u(v) = 1 / |V|` on `V`. -/
noncomputable def unifDist (V : Type*) [Fintype V] : V → ℝ :=
  fun _ => (1 : ℝ) / (Fintype.card V : ℝ)

theorem walkOp_unifDist (G : RegGraph V d) (hd : 0 < d) :
    walkOp G (unifDist V) = unifDist V :=
  walkOp_const G hd _

/-- Total Variation distance `TV(p, q) = (1/2) ∑_v |p(v) - q(v)|`. -/
noncomputable def tvDist (p q : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, |p v - q v|

/-- Point-mass (Dirac) distribution supported at `v₀ : V`. -/
def pointMass (v₀ : V) : V → ℝ :=
  fun v => if v = v₀ then 1 else 0

theorem sum_pointMass (v₀ : V) : ∑ v : V, pointMass v₀ v = 1 := by
  simp [pointMass]

theorem walkOp_normSqR_le {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) {f : V → ℝ} (hf : ∑ v : V, f v = 0) :
    normSqR (walkOp G f) ≤ lam ^ 2 * normSqR f := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hscale : normSqR (walkOp G f) = (1 / (d : ℝ)) ^ 2 * normSqR (adjOp G f) :=
    normSqR_smul (1 / (d : ℝ)) (adjOp G f)
  rw [hscale]
  have hexp := hG.2 f hf
  calc
    (1 / (d : ℝ)) ^ 2 * normSqR (adjOp G f)
        ≤ (1 / (d : ℝ)) ^ 2 * ((lam * (d : ℝ)) ^ 2 * normSqR f) :=
      mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    _ = lam ^ 2 * normSqR f := by
      field_simp [hd']

theorem walkPow_sum_zero (G : RegGraph V d) (hd : 0 < d) (t : ℕ) {f : V → ℝ}
    (hf : ∑ v : V, f v = 0) : ∑ v : V, walkPow G t f v = 0 := by
  induction t with
  | zero => exact hf
  | succ t ih =>
    simpa [walkPow, Function.iterate_succ_apply'] using (sum_walkOp G hd (walkPow G t f)).trans ih

theorem walkPow_normSqR_le {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (t : ℕ) {f : V → ℝ}
    (hf : ∑ v : V, f v = 0) :
    normSqR (walkPow G t f) ≤ lam ^ (2 * t) * normSqR f := by
  induction t with
  | zero => simp [walkPow]
  | succ t ih =>
    have hstep :
        normSqR (walkOp G (walkPow G t f)) ≤ lam ^ 2 * normSqR (walkPow G t f) :=
      walkOp_normSqR_le hG hd (walkPow_sum_zero G hd t hf)
    calc
      normSqR (walkPow G (t + 1) f)
          = normSqR (walkOp G (walkPow G t f)) := by
            simp [walkPow, Function.iterate_succ_apply']
      _ ≤ lam ^ 2 * normSqR (walkPow G t f) := hstep
      _ ≤ lam ^ 2 * (lam ^ (2 * t) * normSqR f) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg lam)
      _ = lam ^ (2 * (t + 1)) * normSqR f := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega

theorem walkPow_sub_unifDist (G : RegGraph V d) (hd : 0 < d) (t : ℕ) (μ : V → ℝ) :
    walkPow G t μ - unifDist V = walkPow G t (μ - unifDist V) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [walkPow, Function.iterate_succ_apply'] at ih ⊢
    rw [← ih, walkOp_sub, walkOp_unifDist G hd]

/-- **`L²` Random-Walk Mixing Decay:** on any `(V, d, λ)`-spectral expander,
`‖P^t μ - u‖₂² ≤ λ^(2t) ‖μ - u‖₂²` for every probability vector `μ` (`∑ μ = 1`). -/
theorem l2_mixing_decay {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hN : 0 < Fintype.card V)
    (t : ℕ) {μ : V → ℝ} (hμ : ∑ v : V, μ v = 1) :
    normSqR (walkPow G t μ - unifDist V) ≤ lam ^ (2 * t) * normSqR (μ - unifDist V) := by
  have hN' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hzero : ∑ v : V, (μ - unifDist V) v = 0 := by
    simp only [Pi.sub_apply, unifDist, Finset.sum_sub_distrib, hμ, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hN']
    ring
  rw [walkPow_sub_unifDist G hd t μ]
  exact walkPow_normSqR_le hG hd t hzero

/-- **Total Variation Mixing Decay:**
`TV(P^t μ, u) ≤ (1/2) λ^t √(|V| · ‖μ - u‖₂²)`. -/
theorem tv_mixing_decay {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hN : 0 < Fintype.card V)
    (t : ℕ) {μ : V → ℝ} (hμ : ∑ v : V, μ v = 1) :
    tvDist (walkPow G t μ) (unifDist V) ≤
      (1 / 2 : ℝ) * lam ^ t * Real.sqrt ((Fintype.card V : ℝ) * normSqR (μ - unifDist V)) := by
  have hcs := innerR_sq_le (fun _ : V => (1 : ℝ)) (fun v => |walkPow G t μ v - unifDist V v|)
  have h1 : innerR (fun _ : V => (1 : ℝ)) (fun v => |walkPow G t μ v - unifDist V v|) =
      ∑ v : V, |walkPow G t μ v - unifDist V v| := by
    simp [innerR]
  have h2 : normSqR (fun _ : V => (1 : ℝ)) = (Fintype.card V : ℝ) := by
    simp [normSqR, innerR]
  have h3 :
      normSqR (fun v => |walkPow G t μ v - unifDist V v|) =
        normSqR (walkPow G t μ - unifDist V) := by
    simp only [normSqR_eq_sum_sq, sq_abs, Pi.sub_apply]
  rw [h1, h2, h3] at hcs
  have hl2 := l2_mixing_decay hG hd hN t hμ
  have hsq :
      (∑ v : V, |walkPow G t μ v - unifDist V v|) ^ 2 ≤
        (lam ^ t) ^ 2 * ((Fintype.card V : ℝ) * normSqR (μ - unifDist V)) := by
    have hmul := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    have hpow : lam ^ (2 * t) = (lam ^ t) ^ 2 := by rw [pow_mul', sq]
    rw [hpow] at hmul
    linarith
  have habs :
      ∑ v : V, |walkPow G t μ v - unifDist V v| ≤
        lam ^ t * Real.sqrt ((Fintype.card V : ℝ) * normSqR (μ - unifDist V)) := by
    have hsum_nn : 0 ≤ ∑ v : V, |walkPow G t μ v - unifDist V v| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsqrt_le := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hG.1 t)] at hsqrt_le
    exact hsqrt_le
  unfold tvDist
  linarith

/-- Point-mass Total Variation mixing decay:
`TV(P^t δ_{v₀}, u) ≤ (1/2) λ^t √|V|`. -/
theorem tv_mixing_decay_pointMass {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hN : 0 < Fintype.card V)
    (t : ℕ) (v₀ : V) :
    tvDist (walkPow G t (pointMass v₀)) (unifDist V) ≤
      (1 / 2 : ℝ) * lam ^ t * Real.sqrt (Fintype.card V : ℝ) := by
  have hN' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have htv := tv_mixing_decay hG hd hN t (sum_pointMass v₀)
  have hnorm : normSqR (pointMass v₀ - unifDist V) ≤ 1 := by
    have hpm : normSqR (pointMass v₀) = 1 := by
      rw [normSqR_eq_sum_sq]
      have : ∀ v : V, (pointMass v₀ v) ^ 2 = pointMass v₀ v := by
        intro v
        by_cases hv : v = v₀ <;> simp [pointMass, hv]
      simp_rw [this]
      exact sum_pointMass v₀
    have hinner : innerR (pointMass v₀) (unifDist V) = 1 / (Fintype.card V : ℝ) := by
      simp [innerR, pointMass, unifDist]
    have hu : normSqR (unifDist V) = 1 / (Fintype.card V : ℝ) := by
      rw [normSqR_eq_sum_sq]
      simp only [unifDist, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hN']
    have hsub : normSqR (pointMass v₀ - unifDist V) =
        normSqR (pointMass v₀) - 2 * innerR (pointMass v₀) (unifDist V) + normSqR (unifDist V) :=
      normSqR_sub (pointMass v₀) (unifDist V)
    rw [hsub, hpm, hinner, hu]
    have hpos : 0 ≤ 1 / (Fintype.card V : ℝ) := by positivity
    linarith
  have hprod :
      (Fintype.card V : ℝ) * normSqR (pointMass v₀ - unifDist V) ≤ (Fintype.card V : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hsqrt := Real.sqrt_le_sqrt hprod
  have hcoeff : 0 ≤ (1 / 2 : ℝ) * lam ^ t := mul_nonneg (by norm_num) (pow_nonneg hG.1 t)
  exact htv.trans (mul_le_mul_of_nonneg_left hsqrt hcoeff)

/-- Logarithmic mixing time bound: whenever `t ≥ log(√|V| / (2 ε)) / log(1 / λ)`,
the walk started from any vertex is within Total Variation distance `ε` of uniform. -/
theorem tv_mixing_time_log {G : RegGraph V d} {lam ε : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hN : 0 < Fintype.card V)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε) (v₀ : V) (t : ℕ)
    (ht : Real.log (Real.sqrt (Fintype.card V : ℝ) / (2 * ε)) / Real.log (1 / lam) ≤ (t : ℝ)) :
    tvDist (walkPow G t (pointMass v₀)) (unifDist V) ≤ ε := by
  have htv := tv_mixing_decay_pointMass hG hd hN t v₀
  have h1lam : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
  have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos h1lam
  have hmul :
      Real.log (Real.sqrt (Fintype.card V : ℝ) / (2 * ε)) ≤ (t : ℝ) * Real.log (1 / lam) :=
    (div_le_iff₀ hlog_pos).mp ht
  have hpow_log : (t : ℝ) * Real.log (1 / lam) = Real.log ((1 / lam) ^ t) := by
    rw [Real.log_pow]
  rw [hpow_log] at hmul
  have harg_pos : 0 < Real.sqrt (Fintype.card V : ℝ) / (2 * ε) := by
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    positivity
  have hexp_le : Real.sqrt (Fintype.card V : ℝ) / (2 * ε) ≤ (1 / lam) ^ t := by
    have h := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log harg_pos, Real.exp_log (pow_pos (by positivity) t)] at h
  have hlamt_pos : 0 < lam ^ t := pow_pos hlam0 t
  have hdiv_pow : (1 / lam) ^ t = 1 / lam ^ t := by
    rw [one_div, one_div, inv_pow]
  rw [hdiv_pow, div_le_div_iff₀ (by positivity) hlamt_pos, one_mul] at hexp_le
  have hbound : (1 / 2 : ℝ) * lam ^ t * Real.sqrt (Fintype.card V : ℝ) ≤ ε := by
    linarith
  exact htv.trans hbound

end RandomWalkMixing

/-! ### Symmetric Cayley Graphs and `secp256k1` Instantiations -/

section CayleyGraphs

/-- Symmetric Cayley graph on a finite additive abelian group `A` generated by a symmetric
subset `S` with `0 ∉ S`. -/
def cayleyGraph {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) : RegGraph A S.card where
  adj u v := v - u ∈ S
  decAdj _ _ := inferInstance
  symm h := by
    have := hsym _ h
    rwa [neg_sub] at this
  loopless v h := by
    rw [sub_self] at h
    exact h0 h
  reg v := by
    have hset : Finset.univ.filter (fun u : A => u - v ∈ S) = S.image (v + ·) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨u - v, hu, add_sub_cancel v u⟩
      · rintro ⟨s, hs, rfl⟩
        simpa using hs
    rw [hset, Finset.card_image_of_injective _ (add_right_injective v)]

/-- General symmetric Cayley graph on Bitcoin's prime-order `secp256k1` subgroup `⟨G⟩`. -/
noncomputable def secp256k1CayleyGraph
    (S : Finset Secp256k1.Subgroup) (h0 : (0 : Secp256k1.Subgroup) ∉ S)
    (hsym : ∀ s ∈ S, -s ∈ S) : RegGraph Secp256k1.Subgroup S.card :=
  cayleyGraph S h0 hsym

/-- Symmetric generating set on `Secp256k1.Subgroup` lifted from scalar steps `C ⊆ ZMod n`. -/
def secp256k1ScalarStepSet (C : Finset (ZMod Secp256k1.n)) : Finset Secp256k1.Subgroup :=
  C.image fun c => c • Secp256k1.gen

theorem secp256k1ScalarStepSet_card (C : Finset (ZMod Secp256k1.n)) :
    (secp256k1ScalarStepSet C).card = C.card :=
  Finset.card_image_of_injective C Secp256k1.smul_gen_bijective.1

theorem zero_notMem_secp256k1ScalarStepSet {C : Finset (ZMod Secp256k1.n)}
    (h0 : (0 : ZMod Secp256k1.n) ∉ C) :
    (0 : Secp256k1.Subgroup) ∉ secp256k1ScalarStepSet C := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨c, hc, hceq⟩
  have hc0 : c = 0 := by
    apply Secp256k1.smul_gen_bijective.1
    simpa using hceq
  exact h0 (hc0 ▸ hc)

theorem secp256k1ScalarStepSet_symm {C : Finset (ZMod Secp256k1.n)}
    (hsym : ∀ c ∈ C, -c ∈ C) :
    ∀ s ∈ secp256k1ScalarStepSet C, -s ∈ secp256k1ScalarStepSet C := by
  intro s hs
  rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
  refine Finset.mem_image.mpr ⟨-c, hsym c hc, ?_⟩
  simp

/-- Symmetric Cayley graph on `Secp256k1.Subgroup` specified by scalar steps `C ⊆ ZMod n`. -/
noncomputable def secp256k1ScalarCayley (C : Finset (ZMod Secp256k1.n))
    (h0 : (0 : ZMod Secp256k1.n) ∉ C) (hsym : ∀ c ∈ C, -c ∈ C) :
    RegGraph Secp256k1.Subgroup (secp256k1ScalarStepSet C).card :=
  secp256k1CayleyGraph (secp256k1ScalarStepSet C)
    (zero_notMem_secp256k1ScalarStepSet h0)
    (secp256k1ScalarStepSet_symm hsym)

/-- Explicit 4-element GLV-symmetric scalar step set `{±1, ±λ} ⊆ ZMod n` for `secp256k1`. -/
def secp256k1GLVSet : Finset (ZMod Secp256k1.n) :=
  {1, -1, (Secp256k1.lam : ZMod Secp256k1.n), -(Secp256k1.lam : ZMod Secp256k1.n)}

private theorem zmod_n_ne_of_val_ne {a b : ℕ} (ha : a < Secp256k1.n) (hb : b < Secp256k1.n)
    (hne : a ≠ b) : (a : ZMod Secp256k1.n) ≠ (b : ZMod Secp256k1.n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hne hv

private theorem zmod_n_neg_eq_sub {a : ℕ} (ha : a < Secp256k1.n) :
    -(a : ZMod Secp256k1.n) = ((Secp256k1.n - a : ℕ) : ZMod Secp256k1.n) := by
  rw [Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]

theorem secp256k1GLVSet_zero_notMem : (0 : ZMod Secp256k1.n) ∉ secp256k1GLVSet := by
  simp only [secp256k1GLVSet, Finset.mem_insert, Finset.mem_singleton, not_or]
  have h1 : (1 : ZMod Secp256k1.n) = ((1 : ℕ) : ZMod Secp256k1.n) := by simp
  have hneg1 : (-1 : ZMod Secp256k1.n) = ((Secp256k1.n - 1 : ℕ) : ZMod Secp256k1.n) := by
    simpa using zmod_n_neg_eq_sub (a := 1) (by decide)
  have hneglam : -(Secp256k1.lam : ZMod Secp256k1.n) =
      ((Secp256k1.n - Secp256k1.lam : ℕ) : ZMod Secp256k1.n) :=
    zmod_n_neg_eq_sub (by decide)
  rw [show (0 : ZMod Secp256k1.n) = ((0 : ℕ) : ZMod Secp256k1.n) by simp, hneg1, hneglam, h1]
  refine ⟨zmod_n_ne_of_val_ne (by decide) (by decide) (by decide),
    zmod_n_ne_of_val_ne (by decide) (by decide) (by decide),
    zmod_n_ne_of_val_ne (by decide) (by decide) (by decide),
    zmod_n_ne_of_val_ne (by decide) (by decide) (by decide)⟩

theorem secp256k1GLVSet_symm : ∀ c ∈ secp256k1GLVSet, -c ∈ secp256k1GLVSet := by
  intro c hc
  simp only [secp256k1GLVSet, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl <;> simp

theorem secp256k1GLVSet_card : secp256k1GLVSet.card = 4 := by
  have h1 : (1 : ZMod Secp256k1.n) = ((1 : ℕ) : ZMod Secp256k1.n) := by simp
  have hneg1 : (-1 : ZMod Secp256k1.n) = ((Secp256k1.n - 1 : ℕ) : ZMod Secp256k1.n) := by
    simpa using zmod_n_neg_eq_sub (a := 1) (by decide)
  have hneglam : -(Secp256k1.lam : ZMod Secp256k1.n) =
      ((Secp256k1.n - Secp256k1.lam : ℕ) : ZMod Secp256k1.n) :=
    zmod_n_neg_eq_sub (by decide)
  have h12 : (1 : ZMod Secp256k1.n) ≠ -1 := by
    rw [hneg1, h1]; exact zmod_n_ne_of_val_ne (by decide) (by decide) (by decide)
  have h13 : (1 : ZMod Secp256k1.n) ≠ (Secp256k1.lam : ZMod Secp256k1.n) := by
    rw [h1]; exact zmod_n_ne_of_val_ne (by decide) (by decide) (by decide)
  have h14 : (1 : ZMod Secp256k1.n) ≠ -(Secp256k1.lam : ZMod Secp256k1.n) := by
    rw [hneglam, h1]; exact zmod_n_ne_of_val_ne (by decide) (by decide) (by decide)
  have h23 : (-1 : ZMod Secp256k1.n) ≠ (Secp256k1.lam : ZMod Secp256k1.n) := by
    rw [hneg1]; exact zmod_n_ne_of_val_ne (by decide) (by decide) (by decide)
  have h24 : (-1 : ZMod Secp256k1.n) ≠ -(Secp256k1.lam : ZMod Secp256k1.n) := by
    rw [hneg1, hneglam]; exact zmod_n_ne_of_val_ne (by decide) (by decide) (by decide)
  have h34 : (Secp256k1.lam : ZMod Secp256k1.n) ≠ -(Secp256k1.lam : ZMod Secp256k1.n) := by
    rw [hneglam]; exact zmod_n_ne_of_val_ne (by decide) (by decide) (by decide)
  unfold secp256k1GLVSet
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]

/-- Explicit 4-regular GLV-symmetric Cayley graph on `Secp256k1.Subgroup` generated by
`{±gen, ±λ • gen}`. -/
noncomputable def secp256k1GLVCayley : RegGraph Secp256k1.Subgroup 4 :=
  (secp256k1ScalarCayley secp256k1GLVSet secp256k1GLVSet_zero_notMem secp256k1GLVSet_symm).castDeg
    ((secp256k1ScalarStepSet_card secp256k1GLVSet).trans secp256k1GLVSet_card)

/-- Rapid mixing on ANY `secp256k1` Cayley graph with constant spectral gap `λ ≤ 1/2`:
after `256` steps from ANY curve point `v₀`, Total Variation distance to uniform is `< 2⁻¹²⁹`. -/
theorem secp256k1Cayley_mixing_256
    (S : Finset Secp256k1.Subgroup) (h0 : (0 : Secp256k1.Subgroup) ∉ S)
    (hsym : ∀ s ∈ S, -s ∈ S) (hS : 0 < S.card) {lam : ℝ}
    (hG : IsSpectralExpander (secp256k1CayleyGraph S h0 hsym) lam)
    (hlam : lam ≤ 1 / 2) (v₀ : Secp256k1.Subgroup) :
    tvDist (walkPow (secp256k1CayleyGraph S h0 hsym) 256 (pointMass v₀))
      (unifDist Secp256k1.Subgroup) ≤ (1 : ℝ) / 2 ^ 129 := by
  have hNpos : 0 < Fintype.card Secp256k1.Subgroup := by
    rw [Secp256k1.card_subgroup]
    exact Secp256k1.n_prime.pos
  have htv := tv_mixing_decay_pointMass hG hS hNpos 256 v₀
  rw [Secp256k1.card_subgroup] at htv
  have hn_lt : (Secp256k1.n : ℝ) ≤ ((2 : ℝ) ^ 128) ^ 2 := by
    have hbit : Secp256k1.n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
    have hR : (Secp256k1.n : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := by exact_mod_cast hbit.le
    calc
      (Secp256k1.n : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := hR
      _ = ((2 : ℝ) ^ 128) ^ 2 := by norm_num
  have hsqrt_le : Real.sqrt (Secp256k1.n : ℝ) ≤ (2 : ℝ) ^ 128 := by
    calc
      Real.sqrt (Secp256k1.n : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ 128) ^ 2) := Real.sqrt_le_sqrt hn_lt
      _ = (2 : ℝ) ^ 128 := Real.sqrt_sq (by positivity)
  have hpow_le : lam ^ 256 ≤ (1 / 2 : ℝ) ^ 256 := pow_le_pow_left₀ hG.1 hlam 256
  calc
    tvDist (walkPow (secp256k1CayleyGraph S h0 hsym) 256 (pointMass v₀))
        (unifDist Secp256k1.Subgroup)
        ≤ (1 / 2 : ℝ) * lam ^ 256 * Real.sqrt (Secp256k1.n : ℝ) := htv
    _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 256 * (2 : ℝ) ^ 128 := by
      have h1 : (1 / 2 : ℝ) * lam ^ 256 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 256 :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      exact mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = (1 : ℝ) / 2 ^ 129 := by norm_num

/-- General logarithmic mixing time `O(log n / log(1/λ))` on any `secp256k1` Cayley expander. -/
theorem secp256k1Cayley_mixing_log
    (S : Finset Secp256k1.Subgroup) (h0 : (0 : Secp256k1.Subgroup) ∉ S)
    (hsym : ∀ s ∈ S, -s ∈ S) (hS : 0 < S.card) {lam ε : ℝ}
    (hG : IsSpectralExpander (secp256k1CayleyGraph S h0 hsym) lam)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 < ε)
    (v₀ : Secp256k1.Subgroup) (t : ℕ)
    (ht : Real.log (Real.sqrt (Secp256k1.n : ℝ) / (2 * ε)) / Real.log (1 / lam) ≤ (t : ℝ)) :
    tvDist (walkPow (secp256k1CayleyGraph S h0 hsym) t (pointMass v₀))
      (unifDist Secp256k1.Subgroup) ≤ ε := by
  have hNpos : 0 < Fintype.card Secp256k1.Subgroup := by
    rw [Secp256k1.card_subgroup]
    exact Secp256k1.n_prime.pos
  apply tv_mixing_time_log hG hS hNpos hlam0 hlam1 hε v₀ t
  rwa [Secp256k1.card_subgroup]

/-- Linear-in-`n` balanced edge expansion on any `secp256k1` Cayley expander. -/
theorem secp256k1Cayley_edge_expansion
    (S : Finset Secp256k1.Subgroup) (h0 : (0 : Secp256k1.Subgroup) ∉ S)
    (hsym : ∀ s ∈ S, -s ∈ S) {lam : ℝ}
    (hG : IsSpectralExpander (secp256k1CayleyGraph S h0 hsym) lam)
    (A : Finset Secp256k1.Subgroup)
    (hlo : Secp256k1.n ≤ 3 * A.card) (hhi : 3 * A.card ≤ 2 * Secp256k1.n) :
    (2 * (1 - lam) * (S.card : ℝ) / 9) * (Secp256k1.n : ℝ) ≤
      (cutEdges (secp256k1CayleyGraph S h0 hsym) A Aᶜ : ℝ) := by
  have hNpos : 0 < Fintype.card Secp256k1.Subgroup := by
    rw [Secp256k1.card_subgroup]
    exact Secp256k1.n_prime.pos
  have h := cheeger_balanced_cut hG hNpos A
    (by rwa [Secp256k1.card_subgroup]) (by rwa [Secp256k1.card_subgroup])
  rwa [Secp256k1.card_subgroup] at h

/-! ### Unconditional Explicit Paley Cayley Expander on `Secp256k1.Subgroup` (`n ≡ 1 (mod 4)`) -/

/-- Bitcoin's `secp256k1` group order `n = 0x...41` satisfies `n ≡ 1 (mod 4)`, so `-1` is a
quadratic residue modulo `n` and the Paley graph on `Secp256k1.Subgroup` is undirected. -/
theorem secp256k1_n_mod_four : Secp256k1.n % 4 = 1 := by decide

/-- Quadratic-residue scalar step set in `ZMod Secp256k1.n`. -/
def secp256k1QRSet : Finset (ZMod Secp256k1.n) :=
  Finset.univ.filter fun x => quadraticChar (ZMod Secp256k1.n) x = 1

theorem secp256k1QRSet_zero_notMem : (0 : ZMod Secp256k1.n) ∉ secp256k1QRSet := by
  simp [secp256k1QRSet]

theorem secp256k1QRSet_symm : ∀ c ∈ secp256k1QRSet, -c ∈ secp256k1QRSet := by
  intro c hc
  simp only [secp256k1QRSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  rw [quadraticChar_neg_eq secp256k1_n_mod_four]
  exact hc

theorem secp256k1QRSet_card : secp256k1QRSet.card = (Secp256k1.n - 1) / 2 := by
  have hdeg := (paleyGraph Secp256k1.n secp256k1_n_mod_four).card_neighborFinset 0
  have heq :
      (paleyGraph Secp256k1.n secp256k1_n_mod_four).neighborFinset 0 = secp256k1QRSet := by
    ext x
    simp only [RegGraph.mem_neighborFinset, paleyGraph, paleyAdj, secp256k1QRSet,
      Finset.mem_filter, Finset.mem_univ, true_and, zero_sub]
    rw [quadraticChar_neg_eq secp256k1_n_mod_four]
  rwa [heq] at hdeg

/-- Unconditional explicit Paley Cayley expander directly on Bitcoin's `Secp256k1.Subgroup`. -/
noncomputable def secp256k1PaleyCayley :
    RegGraph Secp256k1.Subgroup ((Secp256k1.n - 1) / 2) :=
  (secp256k1ScalarCayley secp256k1QRSet secp256k1QRSet_zero_notMem secp256k1QRSet_symm).castDeg
    ((secp256k1ScalarStepSet_card secp256k1QRSet).trans secp256k1QRSet_card)

private theorem secp256k1PaleyCayley_adj_iff (a b : ZMod Secp256k1.n) :
    secp256k1PaleyCayley.adj (Secp256k1.scalarEquiv a) (Secp256k1.scalarEquiv b) ↔
      (paleyGraph Secp256k1.n secp256k1_n_mod_four).adj a b := by
  change (Secp256k1.scalarEquiv b - Secp256k1.scalarEquiv a) ∈
      secp256k1ScalarStepSet secp256k1QRSet ↔
    quadraticChar (ZMod Secp256k1.n) (a - b) = 1
  have hsub :
      Secp256k1.scalarEquiv b - Secp256k1.scalarEquiv a = (b - a) • Secp256k1.gen := by
    change b • Secp256k1.gen - a • Secp256k1.gen = (b - a) • Secp256k1.gen
    rw [sub_smul]
  rw [hsub]
  simp only [secp256k1ScalarStepSet, Finset.mem_image, secp256k1QRSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, hceq⟩
    have hce : c = b - a := Secp256k1.smul_gen_bijective.1 hceq
    rw [quadraticChar_sub_symm secp256k1_n_mod_four, ← hce]
    exact hc
  · intro hab
    refine ⟨b - a, ?_, rfl⟩
    rw [quadraticChar_sub_symm secp256k1_n_mod_four]
    exact hab

/-- Unconditional spectral expansion of `secp256k1PaleyCayley` directly on `Secp256k1.Subgroup`. -/
theorem secp256k1PaleyCayley_isSpectralExpander :
    IsSpectralExpander secp256k1PaleyCayley (paleyLambda Secp256k1.n) :=
  isSpectralExpander_of_equiv Secp256k1.scalarEquiv secp256k1PaleyCayley_adj_iff
    (paleyGraph_isSpectralExpander Secp256k1.n secp256k1_n_mod_four)

/-- `secp256k1PaleyCayley` achieves an exponentially small second eigenvalue `λ < 2⁻¹²⁷`. -/
theorem secp256k1PaleyCayley_lam_lt : paleyLambda Secp256k1.n < (1 : ℝ) / 2 ^ 127 := by
  unfold paleyLambda
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) - 1 := by
    have : 2 ≤ Secp256k1.n := Secp256k1.n_prime.two_le
    have hR : (2 : ℝ) ≤ (Secp256k1.n : ℝ) := by exact_mod_cast this
    linarith
  rw [div_lt_div_iff₀ hn_pos (by positivity)]
  have hsqrt_lt : Real.sqrt (Secp256k1.n : ℝ) < (2 : ℝ) ^ 128 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hbit : Secp256k1.n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
    have hR : (Secp256k1.n : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by exact_mod_cast hbit
    calc
      (Secp256k1.n : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := hR
      _ = ((2 : ℝ) ^ 128) ^ 2 := by norm_num
  have hbig : 2 ^ 255 + 2 ^ 127 < Secp256k1.n - 1 := by decide
  have hbigR : (2 : ℝ) ^ 255 + (2 : ℝ) ^ 127 < (Secp256k1.n : ℝ) - 1 := by
    have hcast : ((2 ^ 255 + 2 ^ 127 : ℕ) : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hbig
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub Secp256k1.n_prime.one_le, Nat.cast_one] at hcast
    exact hcast
  have hmul : (Real.sqrt (Secp256k1.n : ℝ) + 1) * (2 : ℝ) ^ 127 < (2 : ℝ) ^ 255 + (2 : ℝ) ^ 127 := by
    have : ((2 : ℝ) ^ 128 + 1) * (2 : ℝ) ^ 127 = (2 : ℝ) ^ 255 + (2 : ℝ) ^ 127 := by ring
    nlinarith
  linarith

/-- Unconditional 2-step cryptographic mixing on `secp256k1PaleyCayley`: starting from any curve
point `v₀ ∈ Secp256k1.Subgroup`, two steps reach Total Variation distance `< 2⁻¹²⁷`. -/
theorem secp256k1PaleyCayley_mixing_2 (v₀ : Secp256k1.Subgroup) :
    tvDist (walkPow secp256k1PaleyCayley 2 (pointMass v₀))
      (unifDist Secp256k1.Subgroup) ≤ (1 : ℝ) / 2 ^ 127 := by
  have hn5 : 5 ≤ Secp256k1.n := prime_ge_five_of_mod_four_eq_one secp256k1_n_mod_four
  have hd : 0 < (Secp256k1.n - 1) / 2 := by omega
  have hNpos : 0 < Fintype.card Secp256k1.Subgroup := by
    rw [Secp256k1.card_subgroup]
    exact Secp256k1.n_prime.pos
  have htv := tv_mixing_decay_pointMass secp256k1PaleyCayley_isSpectralExpander hd hNpos 2 v₀
  rw [Secp256k1.card_subgroup] at htv
  have hn_lt : (Secp256k1.n : ℝ) ≤ ((2 : ℝ) ^ 128) ^ 2 := by
    have hbit : Secp256k1.n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
    have hR : (Secp256k1.n : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := by exact_mod_cast hbit.le
    calc
      (Secp256k1.n : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := hR
      _ = ((2 : ℝ) ^ 128) ^ 2 := by norm_num
  have hsqrt_le : Real.sqrt (Secp256k1.n : ℝ) ≤ (2 : ℝ) ^ 128 := by
    calc
      Real.sqrt (Secp256k1.n : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ 128) ^ 2) := Real.sqrt_le_sqrt hn_lt
      _ = (2 : ℝ) ^ 128 := Real.sqrt_sq (by positivity)
  have hlam_le : paleyLambda Secp256k1.n ≤ (1 : ℝ) / 2 ^ 127 := secp256k1PaleyCayley_lam_lt.le
  have hlam_nn : 0 ≤ paleyLambda Secp256k1.n := paleyLambda_nonneg Secp256k1.n_prime.two_le
  have hpow_le : (paleyLambda Secp256k1.n) ^ 2 ≤ ((1 : ℝ) / 2 ^ 127) ^ 2 :=
    pow_le_pow_left₀ hlam_nn hlam_le 2
  calc
    tvDist (walkPow secp256k1PaleyCayley 2 (pointMass v₀)) (unifDist Secp256k1.Subgroup)
        ≤ (1 / 2 : ℝ) * (paleyLambda Secp256k1.n) ^ 2 * Real.sqrt (Secp256k1.n : ℝ) := htv
    _ ≤ (1 / 2 : ℝ) * ((1 : ℝ) / 2 ^ 127) ^ 2 * (2 : ℝ) ^ 128 := by
      have h1 : (1 / 2 : ℝ) * (paleyLambda Secp256k1.n) ^ 2 ≤
          (1 / 2 : ℝ) * ((1 : ℝ) / 2 ^ 127) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      exact mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = (1 : ℝ) / 2 ^ 127 := by norm_num

end CayleyGraphs

/-! ## Part 5: Optimal `2^(Ω(N))` Linear-Exponent General-DAG Tseitin Resolution on Expanders -/

section ExpanderTseitinResolution

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The finset of undirected edges of `G`, represented as unordered pairs in `Sym2 V`. -/
noncomputable def edgeFinset (G : RegGraph V d) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (Sym2.lift ⟨G.adj, fun _ _ => propext (G.adj_comm _ _)⟩)

/-- Number of undirected edges of `G`. -/
noncomputable def edgeCount (G : RegGraph V d) : ℕ :=
  (edgeFinset G).card

theorem mem_edgeFinset_mk (G : RegGraph V d) (u v : V) :
    s(u, v) ∈ edgeFinset G ↔ G.adj u v := by
  classical
  simp [edgeFinset]

/-- Handshaking Lemma for `d`-regular graphs: `2 |E| = d |V|`. -/
theorem two_mul_edgeCount (G : RegGraph V d) :
    2 * edgeCount G = d * Fintype.card V := by
  classical
  let dirEdges : Finset (V × V) := Finset.univ.filter fun p => G.adj p.1 p.2
  have hdir_card : dirEdges.card = d * Fintype.card V := by
    have hsum :
        dirEdges.card = ∑ v : V, (G.neighborFinset v).card := by
      simp only [dirEdges, Finset.card_filter, Fintype.sum_prod_type, RegGraph.neighborFinset]
    rw [hsum]
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hmaps : ∀ p ∈ dirEdges, s(p.1, p.2) ∈ edgeFinset G := by
    intro p hp
    rw [mem_edgeFinset_mk]
    exact (Finset.mem_filter.mp hp).2
  have hfiber :
      ∀ e ∈ edgeFinset G, (dirEdges.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.adj u w := (mem_edgeFinset_mk G u w).mp he
      have hne : u ≠ w := G.ne_of_adj hadj
      have hpair :
          (dirEdges.filter fun p => s(p.1, p.2) = s(u, w)) = {(u, w), (w, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, dirEdges, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨G.symm hadj, Or.inr ⟨rfl, rfl⟩⟩
      rw [hpair, Finset.card_pair]
      intro heq
      exact hne (congrArg Prod.fst heq)
  have hcount := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2)) hmaps
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hcount
  rw [← hdir_card]
  exact hcount.symm

theorem edgeCount_eq (G : RegGraph V d) :
    edgeCount G = d * Fintype.card V / 2 := by
  have h := two_mul_edgeCount G
  omega

/-- Canonical indexing `edgeFinset G ≃ Fin (edgeCount G)`. -/
noncomputable def edgeEquiv (G : RegGraph V d) : edgeFinset G ≃ Fin (edgeCount G) :=
  Finset.equivFin (edgeFinset G)

/-- Odd-charge Tseitin `ParitySystem` on an arbitrary `d`-regular graph `G` with distinguished
charged vertex `v₀`. -/
noncomputable def tseitinExpanderParity (G : RegGraph V d) (v₀ : V) :
    ParitySystem V (edgeCount G) where
  incident v := by
    classical
    exact Finset.univ.filter fun i => v ∈ ((edgeEquiv G).symm i).1
  charge v := if v = v₀ then 1 else 0

theorem mem_expander_incident (G : RegGraph V d) (v₀ v : V) (i : Fin (edgeCount G)) :
    i ∈ (tseitinExpanderParity G v₀).incident v ↔ v ∈ ((edgeEquiv G).symm i).1 := by
  classical
  simp [tseitinExpanderParity]

/-- Every vertex in `tseitinExpanderParity G v₀` is incident to exactly `d` edges. -/
theorem expander_incident_card (G : RegGraph V d) (v₀ v : V) :
    ((tseitinExpanderParity G v₀).incident v).card = d := by
  classical
  have hcard : (G.neighborFinset v).card = ((tseitinExpanderParity G v₀).incident v).card := by
    refine Finset.card_bij
      (fun u hu => edgeEquiv G ⟨s(v, u), (mem_edgeFinset_mk G v u).mpr ((G.mem_neighborFinset).mp hu)⟩)
      ?_ ?_ ?_
    · intro u hu
      rw [mem_expander_incident, Equiv.symm_apply_apply]
      exact Sym2.mem_mk_left v u
    · intro u₁ hu₁ u₂ hu₂ heq
      have hsub := congrArg Subtype.val ((edgeEquiv G).injective heq)
      simp only [Sym2.eq_iff] at hsub
      rcases hsub with ⟨_, rfl⟩ | ⟨hvu₂, _⟩
      · rfl
      · have hadj : G.adj v u₂ := (G.mem_neighborFinset).mp hu₂
        rw [← hvu₂] at hadj
        exact absurd hadj (G.loopless v)
    · intro j hj
      have hvmem : v ∈ ((edgeEquiv G).symm j).1 := (mem_expander_incident G v₀ v j).mp hj
      obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hvmem
      have hadj : G.adj v u := by
        have hmem : s(v, u) ∈ edgeFinset G := hu ▸ ((edgeEquiv G).symm j).2
        exact (mem_edgeFinset_mk G v u).mp hmem
      refine ⟨u, (G.mem_neighborFinset).mpr hadj, ?_⟩
      have hsub : (⟨s(v, u), (mem_edgeFinset_mk G v u).mpr hadj⟩ : edgeFinset G) =
          (edgeEquiv G).symm j := Subtype.ext hu.symm
      rw [hsub, Equiv.apply_symm_apply]
  exact hcard.symm.trans (G.card_neighborFinset v)

/-- Initial clause width of the expander Tseitin CNF is at most the degree `d`. -/
theorem expander_tseitin_initWidth (G : RegGraph V d) (v₀ : V) :
    initWidth (tseitinCNF (tseitinExpanderParity G v₀)) ≤ d :=
  tseitin_initWidth (tseitinExpanderParity G v₀) fun v => (expander_incident_card G v₀ v).le

/-- Odd-charge Tseitin formulas on any `d`-regular graph are unsatisfiable. -/
theorem expander_tseitin_unsat (G : RegGraph V d) (v₀ : V) :
    Unsat (tseitinCNF (tseitinExpanderParity G v₀)) := by
  classical
  intro a ha
  let x : Fin (edgeCount G) → ZMod 2 := fun e => if a e then 1 else 0
  have bits : ∀ e, bit (x e) = a e := by
    intro e
    cases h : a e <;> simp [bit, x, h]
  have checkAll : ∀ v : V, Checks (tseitinExpanderParity G v₀) x v := by
    intro v
    by_contra bad
    have hc : forbidden (tseitinExpanderParity G v₀) v x ∈
        tseitinCNF (tseitinExpanderParity G v₀) :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩, rfl⟩⟩
    obtain ⟨l, hl, ok⟩ := ha _ hc
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
    simp [evalLit, bits] at ok
  have hcontrib : ∀ i : Fin (edgeCount G),
      (∑ v : V, if i ∈ (tseitinExpanderParity G v₀).incident v then x i else 0) = 0 := by
    intro i
    rcases heq : (edgeEquiv G).symm i with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.adj u w := (mem_edgeFinset_mk G u w).mp he
      have hne : u ≠ w := G.ne_of_adj hadj
      have hmem : ∀ v : V, i ∈ (tseitinExpanderParity G v₀).incident v ↔ v = u ∨ v = w := by
        intro v
        rw [mem_expander_incident, heq]
        exact Sym2.mem_iff
      have hsum :
          (∑ v : V, if i ∈ (tseitinExpanderParity G v₀).incident v then x i else 0) =
            ∑ v : V, ((if v = u then x i else 0) + (if v = w then x i else 0)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvu : v = u
        · subst hvu
          have hin : i ∈ (tseitinExpanderParity G v₀).incident v := (hmem v).mpr (Or.inl rfl)
          simp [hin, hne]
        · by_cases hvw : v = w
          · subst hvw
            have hin : i ∈ (tseitinExpanderParity G v₀).incident v := (hmem v).mpr (Or.inr rfl)
            simp [hin, hne.symm]
          · have hnin : i ∉ (tseitinExpanderParity G v₀).incident v := by
              rw [hmem v]; tauto
            simp [hnin, hvu, hvw]
      rw [hsum, Finset.sum_add_distrib]
      simp [← two_mul, show (2 : ZMod 2) = 0 by decide]
  have hsums := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => checkAll v
  have hrew : ∀ v : V,
      ∑ i ∈ (tseitinExpanderParity G v₀).incident v, x i =
        ∑ i : Fin (edgeCount G), if i ∈ (tseitinExpanderParity G v₀).incident v then x i else 0 := by
    intro v
    conv_rhs => rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  simp_rw [hrew] at hsums
  rw [Finset.sum_comm] at hsums
  have hzero :
      (∑ i : Fin (edgeCount G),
          ∑ v : V, if i ∈ (tseitinExpanderParity G v₀).incident v then x i else 0) = 0 := by
    simp only [hcontrib, Finset.sum_const_zero]
  rw [hzero] at hsums
  simp only [tseitinExpanderParity, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsums
  exact zero_ne_one hsums

theorem expander_tseitin_refutable (G : RegGraph V d) (v₀ : V) :
    Nonempty (ResProof (tseitinCNF (tseitinExpanderParity G v₀))) :=
  resProof_exists_iff.mpr (expander_tseitin_unsat G v₀)

/-- Exact identity between the parity-system boundary size and the undirected cut edge count:
`|boundary(S)| = e(S, Sᶜ)`. -/
theorem expander_boundary_card_eq_cutEdges (G : RegGraph V d) (v₀ : V) (S : Finset V) :
    (boundary (tseitinExpanderParity G v₀) S).card = cutEdges G S Sᶜ := by
  classical
  let cutPairs : Finset (V × V) := (S ×ˢ Sᶜ).filter fun p => G.adj p.1 p.2
  have hcutPairs_card : cutPairs.card = cutEdges G S Sᶜ := by
    unfold cutEdges cutPairs
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp [Finset.mem_inter, Finset.mem_compl, and_comm]
  rw [← hcutPairs_card]
  symm
  refine Finset.card_bij
    (fun p hp =>
      edgeEquiv G ⟨s(p.1, p.2), (mem_edgeFinset_mk G p.1 p.2).mpr (Finset.mem_filter.mp hp).2⟩)
    ?_ ?_ ?_
  · intro ⟨u, w⟩ hp
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨huS, hwC⟩ := Finset.mem_product.mp hmem
    have hwNotS : w ∉ S := Finset.mem_compl.mp hwC
    rw [boundary, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, u, huS, ?_, ?_⟩
    · rw [mem_expander_incident, Equiv.symm_apply_apply]
      exact Sym2.mem_mk_left u w
    · intro x hxS hxin
      rw [mem_expander_incident, Equiv.symm_apply_apply, Sym2.mem_iff] at hxin
      rcases hxin with rfl | rfl
      · rfl
      · exact absurd hxS hwNotS
  · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    obtain ⟨hmem₁, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hmem₂, _⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hu₁S, hw₁C⟩ := Finset.mem_product.mp hmem₁
    obtain ⟨hu₂S, hw₂C⟩ := Finset.mem_product.mp hmem₂
    have hsub := congrArg Subtype.val ((edgeEquiv G).injective heq)
    simp only [Sym2.eq_iff] at hsub
    rcases hsub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hu₁S (Finset.mem_compl.mp hw₂C)
  · intro j hj
    rw [boundary, Finset.mem_filter] at hj
    obtain ⟨_, u, huS, huinc, huniq⟩ := hj
    have humem : u ∈ ((edgeEquiv G).symm j).1 := (mem_expander_incident G v₀ u j).mp huinc
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp humem
    have hadj : G.adj u w := by
      have hmem : s(u, w) ∈ edgeFinset G := hw ▸ ((edgeEquiv G).symm j).2
      exact (mem_edgeFinset_mk G u w).mp hmem
    have hne : u ≠ w := G.ne_of_adj hadj
    have hwNotS : w ∉ S := by
      intro hwS
      have hwinc : j ∈ (tseitinExpanderParity G v₀).incident w := by
        rw [mem_expander_incident, hw]
        exact Sym2.mem_mk_right u w
      exact hne (huniq w hwS hwinc).symm
    refine ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, Finset.mem_compl.mpr hwNotS⟩,
      hadj⟩, ?_⟩
    have hsub : (⟨s(u, w), (mem_edgeFinset_mk G u w).mpr hadj⟩ : edgeFinset G) =
        (edgeEquiv G).symm j := Subtype.ext hw.symm
    rw [hsub, Equiv.apply_symm_apply]

/-- **Linear Resolution Width Floor on Expanders:** every Resolution refutation of the
odd-charge Tseitin formula on a `(V, d, λ)`-expander (`0 < d`, `λ < 1`) requires width at least
`(2 (1 - λ) d / 9) |V|`. -/
theorem expander_tseitin_width_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (v₀ : V)
    (p : ResProof (tseitinCNF (tseitinExpanderParity G v₀))) :
    (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ) ≤ (p.width : ℝ) := by
  have hN3 : 3 ≤ Fintype.card V := three_le_card_of_spectralExpander hG hd hlam v₀
  have hNpos : 0 < Fintype.card V := by omega
  let a : ℕ := Fintype.card V / 3
  let x : ℝ := (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ)
  let k : ℕ := ⌈x⌉₊
  have hk_le : k ≤ p.width := by
    apply tseitin_width_of_boundary (tseitinExpanderParity G v₀) p (a := a) (k := k)
    · dsimp [a]; omega
    · dsimp [a]; omega
    · intro S hne hproper
      have hpos := cutEdges_pos_of_spectralExpander hG hd hlam hne hproper
      rw [← expander_boundary_card_eq_cutEdges G v₀ S] at hpos
      exact Finset.card_pos.mp hpos
    · intro S hlo hhi
      have hlo' : Fintype.card V ≤ 3 * S.card := by dsimp [a] at hlo; omega
      have hhi' : 3 * S.card ≤ 2 * Fintype.card V := by dsimp [a] at hhi; omega
      have hcut := cheeger_balanced_cut hG hNpos S hlo' hhi'
      rw [← expander_boundary_card_eq_cutEdges G v₀ S] at hcut
      exact Nat.ceil_le.mpr hcut
  exact (Nat.le_ceil x).trans (by exact_mod_cast hk_le)

theorem expander_tseitin_width_lower_nat {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (v₀ : V)
    (p : ResProof (tseitinCNF (tseitinExpanderParity G v₀))) :
    ⌊(2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ)⌋₊ ≤ p.width := by
  have hw := expander_tseitin_width_lower hG hd hlam v₀ p
  exact Nat.floor_le_of_le hw

/-- **HEADLINE LINEAR-IN-`N` EXPONENTIAL GENERAL-DAG RESOLUTION FLOOR:**
Every general-DAG Resolution refutation of the odd-charge Tseitin formula on a
`(V, d, λ)`-spectral expander requires at least `exp(((1 - λ)² d / 324) |V|)` clauses.
For bounded-degree expanders (`d` constant, `λ ≤ 1 - δ`), this is `2^(Ω(N))`, upgrading
Wave 8's 3D-grid `2^(Ω(N^(1/3)))` to an optimal linear-in-`N` exponent. -/
theorem expander_tseitin_dag_size_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (v₀ : V)
    (hN : 9 * ((d : ℝ) + 2) ≤ (1 - lam) * (d : ℝ) * (Fintype.card V : ℝ))
    (p : ResProof (tseitinCNF (tseitinExpanderParity G v₀))) :
    Real.exp (((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)) ≤ (p.size : ℝ) := by
  let F := tseitinCNF (tseitinExpanderParity G v₀)
  obtain ⟨q, hq⟩ := minResWidth_attained p
  have hwid :
      (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ) ≤ (minResWidth F : ℝ) :=
    (expander_tseitin_width_lower hG hd hlam v₀ q).trans (by exact_mod_cast hq)
  have hinit : (initWidth F : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast expander_tseitin_initWidth G v₀
  have hN3 : 3 ≤ Fintype.card V := three_le_card_of_spectralExpander hG hd hlam v₀
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  have hmargin :
      ((1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ) ≤
        (minResWidth F : ℝ) - (initWidth F : ℝ) - 2 := by
    linarith
  have hmargin_pos : 0 < ((1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ) := by positivity
  have hgap : initWidth F + 2 < minResWidth F := by
    have hgapR : (initWidth F : ℝ) + 2 < (minResWidth F : ℝ) := by linarith
    exact_mod_cast hgapR
  have hsz := bsw_dag_size_width p hgap
  have hedge : (8 * (edgeCount G : ℝ)) = 4 * (d : ℝ) * (Fintype.card V : ℝ) := by
    have h2 : (2 : ℝ) * (edgeCount G : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast two_mul_edgeCount G
    linarith
  have hexp :
      ((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ) ≤
        ((minResWidth F : ℝ) - (initWidth F : ℝ) - 2) ^ 2 / (8 * (edgeCount G : ℝ)) := by
    rw [hedge, le_div_iff₀ (by positivity)]
    have hsq :
        (((1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ)) ^ 2 ≤
          ((minResWidth F : ℝ) - (initWidth F : ℝ) - 2) ^ 2 := by
      nlinarith
    nlinarith
  exact (Real.exp_le_exp.mpr hexp).trans hsz

/-- Base-2 natural-number form of `expander_tseitin_dag_size_lower`:
`2 ^ ⌊((1 - λ)² d / 324) |V|⌋₊ ≤ p.size`. -/
theorem expander_tseitin_dag_size_lower_pow2 {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (v₀ : V)
    (hN : 9 * ((d : ℝ) + 2) ≤ (1 - lam) * (d : ℝ) * (Fintype.card V : ℝ))
    (p : ResProof (tseitinCNF (tseitinExpanderParity G v₀))) :
    2 ^ ⌊((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)⌋₊ ≤ p.size := by
  have hexp := expander_tseitin_dag_size_lower hG hd hlam v₀ hN p
  have hbase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set k : ℕ := ⌊((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ ((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ) :=
    Nat.floor_le (by positivity)
  have hfinal : (2 : ℝ) ^ k ≤ (p.size : ℝ) := calc
    (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) hbase k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)) :=
      Real.exp_le_exp.mpr hk_le
    _ ≤ (p.size : ℝ) := hexp
  exact_mod_cast hfinal

/-- Constant-gap bounded-degree specialization: for any spectral gap `δ > 0` (`λ ≤ 1 - δ`),
general-DAG Resolution refutations require `2 ^ ⌊(δ² d / 324) N⌋₊` clauses — strictly linear
in `N` in the exponent. -/
theorem expander_tseitin_bounded_degree_linear_lower {G : RegGraph V d} {lam δ : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hδ : 0 < δ) (hgap : lam ≤ 1 - δ) (v₀ : V)
    (hN : 9 * ((d : ℝ) + 2) ≤ δ * (d : ℝ) * (Fintype.card V : ℝ))
    (p : ResProof (tseitinCNF (tseitinExpanderParity G v₀))) :
    2 ^ ⌊(δ ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)⌋₊ ≤ p.size := by
  have hlam : lam < 1 := by linarith
  have h1lam : δ ≤ 1 - lam := by linarith
  have hN' : 9 * ((d : ℝ) + 2) ≤ (1 - lam) * (d : ℝ) * (Fintype.card V : ℝ) := by
    have hmul : δ * ((d : ℝ) * (Fintype.card V : ℝ)) ≤
        (1 - lam) * ((d : ℝ) * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_right h1lam (by positivity)
    linarith
  have hpow := expander_tseitin_dag_size_lower_pow2 hG hd hlam v₀ hN' p
  have hsq : δ ^ 2 ≤ (1 - lam) ^ 2 := by nlinarith
  have hexp_le :
      (δ ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ) ≤
        ((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ) := by
    have hcoeff : 0 ≤ (d : ℝ) / 324 * (Fintype.card V : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hcoeff
    linarith
  have hfloor :
      ⌊(δ ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)⌋₊ ≤
        ⌊((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)⌋₊ :=
    Nat.floor_mono hexp_le
  exact (Nat.pow_le_pow_right (by norm_num) hfloor).trans hpow

/-! ### Unconditional Explicit Paley Tseitin General-DAG Resolution Floor -/

private theorem paley_size_threshold {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1)
    (hq17 : 17 ≤ q) :
    9 * ((((q - 1) / 2 : ℕ) : ℝ) + 2) ≤
      (1 - paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) * (q : ℝ) := by
  have hqR : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq17
  have hq1_ne : ((q : ℝ) - 1) ≠ 0 := by linarith
  have hd_cast : (((q - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
    have h2 : 2 * ((q - 1) / 2) = q - 1 := by omega
    have hcast : ((2 * ((q - 1) / 2) : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hcast
    linarith
  rw [hd_cast, paleyLambda]
  have hrhs :
      (1 - (Real.sqrt (q : ℝ) + 1) / ((q : ℝ) - 1)) * (((q : ℝ) - 1) / 2) * (q : ℝ) =
        (q : ℝ) * ((q : ℝ) - 2 - Real.sqrt (q : ℝ)) / 2 := by
    field_simp [hq1_ne]
    ring
  rw [hrhs]
  have hpoly :
      ((q : ℝ) ^ 2 - 11 * (q : ℝ) - 27) ^ 2 - (q : ℝ) ^ 3 =
        ((q : ℝ) - 17) ^ 4 + 45 * ((q : ℝ) - 17) ^ 3 + 628 * ((q : ℝ) - 17) ^ 2 +
          2583 * ((q : ℝ) - 17) + 712 := by
    ring
  have hq17_nn : (0 : ℝ) ≤ (q : ℝ) - 17 := by linarith
  have hdiff_nn : 0 ≤ ((q : ℝ) ^ 2 - 11 * (q : ℝ) - 27) ^ 2 - (q : ℝ) ^ 3 := by
    rw [hpoly]
    positivity
  have hq_sqrt_sq : ((q : ℝ) * Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hsqrt_le : (q : ℝ) * Real.sqrt (q : ℝ) ≤ (q : ℝ) ^ 2 - 11 * (q : ℝ) - 27 := by
    have hpos_rhs : 0 ≤ (q : ℝ) ^ 2 - 11 * (q : ℝ) - 27 := by nlinarith
    nlinarith [hq_sqrt_sq, hdiff_nn]
  linarith

/-- Unconditional explicit general-DAG Resolution exponential lower bound on Paley expanders
for every prime `q ≡ 1 (mod 4)` with `17 ≤ q` (no external expander hypothesis needed). -/
theorem paley_tseitin_dag_size_lower (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hq17 : 17 ≤ q) (v₀ : ZMod q)
    (p : ResProof (tseitinCNF (tseitinExpanderParity (paleyGraph q hq4) v₀))) :
    2 ^ ⌊((1 - paleyLambda q) ^ 2 * (((q - 1) / 2 : ℕ) : ℝ) / 324) * (q : ℝ)⌋₊ ≤ p.size := by
  have hd : 0 < (q - 1) / 2 := by omega
  have hG := paleyGraph_isSpectralExpander q hq4
  have hlam := paleyLambda_lt_one hq4
  have hN : 9 * ((((q - 1) / 2 : ℕ) : ℝ) + 2) ≤
      (1 - paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) * (Fintype.card (ZMod q) : ℝ) := by
    rw [ZMod.card]
    exact paley_size_threshold hq4 hq17
  have h := expander_tseitin_dag_size_lower_pow2 hG hd hlam v₀ hN p
  rwa [ZMod.card] at h

/-! ### `secp256k1` Point-Sum Expander Tseitin Resolution Floor -/

/-- Local `secp256k1` curve point-sum parity relation at vertex `v` of a `d`-regular graph:
each active incident edge contributes `Secp256k1.gen`, matching the vertex charge plus at most
`⌊d / 2⌋` generator pairs. -/
def expanderCurveChecks (G : RegGraph V d) (v₀ : V) (x : Fin (edgeCount G) → ZMod 2) (v : V) :
    Prop :=
  ∃ k : ℕ, 2 * k ≤ d ∧
    ∑ e ∈ (tseitinExpanderParity G v₀).incident v, (x e).val • Secp256k1.gen =
      (2 * k + ((tseitinExpanderParity G v₀).charge v).val) • Secp256k1.gen

/-- Exact equivalence between the `secp256k1` curve point-sum check and `ZMod 2` parity check
whenever `d + 1 < Secp256k1.n`. -/
theorem expanderCurveChecks_iff (G : RegGraph V d) (v₀ : V) (hdn : d + 1 < Secp256k1.n)
    (x : Fin (edgeCount G) → ZMod 2) (v : V) :
    expanderCurveChecks G v₀ x v ↔ Checks (tseitinExpanderParity G v₀) x v := by
  let E := (tseitinExpanderParity G v₀).incident v
  let t := ∑ e ∈ E, (x e).val
  let c := ((tseitinExpanderParity G v₀).charge v).val
  have hc : c < 2 := ZMod.val_lt _
  have hE : E.card = d := expander_incident_card G v₀ v
  have ht : t ≤ d := by
    calc
      t ≤ ∑ _ ∈ E, 1 := Finset.sum_le_sum fun i _ => by have := (x i).val_lt; omega
      _ = E.card := by simp
      _ = d := hE
  have hparity : Checks (tseitinExpanderParity G v₀) x v ↔ t % 2 = c := by
    have hcast : (t : ZMod 2) = ∑ e ∈ E, x e := by simp [t, Nat.cast_sum]
    change (∑ e ∈ E, x e) = (tseitinExpanderParity G v₀).charge v ↔ _
    rw [← hcast, ← ZMod.natCast_zmod_val ((tseitinExpanderParity G v₀).charge v),
      ZMod.natCast_eq_natCast_iff']
    exact_mod_cast (by simp only [c, Nat.mod_eq_of_lt hc] : t % 2 = c % 2 ↔ t % 2 = c)
  rw [hparity]
  change (∃ k : ℕ, 2 * k ≤ d ∧ (∑ e ∈ E, (x e).val • Secp256k1.gen) = (2 * k + c) • _) ↔ _
  rw [← Finset.sum_smul]
  change (∃ k : ℕ, 2 * k ≤ d ∧ t • Secp256k1.gen = (2 * k + c) • _) ↔ _
  constructor
  · rintro ⟨k, hk, eq⟩
    have eq' : (t : ZMod Secp256k1.n) • Secp256k1.gen =
        ((2 * k + c : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen := by
      simpa only [Nat.cast_smul_eq_nsmul] using eq
    have z := Secp256k1.smul_gen_bijective.1 eq'
    have nat := (ZMod.natCast_eq_natCast_iff' ..).1 z
    rw [Nat.mod_eq_of_lt (by omega : t < Secp256k1.n),
      Nat.mod_eq_of_lt (by omega : 2 * k + c < Secp256k1.n)] at nat
    omega
  · intro h
    exact ⟨t / 2, by omega, by rw [show 2 * (t / 2) + c = t by omega]⟩

/-- CNF encoding of the `secp256k1` expander point-sum parity contradiction. -/
noncomputable def secp256k1ExpanderCNF (G : RegGraph V d) (v₀ : V) : CNF (edgeCount G) := by
  classical
  exact Finset.univ.biUnion fun v =>
    ((Finset.univ : Finset (Fin (edgeCount G) → ZMod 2)).filter
      fun a => ¬ expanderCurveChecks G v₀ a v).image
      (forbidden (tseitinExpanderParity G v₀) v)

theorem secp256k1ExpanderCNF_eq (G : RegGraph V d) (v₀ : V) (hdn : d + 1 < Secp256k1.n) :
    secp256k1ExpanderCNF G v₀ = tseitinCNF (tseitinExpanderParity G v₀) := by
  classical
  simp only [secp256k1ExpanderCNF, tseitinCNF, expanderCurveChecks_iff G v₀ hdn]

theorem secp256k1_expander_tseitin_unsat (G : RegGraph V d) (v₀ : V) (hdn : d + 1 < Secp256k1.n) :
    Unsat (secp256k1ExpanderCNF G v₀) := by
  rw [secp256k1ExpanderCNF_eq G v₀ hdn]
  exact expander_tseitin_unsat G v₀

/-- **`secp256k1` Expander Point-Sum Linear-Exponent General-DAG Resolution Floor:**
Every general-DAG Resolution refutation of the `secp256k1` point-sum Tseitin formula on any
`(V, d, λ)`-expander (`0 < d`, `λ < 1`, `d + 1 < Secp256k1.n`) requires at least
`2 ^ ⌊((1 - λ)² d / 324) |V|⌋₊` clauses. -/
theorem secp256k1_expander_tseitin_dag_size_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (hdn : d + 1 < Secp256k1.n)
    (v₀ : V) (hN : 9 * ((d : ℝ) + 2) ≤ (1 - lam) * (d : ℝ) * (Fintype.card V : ℝ))
    (p : ResProof (secp256k1ExpanderCNF G v₀)) :
    2 ^ ⌊((1 - lam) ^ 2 * (d : ℝ) / 324) * (Fintype.card V : ℝ)⌋₊ ≤ p.size := by
  generalize he : secp256k1ExpanderCNF G v₀ = F at p
  rw [secp256k1ExpanderCNF_eq G v₀ hdn] at he
  subst F
  exact expander_tseitin_dag_size_lower_pow2 hG hd hlam v₀ hN p

/-! ### Concrete `secp256k1` Vertex-Labeled Expander Family & Full-Subgroup Instantiation -/

/-- Canonical embedding of `ZMod q` into actual `Secp256k1.Subgroup` points `x ↦ x.val • gen`. -/
def secp256k1PointEmbed (q : ℕ) (x : ZMod q) : Secp256k1.Subgroup :=
  (x.val : ZMod Secp256k1.n) • Secp256k1.gen

theorem secp256k1PointEmbed_injective {q : ℕ} [NeZero q] (hqn : q ≤ Secp256k1.n) :
    Function.Injective (secp256k1PointEmbed q) := by
  intro x y hxy
  have hz : (x.val : ZMod Secp256k1.n) = (y.val : ZMod Secp256k1.n) :=
    Secp256k1.smul_gen_bijective.1 hxy
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le x.val_lt hqn),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le y.val_lt hqn)] at hval
  exact ZMod.val_injective q hval

/-- The `q`-element set of `secp256k1` curve points `{0, G, 2G, ..., (q-1)G}`. -/
def secp256k1VertexSet (q : ℕ) [NeZero q] : Finset Secp256k1.Subgroup :=
  Finset.univ.image (secp256k1PointEmbed q)

/-- Bijection between `ZMod q` and the `secp256k1` vertex subset `{k • G | k < q}`. -/
noncomputable def secp256k1VertexEquiv (q : ℕ) [NeZero q] (hqn : q ≤ Secp256k1.n) :
    ZMod q ≃ { P : Secp256k1.Subgroup // P ∈ secp256k1VertexSet q } :=
  Equiv.ofBijective
    (fun x => ⟨secp256k1PointEmbed q x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun x y h => secp256k1PointEmbed_injective hqn (congrArg Subtype.val h),
     fun ⟨P, hP⟩ => by
       rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
       exact ⟨x, rfl⟩⟩

/-- Concrete `secp256k1` vertex-labeled Paley spectral expander family for every prime
`q ≡ 1 (mod 4)` with `q ≤ Secp256k1.n`. -/
noncomputable def secp256k1LabeledPaley (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hqn : q ≤ Secp256k1.n) :
    RegGraph { P : Secp256k1.Subgroup // P ∈ secp256k1VertexSet q } ((q - 1) / 2) :=
  (paleyGraph q hq4).mapEquiv (secp256k1VertexEquiv q hqn)

theorem secp256k1LabeledPaley_isSpectralExpander (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hqn : q ≤ Secp256k1.n) :
    IsSpectralExpander (secp256k1LabeledPaley q hq4 hqn) (paleyLambda q) :=
  mapEquiv_isSpectralExpander (secp256k1VertexEquiv q hqn) (paleyGraph_isSpectralExpander q hq4)

/-- Unconditional general-DAG Resolution exponential size floor on the concrete `secp256k1`
vertex-labeled Paley expander family for every prime `q ≡ 1 (mod 4)` with `17 ≤ q ≤ Secp256k1.n`. -/
theorem secp256k1_labeled_paley_dag_size_lower (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hq17 : 17 ≤ q) (hqn : q ≤ Secp256k1.n)
    (v₀ : { P : Secp256k1.Subgroup // P ∈ secp256k1VertexSet q })
    (p : ResProof (secp256k1ExpanderCNF (secp256k1LabeledPaley q hq4 hqn) v₀)) :
    2 ^ ⌊((1 - paleyLambda q) ^ 2 * (((q - 1) / 2 : ℕ) : ℝ) / 324) * (q : ℝ)⌋₊ ≤ p.size := by
  have hd : 0 < (q - 1) / 2 := by omega
  have hdn : (q - 1) / 2 + 1 < Secp256k1.n := by omega
  have hcard : Fintype.card { P : Secp256k1.Subgroup // P ∈ secp256k1VertexSet q } = q := by
    rw [Fintype.card_congr (secp256k1VertexEquiv q hqn).symm, ZMod.card]
  have hN :
      9 * ((((q - 1) / 2 : ℕ) : ℝ) + 2) ≤
        (1 - paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) *
          (Fintype.card { P : Secp256k1.Subgroup // P ∈ secp256k1VertexSet q } : ℝ) := by
    rw [hcard]
    exact paley_size_threshold hq4 hq17
  have h := secp256k1_expander_tseitin_dag_size_lower
    (secp256k1LabeledPaley_isSpectralExpander q hq4 hqn) hd (paleyLambda_lt_one hq4) hdn v₀ hN p
  rwa [hcard] at h

/-- Unconditional general-DAG Resolution size floor directly on the full `Secp256k1.Subgroup`
Paley Cayley expander (`|V| = Secp256k1.n`, `d = (n - 1) / 2`, `λ < 2⁻¹²⁷`). -/
theorem secp256k1_paley_cayley_tseitin_dag_size_lower (v₀ : Secp256k1.Subgroup)
    (p : ResProof (secp256k1ExpanderCNF secp256k1PaleyCayley v₀)) :
    2 ^ ⌊((1 - paleyLambda Secp256k1.n) ^ 2 * (((Secp256k1.n - 1) / 2 : ℕ) : ℝ) / 324) *
        (Secp256k1.n : ℝ)⌋₊ ≤ p.size := by
  have hn17 : 17 ≤ Secp256k1.n :=
    le_trans (by norm_num : 17 ≤ 2 ^ 255) Secp256k1.n_bit_bounds.1
  have hd : 0 < (Secp256k1.n - 1) / 2 := by omega
  have hdn : (Secp256k1.n - 1) / 2 + 1 < Secp256k1.n := by omega
  have hN :
      9 * ((((Secp256k1.n - 1) / 2 : ℕ) : ℝ) + 2) ≤
        (1 - paleyLambda Secp256k1.n) * (((Secp256k1.n - 1) / 2 : ℕ) : ℝ) *
          (Fintype.card Secp256k1.Subgroup : ℝ) := by
    rw [Secp256k1.card_subgroup]
    exact paley_size_threshold secp256k1_n_mod_four hn17
  have h := secp256k1_expander_tseitin_dag_size_lower secp256k1PaleyCayley_isSpectralExpander
    hd (paleyLambda_lt_one secp256k1_n_mod_four) hdn v₀ hN p
  rwa [Secp256k1.card_subgroup] at h

/-- General `secp256k1` Cayley-expander point-sum Tseitin floor: any `d`-regular Cayley expander
on `Secp256k1.Subgroup` with spectral gap `λ < 1` forces `2^(Ω((1 - λ)² d n))` DAG Resolution size. -/
theorem secp256k1_cayley_tseitin_dag_size_lower
    (S : Finset Secp256k1.Subgroup) (h0 : (0 : Secp256k1.Subgroup) ∉ S)
    (hsym : ∀ s ∈ S, -s ∈ S) (hS : 0 < S.card) (hSn : S.card + 1 < Secp256k1.n)
    {lam : ℝ} (hG : IsSpectralExpander (secp256k1CayleyGraph S h0 hsym) lam)
    (hlam : lam < 1)
    (hN : 9 * ((S.card : ℝ) + 2) ≤ (1 - lam) * (S.card : ℝ) * (Secp256k1.n : ℝ))
    (v₀ : Secp256k1.Subgroup)
    (p : ResProof (secp256k1ExpanderCNF (secp256k1CayleyGraph S h0 hsym) v₀)) :
    2 ^ ⌊((1 - lam) ^ 2 * (S.card : ℝ) / 324) * (Secp256k1.n : ℝ)⌋₊ ≤ p.size := by
  have h := secp256k1_expander_tseitin_dag_size_lower hG hS hlam hSn v₀
    (by rwa [Secp256k1.card_subgroup]) p
  rwa [Secp256k1.card_subgroup] at h

end ExpanderTseitinResolution

end RhoFloor.ExpanderSpectralFloor
