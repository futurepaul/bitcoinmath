module

public import RhoFloor.GateElimSharp
public import RhoFloor.AC0ECBridge
public import Mathlib.Data.Fintype.Perm

/-!
# Trivalent Bit-Tensor Networks, Monoidal Gauge Duality, Routing Floors & `secp256k1` Pullback

This module integrates three exact, zero-`sorry` formal engines over `Cslib` Boolean circuits,
arbitrary commutative rings `K` (instantiated on both `𝔽₂ = ZMod 2` and Bitcoin's
`𝔽_p = ZMod Secp256k1.p`), and Bitcoin's `secp256k1` prime-order subgroup:

1. **Part 1 — Exact Trivalent Bit-Tensor Network Model (`TrivalentBitNet K`) & Linear Compiler:**
   * Formalizes `BitTensor K u := (Fin u → Bool) → K` and `TrivalentBitNet K extCount`
     (vertices of arity `≤ 3`, every internal wire paired by **exact** incidence `2`, every
     exterior bit attached to at most `1` vertex leg), with exact contraction `evalNet`,
     `netSize`, `netVolume`, and sharp trivalency volume bounds
     `two_mul_netVolume_le_five_mul_netSize` and `netVolume_le_four_mul_size`.
   * Compiles EVERY multi-output `Cslib` `BoolCircuit n m` (`.const`, `.not`, `.and`, `.or`,
     arbitrary depth, arbitrary fan-out) into a `TrivalentBitNet K (n + m)` using exact 0-1 gate
     tables and binary trivalent equality-copy trees `δ(a = b = c)` (`boolCircuit_to_trivalentBitNet`).
   * Proves characteristic-free exact soundness (`boolCircuit_to_trivalentBitNet_sound`):
     `(boolCircuit_to_trivalentBitNet K C).evalNet (Fin.append x y) = if y = evalBool C x then 1 else 0`
     over EVERY commutative ring `K` (including `ZMod 2` and `ZMod Secp256k1.p`), with explicit
     linear vertex/wire/volume bounds (`boolCircuit_to_trivalentBitNet_size_linear`).
   * Provides output-pinning `pinLastBit` and single-output compilation `boolCircuit1_to_trivalentBitNet`
     plus direct `ZMod 2` and `ZMod Secp256k1.p` instantiations
     (`boolCircuit_to_f2_trivalentNet`, `secp256k1_boolCircuit_to_fp_trivalentNet`).

2. **Part 2 — Monoidal Tensor-Cover Gauge Duality & Metric Wire-Contraction Routing Bounds:**
   * Ports the abstract monoidal tensor-cover gauge engine (`Cover`, `IsPre`, `Keeps`,
     `le_iInf_add`, `isPre_iInf`, `keeps_iInf`, `IsPre.pow_le`, `IsPre.rad`, `IsPre.mem_rad`,
     `IsPre.mem_rad_of_lt`, `IsPre.prod_bound`) from `Ov/Duality/Abstract.lean` to Lean 4.36.0.
   * Formalizes finite pseudometric/spectral-space distances `FiniteMetric V` and edge-disjoint
     multigraph routing paths (`IsWalk`, `EdgeDisjointRouting`), proving the per-permutation
     **Subadditive Metric Wire-Contraction Lower Bound (`wire_contraction_metric_lower_bound`)**:
     `∑ i, d (in_i) (out_{π(i)}) ≤ ∑ e, d e.1 e.2`,
     and averaging over any permutation distribution `μ` to yield OpenAI's exact
     **Uniform-Destination Routing Lower Bound (`uniform_demand_edge_lower_bound`)**:
     if `𝔼_α[d] ≤ 1` and `𝔼_μ[d] ≥ Δ`, then `r · Δ ≤ |E|` (and `r · (c √(log q)) ≤ |E|`
     under a port-free Hadamard spectral separation `Δ = c √(log q)`).

3. **Part 3 — Characteristic-Free `Tag(h, h)` → Two-Call `D_w` Identity & `secp256k1` Batch
   Public-Key Distinctness Pullback:**
   * Formalizes the list distinctness tensor `listDistinctTensor K w` (`2^w` words of `2w` bits)
     and the tagged-permutation tensor `taggedPermTensor K h` (`N = 2^h` records `(j_i, x_i)` and
     target payloads `y_j`).
   * Proves OpenAI's exact characteristic-free algebraic identity from `list.tex`
     (`taggedPerm_eq_signed_distinctness_product`) in **EVERY** commutative ring `K` (including
     `ZMod 2` and `ZMod Secp256k1.p`):
     `Tag(h, h) = D_{h+1}(tagCheck) · ∑_b (-1)^{|b|} D_{h+1}(payloadCheck b)`.
   * Using `AC0Floor.encodeCompressedSecp_injOn` and `Secp256k1.n_bit_bounds` (`2^255 ≤ n`),
     proves unconditionally for every `w ≤ 120` that any `Cslib` `BoolCircuit` testing pairwise
     distinctness of `2^w` compressed 257-bit `secp256k1` public keys (batch Taproot/UTXO
     duplicate-key screening) embeds `listDistinctTensor K w` via the injective encoding
     `u ↦ encodeCompressedSecp (decodeNat u + 1)` and compiles to a linear-volume
     `TrivalentBitNet K` over both `𝔽₂` and `𝔽_p`
     (`secp256k1_batch_pubkey_distinctness_embeds_Dw`), and when valid on all 257-bit key
     bitstrings restricts with at most +1 gate via `GateElimFloor.boolCircuit_substPosConst`
     directly to a `TrivalentBitNet K (2^w * (2 * w))` computing `listDistinctTensor K w`
     (`secp256k1_bitstring_distinctness_to_Dw_trivalentNet`).

## Scope & Integrity Note

OpenAI's uniform-destination routing lower bound (`lem:uniform-demand`, formalized here as
`wire_contraction_metric_lower_bound` / `uniform_demand_edge_lower_bound`) applies to
**multi-key / keyed routing** problems where each input bit is routed across `q ≥ 2` destinations
determined by runtime tags or keys — such as `Tag(h, h)` and batch `secp256k1` public-key
distinctness (`D_w` via the two-call reduction). By contrast, **single-instance fixed-permutation**
`secp256k1` ECDLP (`P ↦ k` on a single 257/513-bit key) has a fixed input-output bijection without
runtime key-controlled routing and does **not** by itself trigger `lem:uniform-demand` unless
embedded into a keyed or multi-instance batch routing family.
-/

@[expose] public section

namespace RhoFloor.BitTensorGauge

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp

/-! ## Part 1. Exact Trivalent Bit-Tensor Network Model & `Cslib` `BoolCircuit` Compiler -/

/-- A bit tensor of arity `u` over a commutative ring `K`: a table `{0,1}^u → K`. -/
abbrev BitTensor (K : Type*) (u : ℕ) : Type _ :=
  (Fin u → Bool) → K

/-- Reference to either an exterior bit (`Sum.inl`) or an internal wire (`Sum.inr`). -/
abbrev NetWire (extCount intCount : ℕ) : Type :=
  Fin extCount ⊕ Fin intCount

/-- A vertex in a trivalent bit-tensor network: arity `≤ 3`, legs attached to exterior bits
or internal wires, and a `BitTensor K arity` table. -/
structure TrivalentVertex (K : Type*) (extCount intCount : ℕ) where
  arity : ℕ
  arity_le_three : arity ≤ 3
  legs : Fin arity → NetWire extCount intCount
  table : BitTensor K arity

/-- Number of vertex legs attached to wire `w` across a vertex list. -/
def wireIncidence {K : Type*} {extCount intCount : ℕ}
    (vertices : List (TrivalentVertex K extCount intCount))
    (w : NetWire extCount intCount) : ℕ :=
  (vertices.map fun v => (Finset.univ.filter fun j : Fin v.arity => v.legs j = w).card).sum

/-- A concrete trivalent bit-tensor network over `K` with `extCount` exterior bits and
`intCount` internal wires. Every vertex has arity `≤ 3`, every internal wire pairs exactly
two vertex legs, and every exterior bit is attached to at most one vertex leg. -/
structure TrivalentBitNet (K : Type*) (extCount : ℕ) where
  intCount : ℕ
  vertices : List (TrivalentVertex K extCount intCount)
  int_paired : ∀ w : Fin intCount, wireIncidence vertices (.inr w) = 2
  ext_atMostOne : ∀ e : Fin extCount, wireIncidence vertices (.inl e) ≤ 1

/-- Read the Boolean bit on a wire under exterior bits `x` and internal assignment `assign`. -/
def readWire {extCount intCount : ℕ} (x : Fin extCount → Bool) (assign : Fin intCount → Bool) :
    NetWire extCount intCount → Bool
  | .inl e => x e
  | .inr w => assign w

/-- Evaluate a trivalent bit-tensor network on exterior bits `x : Fin extCount → Bool` by
multiplying all vertex tables and contracting (summing) over all internal wire assignments. -/
def TrivalentBitNet.evalNet {K : Type*} [CommRing K] {extCount : ℕ} (N : TrivalentBitNet K extCount)
    (x : Fin extCount → Bool) : K :=
  ∑ assign : Fin N.intCount → Bool,
    (N.vertices.map fun v => v.table (fun j => readWire x assign (v.legs j))).prod

/-- Top-level alias for `TrivalentBitNet.evalNet`. -/
abbrev evalNet {K : Type*} [CommRing K] {extCount : ℕ} (N : TrivalentBitNet K extCount)
    (x : Fin extCount → Bool) : K :=
  N.evalNet x

/-- Size of a trivalent bit-tensor network: vertex count plus exterior bit count. -/
def netSize {K : Type*} {extCount : ℕ} (N : TrivalentBitNet K extCount) : ℕ :=
  N.vertices.length + extCount

/-- Volume of a trivalent bit-tensor network: vertices plus all wires (internal and exterior). -/
def netVolume {K : Type*} {extCount : ℕ} (N : TrivalentBitNet K extCount) : ℕ :=
  N.vertices.length + N.intCount + extCount

theorem netSize_le_netVolume {K : Type*} {extCount : ℕ} (N : TrivalentBitNet K extCount) :
    netSize N ≤ netVolume N := by
  unfold netSize netVolume
  omega

private theorem sum_wireIncidence_eq_sum_arity {K : Type*} {extCount intCount : ℕ}
    (vertices : List (TrivalentVertex K extCount intCount)) :
    ∑ w : NetWire extCount intCount, wireIncidence vertices w =
      (vertices.map TrivalentVertex.arity).sum := by
  induction vertices with
  | nil => simp [wireIncidence]
  | cons v rest ih =>
      have hsplit : ∀ w, wireIncidence (v :: rest) w =
          (Finset.univ.filter fun j : Fin v.arity => v.legs j = w).card + wireIncidence rest w := by
        intro w; rfl
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
      congr 1
      have hfib := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin v.arity)))
        (t := (Finset.univ : Finset (NetWire extCount intCount)))
        (g := v.legs)
      simpa using hfib

private theorem sum_arity_le_three_mul_length {K : Type*} {extCount intCount : ℕ}
    (vertices : List (TrivalentVertex K extCount intCount)) :
    (vertices.map TrivalentVertex.arity).sum ≤ 3 * vertices.length := by
  induction vertices with
  | nil => simp
  | cons v rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hv : v.arity ≤ 3 := v.arity_le_three
      omega

/-- By trivalency (`arity ≤ 3`) and binary internal wire pairing (`incidence = 2`),
`2 * intCount ≤ 3 * vertices.length`. -/
theorem two_mul_intCount_le_three_mul_vertices {K : Type*} {extCount : ℕ}
    (N : TrivalentBitNet K extCount) :
    2 * N.intCount ≤ 3 * N.vertices.length := by
  have htot := sum_wireIncidence_eq_sum_arity N.vertices
  have hsum_split :
      (∑ w : NetWire extCount N.intCount, wireIncidence N.vertices w) =
        (∑ e : Fin extCount, wireIncidence N.vertices (.inl e)) +
        (∑ w : Fin N.intCount, wireIncidence N.vertices (.inr w)) := by
    rw [Fintype.sum_sum_type]
  have hint : (∑ w : Fin N.intCount, wireIncidence N.vertices (.inr w)) = 2 * N.intCount := by
    simp [N.int_paired, Nat.mul_comm]
  have harity := sum_arity_le_three_mul_length N.vertices
  omega

/-- Sharp trivalency comparison: `2 * netVolume N ≤ 5 * netSize N`. -/
theorem two_mul_netVolume_le_five_mul_netSize {K : Type*} {extCount : ℕ}
    (N : TrivalentBitNet K extCount) :
    2 * netVolume N ≤ 5 * netSize N := by
  have h := two_mul_intCount_le_three_mul_vertices N
  unfold netVolume netSize
  omega

/-- Trivalency volume bound: `netVolume N ≤ 3 * netSize N`. -/
theorem netVolume_le_three_mul_netSize {K : Type*} {extCount : ℕ}
    (N : TrivalentBitNet K extCount) :
    netVolume N ≤ 3 * netSize N := by
  have h := two_mul_netVolume_le_five_mul_netSize N
  omega

/-- Trivalency volume bound: `netVolume N ≤ 4 * netSize N`. -/
theorem netVolume_le_four_mul_size {K : Type*} {extCount : ℕ}
    (N : TrivalentBitNet K extCount) :
    netVolume N ≤ 4 * netSize N := by
  have h := netVolume_le_three_mul_netSize N
  omega

/-! ### Part 1B. Indexed Internal-Wire Reindexing & `BoolCircuit` → `TrivalentBitNet K` Compiler -/

/-- Auxiliary trivalent vertex indexed over an arbitrary finite internal-wire type `ι`. -/
structure IndexedVertex (K : Type*) (extCount : ℕ) (ι : Type*) where
  arity : ℕ
  arity_le_three : arity ≤ 3
  legs : Fin arity → Fin extCount ⊕ ι
  table : BitTensor K arity

/-- Wire incidence for an `IndexedVertex` list. -/
def idxWireIncidence {K : Type*} {extCount : ℕ} {ι : Type*} [DecidableEq ι]
    (vertices : List (IndexedVertex K extCount ι)) (w : Fin extCount ⊕ ι) : ℕ :=
  (vertices.map fun v => (Finset.univ.filter fun j : Fin v.arity => v.legs j = w).card).sum

private theorem idxWireIncidence_nil {K : Type*} {extCount : ℕ} {ι : Type*} [DecidableEq ι]
    (w : Fin extCount ⊕ ι) :
    idxWireIncidence ([] : List (IndexedVertex K extCount ι)) w = 0 := rfl

private theorem idxWireIncidence_append {K : Type*} {extCount : ℕ} {ι : Type*} [DecidableEq ι]
    (L₁ L₂ : List (IndexedVertex K extCount ι)) (w : Fin extCount ⊕ ι) :
    idxWireIncidence (L₁ ++ L₂) w = idxWireIncidence L₁ w + idxWireIncidence L₂ w := by
  simp [idxWireIncidence, List.map_append, List.sum_append]

private theorem idxWireIncidence_flatMap {K : Type*} {extCount : ℕ} {ι α : Type*} [DecidableEq ι]
    (L : List α) (f : α → List (IndexedVertex K extCount ι)) (w : Fin extCount ⊕ ι) :
    idxWireIncidence (L.flatMap f) w = (L.map fun a => idxWireIncidence (f a) w).sum := by
  induction L with
  | nil => simp [idxWireIncidence]
  | cons a rest ih =>
      simp only [List.flatMap_cons, idxWireIncidence_append, List.map_cons, List.sum_cons, ih]

/-- Reindex an `IndexedVertex` network over `[Fintype ι]` into a canonical `TrivalentBitNet`
indexed by `Fin (Fintype.card ι)`. -/
noncomputable def reindexToTrivalentBitNet {K : Type*} {extCount : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (vertices : List (IndexedVertex K extCount ι))
    (hint : ∀ w : ι, idxWireIncidence vertices (.inr w) = 2)
    (hext : ∀ e : Fin extCount, idxWireIncidence vertices (.inl e) ≤ 1) :
    TrivalentBitNet K extCount :=
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  { intCount := Fintype.card ι
    vertices := vertices.map fun v =>
      { arity := v.arity
        arity_le_three := v.arity_le_three
        legs := fun j => Sum.map id e (v.legs j)
        table := v.table }
    int_paired := fun k => by
      have hcard : ∀ v : IndexedVertex K extCount ι,
          (Finset.univ.filter fun j : Fin v.arity => Sum.map id e (v.legs j) = .inr k).card =
            (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inr (e.symm k)).card := by
        intro v
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases h : v.legs j with
        | inl _ => simp
        | inr w =>
            simp only [Sum.map_inr, Sum.inr.injEq]
            exact e.eq_symm_apply.symm
      unfold wireIncidence
      rw [List.map_map]
      have hfun : (fun v : IndexedVertex K extCount ι =>
            (Finset.univ.filter fun j : Fin v.arity => Sum.map id e (v.legs j) = .inr k).card) =
          (fun v : IndexedVertex K extCount ι =>
            (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inr (e.symm k)).card) := by
        funext v; exact hcard v
      change (vertices.map (fun v : IndexedVertex K extCount ι =>
        (Finset.univ.filter fun j : Fin v.arity => Sum.map id e (v.legs j) = .inr k).card)).sum = 2
      rw [hfun]
      exact hint (e.symm k)
    ext_atMostOne := fun i => by
      have hcard : ∀ v : IndexedVertex K extCount ι,
          (Finset.univ.filter fun j : Fin v.arity => Sum.map id e (v.legs j) = .inl i).card =
            (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inl i).card := by
        intro v
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases v.legs j <;> simp
      unfold wireIncidence
      rw [List.map_map]
      have hfun : (fun v : IndexedVertex K extCount ι =>
            (Finset.univ.filter fun j : Fin v.arity => Sum.map id e (v.legs j) = .inl i).card) =
          (fun v : IndexedVertex K extCount ι =>
            (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inl i).card) := by
        funext v; exact hcard v
      change (vertices.map (fun v : IndexedVertex K extCount ι =>
        (Finset.univ.filter fun j : Fin v.arity => Sum.map id e (v.legs j) = .inl i).card)).sum ≤ 1
      rw [hfun]
      exact hext i }

private theorem wireIncidence_reindex_ext {K : Type*} {extCount : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (vertices : List (IndexedVertex K extCount ι))
    (hint : ∀ w : ι, idxWireIncidence vertices (.inr w) = 2)
    (hext : ∀ e : Fin extCount, idxWireIncidence vertices (.inl e) ≤ 1)
    (i : Fin extCount) :
    wireIncidence (reindexToTrivalentBitNet vertices hint hext).vertices (.inl i) =
      idxWireIncidence vertices (.inl i) := by
  unfold reindexToTrivalentBitNet wireIncidence idxWireIncidence
  dsimp only
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  dsimp only [Function.comp_apply]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases v.legs j <;> simp

private theorem evalNet_reindex {K : Type*} [CommRing K] {extCount : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (vertices : List (IndexedVertex K extCount ι))
    (hint : ∀ w : ι, idxWireIncidence vertices (.inr w) = 2)
    (hext : ∀ e : Fin extCount, idxWireIncidence vertices (.inl e) ≤ 1)
    (x : Fin extCount → Bool) :
    (reindexToTrivalentBitNet vertices hint hext).evalNet x =
      ∑ assign : ι → Bool,
        (vertices.map fun v => v.table (fun j => Sum.elim x assign (v.legs j))).prod := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eqAssign : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) :=
    Equiv.arrowCongr e.symm (Equiv.refl Bool)
  unfold TrivalentBitNet.evalNet reindexToTrivalentBitNet
  dsimp only
  rw [← Equiv.sum_comp eqAssign.symm]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  dsimp only [Function.comp_apply]
  congr 1
  funext j
  cases hw : v.legs j with
  | inl i => rfl
  | inr w =>
      simp only [Sum.map_inr, readWire, Sum.elim_inr, eqAssign]
      change assign (e.symm (e w)) = assign w
      rw [e.symm_apply_apply]

private theorem sum_map_finRange {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [← hto, List.sum_toFinset _ (List.nodup_finRange n)]

private theorem list_sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ]
    (L : List α) (f : α → List β) (g : β → γ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Every consumer slot in a `Cslib` `BoolCircuit n m`: either an argument slot `(u, idx)` of
some gate `u`, or a designated circuit output `j : Fin m`. -/
abbrev CircuitConsumer {n m : ℕ} (C : BoolCircuit n m) : Type :=
  (Σ u : Fin C.size, Fin (Boolean.signature.Arity (C.program.lines u).op)) ⊕ Fin m

/-- The circuit wire (`Wire n C.size`) read by consumer slot `c`. -/
def consumerSource {n m : ℕ} (C : BoolCircuit n m) : CircuitConsumer C → Wire n C.size
  | .inl ⟨u, idx⟩ => (C.program.lines u).wires idx
  | .inr j => C.outputs j

/-- Canonical duplicate-free list of all consumer slots in `C`. -/
def allConsumers {n m : ℕ} (C : BoolCircuit n m) : List (CircuitConsumer C) :=
  ((List.finRange C.size).flatMap fun u =>
    (List.finRange (Boolean.signature.Arity (C.program.lines u).op)).map fun idx =>
      Sum.inl ⟨u, idx⟩) ++
  ((List.finRange m).map Sum.inr)

/-- Canonical duplicate-free list of consumers reading source wire `s : Wire n C.size`. -/
def consumers {n m : ℕ} (C : BoolCircuit n m) (s : Wire n C.size) : List (CircuitConsumer C) :=
  (allConsumers C).filter fun c => decide (consumerSource C c = s)

private theorem mem_allConsumers {n m : ℕ} (C : BoolCircuit n m) (c : CircuitConsumer C) :
    c ∈ allConsumers C := by
  unfold allConsumers
  cases c with
  | inl ui =>
      rcases ui with ⟨u, idx⟩
      rw [List.mem_append]
      left
      rw [List.mem_flatMap]
      exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩⟩
  | inr j =>
      rw [List.mem_append]
      right
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

private theorem allConsumers_nodup {n m : ℕ} (C : BoolCircuit n m) :
    (allConsumers C).Nodup := by
  unfold allConsumers
  rw [List.nodup_append]
  refine ⟨?_, (List.nodup_finRange m).map (fun _ _ h => Sum.inr.inj h), ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · exact (List.nodup_finRange _).map fun a b h => by
        have h' := Sum.inl.inj h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
    · exact (List.nodup_finRange C.size).imp fun {u₁ u₂} hne c hc₁ hc₂ => by
        rcases List.mem_map.mp hc₁ with ⟨i₁, _, rfl⟩
        rcases List.mem_map.mp hc₂ with ⟨i₂, _, heq⟩
        have hsig := Sum.inl.inj heq
        exact hne (congrArg Sigma.fst hsig).symm
  · intro a ha b hb hab
    rcases List.mem_flatMap.mp ha with ⟨u, _, hc⟩
    rcases List.mem_map.mp hc with ⟨idx, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    cases hab

private theorem consumers_nodup {n m : ℕ} (C : BoolCircuit n m) (s : Wire n C.size) :
    (consumers C s).Nodup :=
  (allConsumers_nodup C).filter _

private theorem mem_consumers_iff {n m : ℕ} (C : BoolCircuit n m) (s : Wire n C.size)
    (c : CircuitConsumer C) :
    c ∈ consumers C s ↔ consumerSource C c = s := by
  simp [consumers, mem_allConsumers]

private theorem allConsumers_length {n m : ℕ} (C : BoolCircuit n m) :
    (allConsumers C).length =
      (∑ u : Fin C.size, Boolean.signature.Arity (C.program.lines u).op) + m := by
  unfold allConsumers
  rw [List.length_append, List.length_flatMap, List.length_map, List.length_finRange]
  congr 1
  simp only [List.length_map, List.length_finRange]
  rw [sum_map_finRange]

private theorem sum_consumers_length {n m : ℕ} (C : BoolCircuit n m) :
    ∑ s : Wire n C.size, (consumers C s).length = (allConsumers C).length := by
  have h1 : ∀ s : Wire n C.size,
      (consumers C s).length =
        (Finset.univ.filter fun c : CircuitConsumer C => consumerSource C c = s).card := by
    intro s
    rw [← List.toFinset_card_of_nodup (consumers_nodup C s)]
    congr 1; ext c
    simp [mem_consumers_iff]
  simp_rw [h1]
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (CircuitConsumer C)))
    (t := (Finset.univ : Finset (Wire n C.size)))
    (g := consumerSource C)
  simp only [Finset.mem_univ, Finset.filter_true] at hfib
  rw [hfib, ← List.toFinset_card_of_nodup (allConsumers_nodup C)]
  congr 1; ext c
  simp [mem_allConsumers]

/-- Canonical duplicate-free list of all `n + C.size` wires (`Wire n C.size`). -/
def allWiresList (n g : ℕ) : List (Wire n g) :=
  ((List.finRange n).map Wire.input) ++ ((List.finRange g).map Wire.gate)

private theorem mem_allWiresList {n g : ℕ} (s : Wire n g) : s ∈ allWiresList n g := by
  unfold allWiresList
  cases s with
  | input i =>
      rw [List.mem_append]; left; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  | gate u =>
      rw [List.mem_append]; right; exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩

private theorem allWiresList_nodup (n g : ℕ) : (allWiresList n g).Nodup := by
  unfold allWiresList
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange n).map (fun _ _ h => Wire.input.inj h),
    (List.nodup_finRange g).map (fun _ _ h => Wire.gate.inj h), ?_⟩
  intro a ha b hb hab
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  rcases List.mem_map.mp hb with ⟨u, _, rfl⟩
  cases hab

private theorem list_sum_map_allWiresList {n g : ℕ} (f : Wire n g → ℕ) :
    ((allWiresList n g).map f).sum = ∑ s : Wire n g, f s := by
  have hto : (allWiresList n g).toFinset = Finset.univ := by
    ext s; simp [mem_allWiresList]
  rw [← hto, List.sum_toFinset _ (allWiresList_nodup n g)]

/-- Internal wires of the compiled trivalent network for `C : BoolCircuit n m`:
1. `inl u`: dedicated gate output wire for gate `u : Fin C.size`;
2. `inr (inl ⟨u, idx⟩)`: dedicated gate argument wire for gate `u`, argument `idx`;
3. `inr (inr ⟨s, k⟩)`: internal spine wires of the binary trivalent equality-copy tree for `s`. -/
abbrev CompiledWire {n m : ℕ} (C : BoolCircuit n m) : Type :=
  Fin C.size ⊕
    (Σ u : Fin C.size, Fin (Boolean.signature.Arity (C.program.lines u).op)) ⊕
    (Σ s : Wire n C.size, Fin ((consumers C s).length - 2))

def gateOutW {n m : ℕ} {C : BoolCircuit n m} (u : Fin C.size) :
    Fin (n + m) ⊕ CompiledWire C :=
  .inr (.inl u)

def gateArgW {n m : ℕ} {C : BoolCircuit n m} (u : Fin C.size)
    (idx : Fin (Boolean.signature.Arity (C.program.lines u).op)) :
    Fin (n + m) ⊕ CompiledWire C :=
  .inr (.inr (.inl ⟨u, idx⟩))

def fanMidW {n m : ℕ} {C : BoolCircuit n m} (s : Wire n C.size)
    (k : Fin ((consumers C s).length - 2)) :
    Fin (n + m) ⊕ CompiledWire C :=
  .inr (.inr (.inr ⟨s, k⟩))

def srcWire {n m : ℕ} {C : BoolCircuit n m} :
    Wire n C.size → Fin (n + m) ⊕ CompiledWire C
  | .input i => .inl (Fin.castAdd m i)
  | .gate u => gateOutW u

def targetWire {n m : ℕ} {C : BoolCircuit n m} :
    CircuitConsumer C → Fin (n + m) ⊕ CompiledWire C
  | .inl ⟨u, idx⟩ => gateArgW u idx
  | .inr j => .inl (Fin.natAdd n j)

private theorem srcWire_injective {n m : ℕ} {C : BoolCircuit n m} :
    Function.Injective (srcWire (C := C)) := by
  intro a b h
  cases a <;> cases b <;> simp only [srcWire, gateOutW] at h
  · exact congrArg Wire.input (Fin.castAdd_injective n m (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Wire.gate (Sum.inl.inj (Sum.inr.inj h))

private theorem targetWire_injective {n m : ℕ} {C : BoolCircuit n m} :
    Function.Injective (targetWire (C := C)) := by
  intro a b h
  cases a <;> cases b <;> simp only [targetWire, gateArgW] at h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
  · cases h
  · cases h
  · have hv := congrArg Fin.val (Sum.inl.inj h)
    simp only [Fin.val_natAdd] at hv
    exact congrArg Sum.inr (Fin.ext (by omega))

private theorem srcWire_ne_targetWire {n m : ℕ} {C : BoolCircuit n m}
    (s : Wire n C.size) (c : CircuitConsumer C) :
    srcWire (C := C) s ≠ targetWire c := by
  cases s <;> cases c <;> simp only [srcWire, targetWire, gateOutW, gateArgW] <;> intro h
  · cases h
  · have hv := congrArg Fin.val (Sum.inl.inj h)
    dsimp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  · cases h
  · cases h

private theorem srcWire_ne_fanMidW {n m : ℕ} {C : BoolCircuit n m}
    (s s' : Wire n C.size) (k : Fin ((consumers C s').length - 2)) :
    srcWire (C := C) s ≠ fanMidW s' k := by
  cases s <;> simp [srcWire, gateOutW, fanMidW]

private theorem targetWire_ne_fanMidW {n m : ℕ} {C : BoolCircuit n m}
    (c : CircuitConsumer C) (s' : Wire n C.size) (k : Fin ((consumers C s').length - 2)) :
    targetWire c ≠ fanMidW s' k := by
  cases c <;> simp [targetWire, gateArgW, fanMidW]

private theorem boolean_arity_le_two (op : Boolean.Op) :
    Boolean.signature.Arity op ≤ 2 := by
  cases op <;> simp

/-- 1-ary sink/cap vertex with constant table `1` (caps fan-out-0 signals cleanly). -/
def cap1Vertex (K : Type*) [CommRing K] {extCount : ℕ} {ι : Type*} (w : Fin extCount ⊕ ι) :
    IndexedVertex K extCount ι where
  arity := 1
  arity_le_three := by decide
  legs := fun _ => w
  table := fun _ => 1

/-- 2-ary equality vertex `δ(a = b)` (buffers fan-out-1 signals cleanly). -/
def eq2Vertex (K : Type*) [CommRing K] {extCount : ℕ} {ι : Type*}
    (w₀ w₁ : Fin extCount ⊕ ι) : IndexedVertex K extCount ι where
  arity := 2
  arity_le_three := by decide
  legs := fun j => if j.val = 0 then w₀ else w₁
  table := fun a => if a 0 = a 1 then 1 else 0

/-- 3-ary trivalent equality-copy vertex `δ(a = b = c)`. -/
def eq3Vertex (K : Type*) [CommRing K] {extCount : ℕ} {ι : Type*}
    (w₀ w₁ w₂ : Fin extCount ⊕ ι) : IndexedVertex K extCount ι where
  arity := 3
  arity_le_three := by decide
  legs := fun j => if j.val = 0 then w₀ else if j.val = 1 then w₁ else w₂
  table := fun a => if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0

/-- Exact 0-1 trivalent gate vertex for gate `u : Fin C.size` of a `Cslib` `BoolCircuit`. -/
def gateVertex (K : Type*) [CommRing K] {n m : ℕ} (C : BoolCircuit n m) (u : Fin C.size) :
    IndexedVertex K (n + m) (CompiledWire C) where
  arity := Boolean.signature.Arity (C.program.lines u).op + 1
  arity_le_three := by
    have h := boolean_arity_le_two (C.program.lines u).op
    omega
  legs := Fin.lastCases (gateOutW u) (fun idx => gateArgW u idx)
  table := fun bits =>
    if bits (Fin.last _) =
        Boolean.interpretation (C.program.lines u).op (fun idx => bits idx.castSucc) then 1 else 0

/-- Binary trivalent equality-copy tree distributing source `s` to all its consumers in `C`. -/
def fanoutVertices (K : Type*) [CommRing K] {n m : ℕ} (C : BoolCircuit n m)
    (s : Wire n C.size) : List (IndexedVertex K (n + m) (CompiledWire C)) :=
  if h0 : (consumers C s).length = 0 then
    [cap1Vertex K (srcWire s)]
  else if h1 : (consumers C s).length = 1 then
    [eq2Vertex K (srcWire s) (targetWire ((consumers C s)[0]'(by omega)))]
  else
    (List.finRange ((consumers C s).length - 1)).map fun k =>
      let leg0 : Fin (n + m) ⊕ CompiledWire C :=
        if hk0 : k.val = 0 then srcWire s
        else fanMidW s ⟨k.val - 1, by omega⟩
      let leg1 : Fin (n + m) ⊕ CompiledWire C :=
        targetWire ((consumers C s)[k.val]'(by omega))
      let leg2 : Fin (n + m) ⊕ CompiledWire C :=
        if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
        else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega))
      eq3Vertex K leg0 leg1 leg2

/-- All compiled vertices for `C : BoolCircuit n m`: gate vertices followed by fan-out trees. -/
def compiledVertices (K : Type*) [CommRing K] {n m : ℕ} (C : BoolCircuit n m) :
    List (IndexedVertex K (n + m) (CompiledWire C)) :=
  ((List.finRange C.size).map (gateVertex K C)) ++
  ((allWiresList n C.size).flatMap (fanoutVertices K C))

private theorem gateVertex_incidence {K : Type*} [CommRing K] {n m : ℕ} (C : BoolCircuit n m)
    (u : Fin C.size) (w : Fin (n + m) ⊕ CompiledWire C) :
    (Finset.univ.filter fun j : Fin (gateVertex K C u).arity =>
      (gateVertex K C u).legs j = w).card =
      (if w = gateOutW u then 1 else 0) +
      (if ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op), w = gateArgW u idx then 1 else 0) := by
  let a := Boolean.signature.Arity (C.program.lines u).op
  have hlegs_inj : Function.Injective (gateVertex K C u).legs := by
    intro j₁ j₂ h
    cases j₁ using Fin.lastCases with
    | last =>
        cases j₂ using Fin.lastCases with
        | last => rfl
        | cast i₂ => simp [gateVertex, gateOutW, gateArgW] at h
    | cast i₁ =>
        cases j₂ using Fin.lastCases with
        | last => simp [gateVertex, gateOutW, gateArgW] at h
        | cast i₂ =>
            simp only [gateVertex, Fin.lastCases_castSucc, gateArgW, Sum.inr.injEq,
              Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
            rw [h]
  have hcard_le : (Finset.univ.filter fun j : Fin (gateVertex K C u).arity =>
      (gateVertex K C u).legs j = w).card =
      if ∃ j : Fin (gateVertex K C u).arity, (gateVertex K C u).legs j = w then 1 else 0 := by
    by_cases hex : ∃ j : Fin (gateVertex K C u).arity, (gateVertex K C u).legs j = w
    · rcases hex with ⟨j₀, hj₀⟩
      simp only [show ∃ j : Fin (gateVertex K C u).arity, (gateVertex K C u).legs j = w from ⟨j₀, hj₀⟩, ↓reduceIte]
      have hset : (Finset.univ.filter fun j : Fin (gateVertex K C u).arity =>
          (gateVertex K C u).legs j = w) = {j₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj => hlegs_inj (hj.trans hj₀.symm), fun hj => hj ▸ hj₀⟩
      rw [hset, Finset.card_singleton]
    · simp only [hex, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj; exact hex ⟨j, hj⟩
  rw [hcard_le]
  by_cases hout : w = gateOutW u
  · subst hout
    have hnoarg : ¬ ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
        gateOutW u = gateArgW u idx := by
      rintro ⟨idx, h⟩; simp [gateOutW, gateArgW] at h
    have hex : ∃ j : Fin (gateVertex K C u).arity, (gateVertex K C u).legs j = gateOutW u :=
      ⟨Fin.last (Boolean.signature.Arity (C.program.lines u).op), by
        dsimp only [gateVertex]; exact Fin.lastCases_last⟩
    simp only [hex, hnoarg, ↓reduceIte]
  · by_cases harg : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op), w = gateArgW u idx
    · rcases harg with ⟨idx, rfl⟩
      have hex : ∃ j : Fin (gateVertex K C u).arity, (gateVertex K C u).legs j = gateArgW u idx :=
        ⟨idx.castSucc, by dsimp only [gateVertex]; exact Fin.lastCases_castSucc idx⟩
      have harg' : ∃ idx' : Fin (Boolean.signature.Arity (C.program.lines u).op),
          gateArgW u idx = gateArgW u idx' := ⟨idx, rfl⟩
      simp only [hout, hex, harg', ↓reduceIte]
    · have hno : ¬ ∃ j : Fin (gateVertex K C u).arity, (gateVertex K C u).legs j = w := by
        rintro ⟨j, hj⟩
        cases j using Fin.lastCases with
        | last => exact hout (by simpa [gateVertex] using hj.symm)
        | cast idx => exact harg ⟨idx, by simpa [gateVertex] using hj.symm⟩
      simp only [hout, harg, hno, ↓reduceIte]

private theorem gateVertices_incidence {K : Type*} [CommRing K] {n m : ℕ} (C : BoolCircuit n m)
    (w : Fin (n + m) ⊕ CompiledWire C) :
    idxWireIncidence ((List.finRange C.size).map (gateVertex K C)) w =
      match w with
      | .inl _ => 0
      | .inr (.inl _) => 1
      | .inr (.inr (.inl _)) => 1
      | .inr (.inr (.inr _)) => 0 := by
  unfold idxWireIncidence
  rw [List.map_map]
  have hsum : ((List.finRange C.size).map
      ((fun v => (Finset.univ.filter fun j : Fin v.arity => v.legs j = w).card) ∘ gateVertex K C)).sum =
      (∑ u : Fin C.size, if w = gateOutW u then 1 else 0) +
      (∑ u : Fin C.size,
        if ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op), w = gateArgW u idx then 1 else 0) := by
    rw [sum_map_finRange, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => gateVertex_incidence C u w
  rw [hsum]
  cases w with
  | inl e =>
      simp [gateOutW, gateArgW]
  | inr cw =>
      rcases cw with u₀ | (⟨u₀, idx₀⟩ | ⟨s₀, k₀⟩)
      · dsimp only
        have h1 : (∑ u : Fin C.size, if (.inr (.inl u₀) : Fin (n + m) ⊕ CompiledWire C) = gateOutW u then 1 else 0) = 1 := by
          simp [gateOutW]
        have h2 : (∑ u : Fin C.size, if ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
            (.inr (.inl u₀) : Fin (n + m) ⊕ CompiledWire C) = gateArgW u idx then 1 else 0) = 0 := by
          simp [gateArgW]
        rw [h1, h2]
      · dsimp only
        have h1 : (∑ u : Fin C.size, if (.inr (.inr (.inl ⟨u₀, idx₀⟩)) : Fin (n + m) ⊕ CompiledWire C) = gateOutW u then 1 else 0) = 0 := by
          simp [gateOutW]
        have h2 : (∑ u : Fin C.size, if ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
            (.inr (.inr (.inl ⟨u₀, idx₀⟩)) : Fin (n + m) ⊕ CompiledWire C) = gateArgW u idx then 1 else 0) = 1 := by
          have heq : ∀ u : Fin C.size,
              (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                (.inr (.inr (.inl ⟨u₀, idx₀⟩)) : Fin (n + m) ⊕ CompiledWire C) = gateArgW u idx) ↔ u = u₀ := by
            intro u
            constructor
            · rintro ⟨idx, h⟩
              simp only [gateArgW, Sum.inr.injEq, Sum.inl.injEq] at h
              exact (congrArg Sigma.fst h).symm
            · rintro rfl; exact ⟨idx₀, rfl⟩
          simp [heq]
        rw [h1, h2]
      · simp [gateOutW, gateArgW]

private theorem cap1_incidence {K : Type*} [CommRing K] {extCount : ℕ} {ι : Type*} [DecidableEq ι]
    (a w : Fin extCount ⊕ ι) :
    (Finset.univ.filter fun j : Fin (cap1Vertex K a).arity => (cap1Vertex K a).legs j = w).card =
      if a = w then 1 else 0 := by
  rw [Finset.card_filter]
  change ∑ j : Fin 1, (if a = w then 1 else 0) = _
  rw [Fin.sum_univ_one]

private theorem eq2_incidence {K : Type*} [CommRing K] {extCount : ℕ} {ι : Type*} [DecidableEq ι]
    (a b w : Fin extCount ⊕ ι) :
    (Finset.univ.filter fun j : Fin (eq2Vertex K a b).arity => (eq2Vertex K a b).legs j = w).card =
      (if a = w then 1 else 0) + (if b = w then 1 else 0) := by
  rw [Finset.card_filter]
  change ∑ j : Fin 2, (if (if j.val = 0 then a else b) = w then 1 else 0) = _
  rw [Fin.sum_univ_two]
  simp

private theorem eq3_incidence {K : Type*} [CommRing K] {extCount : ℕ} {ι : Type*} [DecidableEq ι]
    (a b c w : Fin extCount ⊕ ι) :
    (Finset.univ.filter fun j : Fin (eq3Vertex K a b c).arity => (eq3Vertex K a b c).legs j = w).card =
      (if a = w then 1 else 0) + (if b = w then 1 else 0) + (if c = w then 1 else 0) := by
  rw [Finset.card_filter]
  change ∑ j : Fin 3, (if (if j.val = 0 then a else if j.val = 1 then b else c) = w then 1 else 0) = _
  rw [Fin.sum_univ_three]
  simp [add_assoc]

private theorem fanoutVertices_incidence {K : Type*} [CommRing K] {n m : ℕ} (C : BoolCircuit n m)
    (s : Wire n C.size) (w : Fin (n + m) ⊕ CompiledWire C) :
    idxWireIncidence (fanoutVertices K C s) w =
      (if w = srcWire s then 1 else 0) +
      (if ∃ c ∈ consumers C s, w = targetWire c then 1 else 0) +
      (if ∃ k : Fin ((consumers C s).length - 2), w = fanMidW s k then 2 else 0) := by
  have hLnod : (consumers C s).Nodup := consumers_nodup C s
  unfold fanoutVertices
  by_cases h0 : (consumers C s).length = 0
  · simp only [h0, ↓reduceDIte]
    have hLnil : consumers C s = [] := List.eq_nil_of_length_eq_zero h0
    have hnoC : ¬ ∃ c ∈ consumers C s, w = targetWire c := by simp [hLnil]
    have hnoK : ¬ ∃ k : Fin ((consumers C s).length - 2), w = fanMidW s k := by
      rintro ⟨k, _⟩; have := k.isLt; omega
    simp only [idxWireIncidence, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, cap1_incidence, hnoC, hnoK, ↓reduceIte]
    by_cases h : w = srcWire s <;> simp [h, eq_comm]
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : (consumers C s).length = 1
    · simp only [h1, ↓reduceDIte]
      have hnoK : ¬ ∃ k : Fin ((consumers C s).length - 2), w = fanMidW s k := by
        rintro ⟨k, _⟩; have := k.isLt; omega
      have hmem0 : ∀ c, c ∈ consumers C s ↔ c = (consumers C s)[0]'(by omega) := by
        intro c
        constructor
        · intro hc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hi0 : i = 0 := by omega
          subst hi0; rfl
        · rintro rfl; exact List.getElem_mem (by omega)
      have hexC : (∃ c ∈ consumers C s, w = targetWire c) ↔
          w = targetWire ((consumers C s)[0]'(by omega)) := by
        simp [hmem0]
      simp only [idxWireIncidence, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, eq2_incidence, hnoK, ↓reduceIte, hexC]
      congr 1
      · exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
      · exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    · simp only [h1, ↓reduceDIte]
      have hf2 : 2 ≤ (consumers C s).length := by omega
      unfold idxWireIncidence
      rw [List.map_map, sum_map_finRange]
      have hstep : ∀ k : Fin ((consumers C s).length - 1),
          (Finset.univ.filter fun j : Fin (eq3Vertex K
            (if hk0 : k.val = 0 then srcWire s else fanMidW s ⟨k.val - 1, by omega⟩)
            (targetWire ((consumers C s)[k.val]'(by omega)))
            (if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
             else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)))).arity =>
            (eq3Vertex K _ _ _).legs j = w).card =
          (if (if hk0 : k.val = 0 then srcWire s else fanMidW s ⟨k.val - 1, by omega⟩) = w then 1 else 0) +
          (if targetWire ((consumers C s)[k.val]'(by omega)) = w then 1 else 0) +
          (if (if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
               else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega))) = w then 1 else 0) :=
        fun k => eq3_incidence _ _ _ w
      simp_rw [Function.comp_apply, hstep, Finset.sum_add_distrib]
      have hsum0 :
          (∑ k : Fin ((consumers C s).length - 1),
            if (if hk0 : k.val = 0 then srcWire s else fanMidW s ⟨k.val - 1, by omega⟩) = w then 1 else 0) =
          (if w = srcWire s then 1 else 0) +
          (if ∃ r : Fin ((consumers C s).length - 2), w = fanMidW s r then 1 else 0) := by
        have h0eq :
            (∑ k : Fin ((consumers C s).length - 1),
              if (if hk0 : k.val = 0 then srcWire s else fanMidW s ⟨k.val - 1, by omega⟩) = w then 1 else 0) =
            (∑ k : Fin ((consumers C s).length - 1), if k.val = 0 ∧ srcWire s = w then 1 else 0) +
            (∑ k : Fin ((consumers C s).length - 1), if hk : k.val ≠ 0 ∧ (∀ h : k.val ≠ 0, fanMidW s ⟨k.val - 1, by omega⟩ = w) then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk0 : k.val = 0 <;> simp [hk0]
        rw [h0eq]
        congr 1
        · have hsing : ∀ k : Fin ((consumers C s).length - 1),
              (k.val = 0 ∧ srcWire s = w) ↔ (k = ⟨0, by omega⟩ ∧ w = srcWire s) := by
            intro k; simp [Fin.ext_iff, eq_comm]
          simp_rw [hsing]
          by_cases hw : w = srcWire s <;> simp [hw]
        · by_cases hr : ∃ r : Fin ((consumers C s).length - 2), w = fanMidW s r
          · rcases hr with ⟨r, rfl⟩
            simp only [show ∃ r' : Fin ((consumers C s).length - 2), fanMidW s r = fanMidW s r' from ⟨r, rfl⟩, ↓reduceIte]
            have huniq : ∀ k : Fin ((consumers C s).length - 1),
                (k.val ≠ 0 ∧ ∀ h : k.val ≠ 0, fanMidW s ⟨k.val - 1, by omega⟩ = fanMidW s r) ↔
                  k = ⟨r.val + 1, by omega⟩ := by
              intro k
              constructor
              · rintro ⟨hk0, hEq⟩
                have hEq' := hEq hk0
                simp only [fanMidW, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
                  Fin.ext_iff] at hEq'
                exact Fin.ext (by dsimp only; omega)
              · rintro rfl
                refine ⟨by dsimp only; omega, fun _ => ?_⟩
                congr 1
            simp [huniq]
          · simp only [hr, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnot : ¬ (k.val ≠ 0 ∧ ∀ h : k.val ≠ 0, fanMidW s ⟨k.val - 1, by omega⟩ = w) := by
              rintro ⟨hk0, hEq⟩; exact hr ⟨⟨k.val - 1, by omega⟩, (hEq hk0).symm⟩
            simp only [hnot, ↓reduceDIte]
      have hsum2 :
          (∑ k : Fin ((consumers C s).length - 1),
            if (if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
                else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega))) = w then 1 else 0) =
          (if ∃ r : Fin ((consumers C s).length - 2), w = fanMidW s r then 1 else 0) +
          (if w = targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)) then 1 else 0) := by
        have h2eq :
            (∑ k : Fin ((consumers C s).length - 1),
              if (if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
                  else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega))) = w then 1 else 0) =
            (∑ k : Fin ((consumers C s).length - 1),
              if hk : k.val < (consumers C s).length - 2 ∧ (∀ h : k.val < (consumers C s).length - 2, fanMidW s ⟨k.val, h⟩ = w) then 1 else 0) +
            (∑ k : Fin ((consumers C s).length - 1),
              if k.val = (consumers C s).length - 2 ∧ targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)) = w then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkl : k.val < (consumers C s).length - 2
          · have hne : k.val ≠ (consumers C s).length - 2 := by omega
            simp [hkl, hne]
          · have heq : k.val = (consumers C s).length - 2 := by omega
            simp [heq]
        rw [h2eq]
        congr 1
        · by_cases hr : ∃ r : Fin ((consumers C s).length - 2), w = fanMidW s r
          · rcases hr with ⟨r, rfl⟩
            simp only [show ∃ r' : Fin ((consumers C s).length - 2), fanMidW s r = fanMidW s r' from ⟨r, rfl⟩, ↓reduceIte]
            have huniq : ∀ k : Fin ((consumers C s).length - 1),
                (k.val < (consumers C s).length - 2 ∧ ∀ h : k.val < (consumers C s).length - 2, fanMidW s ⟨k.val, h⟩ = fanMidW s r) ↔
                  k = ⟨r.val, by omega⟩ := by
              intro k
              constructor
              · rintro ⟨hkl, hEq⟩
                have hEq' := hEq hkl
                simp only [fanMidW, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
                  Fin.ext_iff] at hEq'
                exact Fin.ext hEq'
              · rintro rfl
                refine ⟨r.isLt, fun _ => rfl⟩
            simp [huniq]
          · simp only [hr, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnot : ¬ (k.val < (consumers C s).length - 2 ∧ ∀ h : k.val < (consumers C s).length - 2, fanMidW s ⟨k.val, h⟩ = w) := by
              rintro ⟨hkl, hEq⟩; exact hr ⟨⟨k.val, hkl⟩, (hEq hkl).symm⟩
            simp only [hnot, ↓reduceDIte]
        · have hsing : ∀ k : Fin ((consumers C s).length - 1),
              (k.val = (consumers C s).length - 2 ∧ targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)) = w) ↔
                (k = ⟨(consumers C s).length - 2, by omega⟩ ∧ w = targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega))) := by
            intro k; simp [Fin.ext_iff, eq_comm]
          simp_rw [hsing]
          by_cases hw : w = targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)) <;> simp [hw]
      have hsum1_plus :
          (∑ k : Fin ((consumers C s).length - 1), if targetWire ((consumers C s)[k.val]'(by omega)) = w then 1 else 0) +
          (if w = targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)) then 1 else 0) =
          if ∃ c ∈ consumers C s, w = targetWire c then 1 else 0 := by
        by_cases hex : ∃ c ∈ consumers C s, w = targetWire c
        · rcases hex with ⟨c, hcL, rfl⟩
          simp only [show ∃ c' ∈ consumers C s, targetWire c = targetWire c' from ⟨c, hcL, rfl⟩, ↓reduceIte]
          obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hcL
          have huniq_idx : ∀ q (hq : q < (consumers C s).length),
              targetWire (consumers C s)[q] = targetWire (consumers C s)[p] ↔ q = p := by
            intro q hq
            constructor
            · intro hEq
              have hcc := targetWire_injective hEq
              exact (List.Nodup.getElem_inj_iff hLnod).mp hcc
            · rintro rfl; rfl
          by_cases hplast : p = (consumers C s).length - 1
          · subst hplast
            have hzero : (∑ k : Fin ((consumers C s).length - 1),
                if targetWire ((consumers C s)[k.val]'(by omega)) = targetWire (consumers C s)[(consumers C s).length - 1] then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : targetWire ((consumers C s)[k.val]'(by omega)) ≠ targetWire (consumers C s)[(consumers C s).length - 1] := by
                intro hEq; have := (huniq_idx k.val (by omega)).mp hEq; omega
              simp only [hne, ↓reduceIte]
            simp [hzero]
          · have hplt : p < (consumers C s).length - 1 := by omega
            have hne_last : targetWire (consumers C s)[p] ≠ targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)) := by
              intro hEq
              have := (huniq_idx ((consumers C s).length - 1) (by omega)).mp hEq.symm
              omega
            have hone : (∑ k : Fin ((consumers C s).length - 1),
                if targetWire ((consumers C s)[k.val]'(by omega)) = targetWire (consumers C s)[p] then 1 else 0) = 1 := by
              have heq : ∀ k : Fin ((consumers C s).length - 1),
                  (targetWire ((consumers C s)[k.val]'(by omega)) = targetWire (consumers C s)[p]) ↔ k = ⟨p, hplt⟩ := by
                intro k
                rw [huniq_idx k.val (by omega), Fin.ext_iff]
              simp [heq]
            simp [hone, hne_last]
        · simp only [hex, ↓reduceIte]
          have hzero : (∑ k : Fin ((consumers C s).length - 1), if targetWire ((consumers C s)[k.val]'(by omega)) = w then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : targetWire ((consumers C s)[k.val]'(by omega)) ≠ w := by
              intro hEq; exact hex ⟨(consumers C s)[k.val]'(by omega), List.getElem_mem (by omega), hEq.symm⟩
            simp only [hne, ↓reduceIte]
          have hlast : ¬ (w = targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega))) := by
            intro hEq
            exact hex ⟨(consumers C s)[(consumers C s).length - 1]'(by omega), List.getElem_mem (by omega), hEq⟩
          simp [hzero, hlast]
      rw [hsum0, hsum2]
      split_ifs at * <;> omega

private theorem allFanoutVertices_incidence {K : Type*} [CommRing K] {n m : ℕ} (C : BoolCircuit n m)
    (w : Fin (n + m) ⊕ CompiledWire C) :
    idxWireIncidence ((allWiresList n C.size).flatMap (fanoutVertices K C)) w =
      match w with
      | .inl _ => 1
      | .inr (.inl _) => 1
      | .inr (.inr (.inl _)) => 1
      | .inr (.inr (.inr _)) => 2 := by
  rw [idxWireIncidence_flatMap, list_sum_map_allWiresList]
  simp_rw [fanoutVertices_incidence]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Simplify each of the three sums by case-splitting on `w`.
  cases w with
  | inl e =>
      dsimp only
      by_cases he : e.val < n
      · -- Exterior input bit `Fin.castAdd m i = srcWire (.input i)`
        let i : Fin n := ⟨e.val, he⟩
        have he_eq : (.inl e : Fin (n + m) ⊕ CompiledWire C) = srcWire (.input i) :=
          congrArg Sum.inl (Fin.ext rfl)
        rw [he_eq]
        have h1 : (∑ s : Wire n C.size, if srcWire (C := C) (.input i) = srcWire s then 1 else 0) = 1 := by
          have : ∀ s : Wire n C.size, (srcWire (C := C) (.input i) = srcWire s) ↔ s = .input i := by
            intro s; exact ⟨fun h => (srcWire_injective h).symm, fun h => h ▸ rfl⟩
          simp [this]
        have h2 : (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, srcWire (C := C) (.input i) = targetWire c then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ ∃ c ∈ consumers C s, srcWire (C := C) (.input i) = targetWire c := by
            rintro ⟨c, _, hc⟩; exact srcWire_ne_targetWire (.input i) c hc
          simp only [hnot, ↓reduceIte]
        have h3 : (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), srcWire (C := C) (.input i) = fanMidW s k then 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ ∃ k : Fin ((consumers C s).length - 2), srcWire (C := C) (.input i) = fanMidW s k := by
            rintro ⟨k, hk⟩; exact srcWire_ne_fanMidW (.input i) s k hk
          simp only [hnot, ↓reduceIte]
        rw [h1, h2, h3]
      · -- Exterior output bit `Fin.natAdd n j = targetWire (.inr j)`
        let j : Fin m := ⟨e.val - n, by omega⟩
        have he_eq : (.inl e : Fin (n + m) ⊕ CompiledWire C) = targetWire (.inr j) := by
          simp only [targetWire, Sum.inl.injEq, Fin.ext_iff, Fin.val_natAdd, j]; omega
        rw [he_eq]
        have h1 : (∑ s : Wire n C.size, if targetWire (C := C) (.inr j) = srcWire s then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ (targetWire (C := C) (.inr j) = srcWire s) := fun h =>
            srcWire_ne_targetWire s (.inr j) h.symm
          simp only [hnot, ↓reduceIte]
        have h2 : (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, targetWire (C := C) (.inr j) = targetWire c then 1 else 0) = 1 := by
          have : ∀ s : Wire n C.size, (∃ c ∈ consumers C s, targetWire (C := C) (.inr j) = targetWire c) ↔ s = C.outputs j := by
            intro s
            constructor
            · rintro ⟨c, hc, hEq⟩
              have hcj := targetWire_injective hEq
              subst hcj
              exact ((mem_consumers_iff C s (.inr j)).mp hc).symm
            · rintro rfl
              exact ⟨.inr j, (mem_consumers_iff C (C.outputs j) (.inr j)).mpr rfl, rfl⟩
          simp [this]
        have h3 : (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), targetWire (C := C) (.inr j) = fanMidW s k then 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ ∃ k : Fin ((consumers C s).length - 2), targetWire (C := C) (.inr j) = fanMidW s k := by
            rintro ⟨k, hk⟩; exact targetWire_ne_fanMidW (.inr j) s k hk
          simp only [hnot, ↓reduceIte]
        rw [h1, h2, h3]
  | inr cw =>
      rcases cw with u₀ | (⟨u₀, idx₀⟩ | ⟨s₀, k₀⟩)
      · -- `gateOutW u₀ = srcWire (.gate u₀)`
        change (∑ s : Wire n C.size, if srcWire (C := C) (.gate u₀) = srcWire s then 1 else 0) +
          (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, srcWire (C := C) (.gate u₀) = targetWire c then 1 else 0) +
          (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), srcWire (C := C) (.gate u₀) = fanMidW s k then 2 else 0) = 1
        have h1 : (∑ s : Wire n C.size, if srcWire (C := C) (.gate u₀) = srcWire s then 1 else 0) = 1 := by
          have : ∀ s : Wire n C.size, (srcWire (C := C) (.gate u₀) = srcWire s) ↔ s = .gate u₀ := by
            intro s; exact ⟨fun h => (srcWire_injective h).symm, fun h => h ▸ rfl⟩
          simp [this]
        have h2 : (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, srcWire (C := C) (.gate u₀) = targetWire c then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ ∃ c ∈ consumers C s, srcWire (C := C) (.gate u₀) = targetWire c := by
            rintro ⟨c, _, hc⟩; exact srcWire_ne_targetWire (.gate u₀) c hc
          simp only [hnot, ↓reduceIte]
        have h3 : (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), srcWire (C := C) (.gate u₀) = fanMidW s k then 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ ∃ k : Fin ((consumers C s).length - 2), srcWire (C := C) (.gate u₀) = fanMidW s k := by
            rintro ⟨k, hk⟩; exact srcWire_ne_fanMidW (.gate u₀) s k hk
          simp only [hnot, ↓reduceIte]
        omega
      · -- `gateArgW u₀ idx₀ = targetWire (.inl ⟨u₀, idx₀⟩)`
        change (∑ s : Wire n C.size, if targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = srcWire s then 1 else 0) +
          (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = targetWire c then 1 else 0) +
          (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = fanMidW s k then 2 else 0) = 1
        have h1 : (∑ s : Wire n C.size, if targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = srcWire s then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ (targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = srcWire s) := fun h =>
            srcWire_ne_targetWire s (.inl ⟨u₀, idx₀⟩) h.symm
          simp only [hnot, ↓reduceIte]
        have h2 : (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = targetWire c then 1 else 0) = 1 := by
          have : ∀ s : Wire n C.size,
              (∃ c ∈ consumers C s, targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = targetWire c) ↔
                s = (C.program.lines u₀).wires idx₀ := by
            intro s
            constructor
            · rintro ⟨c, hc, hEq⟩
              have hcc := targetWire_injective hEq
              subst hcc
              exact ((mem_consumers_iff C s (.inl ⟨u₀, idx₀⟩)).mp hc).symm
            · rintro rfl
              exact ⟨.inl ⟨u₀, idx₀⟩, (mem_consumers_iff C _ (.inl ⟨u₀, idx₀⟩)).mpr rfl, rfl⟩
          simp [this]
        have h3 : (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = fanMidW s k then 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ ∃ k : Fin ((consumers C s).length - 2), targetWire (C := C) (.inl ⟨u₀, idx₀⟩) = fanMidW s k := by
            rintro ⟨k, hk⟩; exact targetWire_ne_fanMidW (.inl ⟨u₀, idx₀⟩) s k hk
          simp only [hnot, ↓reduceIte]
        omega
      · -- `fanMidW s₀ k₀`
        change (∑ s : Wire n C.size, if fanMidW s₀ k₀ = srcWire s then 1 else 0) +
          (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, fanMidW s₀ k₀ = targetWire c then 1 else 0) +
          (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), fanMidW s₀ k₀ = fanMidW s k then 2 else 0) = 2
        have h1 : (∑ s : Wire n C.size, if fanMidW s₀ k₀ = srcWire s then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ (fanMidW s₀ k₀ = srcWire s) := fun h => srcWire_ne_fanMidW s s₀ k₀ h.symm
          simp only [hnot, ↓reduceIte]
        have h2 : (∑ s : Wire n C.size, if ∃ c ∈ consumers C s, fanMidW s₀ k₀ = targetWire c then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ ∃ c ∈ consumers C s, fanMidW s₀ k₀ = targetWire c := by
            rintro ⟨c, _, hc⟩; exact targetWire_ne_fanMidW c s₀ k₀ hc.symm
          simp only [hnot, ↓reduceIte]
        have h3 : (∑ s : Wire n C.size, if ∃ k : Fin ((consumers C s).length - 2), fanMidW s₀ k₀ = fanMidW s k then 2 else 0) = 2 := by
          have : ∀ s : Wire n C.size,
              (∃ k : Fin ((consumers C s).length - 2), fanMidW s₀ k₀ = fanMidW s k) ↔ s = s₀ := by
            intro s
            constructor
            · rintro ⟨k, h⟩
              simp only [fanMidW, Sum.inr.injEq] at h
              exact (congrArg Sigma.fst h).symm
            · rintro rfl; exact ⟨k₀, rfl⟩
          simp [this]
        omega

theorem compiledVertices_int_paired {K : Type*} [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) (w : CompiledWire C) :
    idxWireIncidence (compiledVertices K C) (.inr w) = 2 := by
  unfold compiledVertices
  rw [idxWireIncidence_append, gateVertices_incidence, allFanoutVertices_incidence]
  rcases w with _ | (_ | _) <;> rfl

theorem compiledVertices_ext_exact {K : Type*} [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) (e : Fin (n + m)) :
    idxWireIncidence (compiledVertices K C) (.inl e) = 1 := by
  unfold compiledVertices
  rw [idxWireIncidence_append, gateVertices_incidence, allFanoutVertices_incidence]
  rfl

/-- **Exact `Cslib` `BoolCircuit` → `TrivalentBitNet K` Compiler:**
Compiles EVERY multi-output De Morgan Boolean circuit `C : BoolCircuit n m` (`.const`, `.not`,
`.and`, `.or`, arbitrary depth, arbitrary fan-out) into an exact trivalent bit-tensor network
over ANY commutative ring `K` with `n + m` exterior bits `(x, y)` (using exact 0-1 gate tables
and binary trivalent equality-copy trees `δ(a = b = c)`). -/
noncomputable def boolCircuit_to_trivalentBitNet (K : Type*) [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) : TrivalentBitNet K (n + m) :=
  reindexToTrivalentBitNet (compiledVertices K C)
    (compiledVertices_int_paired C)
    (fun e => le_of_eq (compiledVertices_ext_exact C e))

theorem boolCircuit_to_trivalentBitNet_ext_exact (K : Type*) [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) (e : Fin (n + m)) :
    wireIncidence (boolCircuit_to_trivalentBitNet K C).vertices (.inl e) = 1 := by
  unfold boolCircuit_to_trivalentBitNet
  rw [wireIncidence_reindex_ext]
  exact compiledVertices_ext_exact C e

/-! #### Soundness Proof of `boolCircuit_to_trivalentBitNet` (Characteristic-Free!) -/

private theorem list_prod_ite_one_zero {K : Type*} [CommRing K] {α : Type*}
    (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.map fun a => if P a then (1 : K) else 0).prod =
      if ∀ a ∈ L, P a then (1 : K) else 0 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      by_cases ha : P a <;> by_cases hr : ∀ b ∈ rest, P b <;> simp [ha, hr]

private theorem list_prod_map_flatMap {K : Type*} [CommRing K] {α β : Type*}
    (L : List α) (f : α → List β) (g : β → K) :
    ((L.flatMap f).map g).prod = (L.map fun a => ((f a).map g).prod).prod := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

private def wireSourceTag {n m : ℕ} {C : BoolCircuit n m} : CompiledWire C → Wire n C.size
  | .inl u => .gate u
  | .inr (.inl ⟨u, idx⟩) => (C.program.lines u).wires idx
  | .inr (.inr ⟨s, _⟩) => s

private def canonAssign {n m : ℕ} (C : BoolCircuit n m) (x : Fin n → Bool) :
    CompiledWire C → Bool :=
  fun w => C.program.trace Boolean.interpretation x (wireSourceTag w)

private theorem fanoutVertices_prod_eq_ite {K : Type*} [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) (s : Wire n C.size)
    (xy : Fin (n + m) → Bool) (assign : CompiledWire C → Bool) :
    ((fanoutVertices K C s).map fun v =>
        v.table (fun j => Sum.elim xy assign (v.legs j))).prod =
      if (∀ k : Fin ((consumers C s).length - 2),
            assign (.inr (.inr ⟨s, k⟩)) = Sum.elim xy assign (srcWire s)) ∧
         (∀ c ∈ consumers C s,
            Sum.elim xy assign (targetWire c) = Sum.elim xy assign (srcWire s))
      then (1 : K) else 0 := by
  set val : Fin (n + m) ⊕ CompiledWire C → Bool := Sum.elim xy assign
  unfold fanoutVertices
  by_cases h0 : (consumers C s).length = 0
  · simp only [h0, ↓reduceDIte]
    have hLnil : consumers C s = [] := List.eq_nil_of_length_eq_zero h0
    have hcond : (∀ k : Fin ((consumers C s).length - 2), assign (.inr (.inr ⟨s, k⟩)) = val (srcWire s)) ∧
        (∀ c ∈ consumers C s, val (targetWire c) = val (srcWire s)) := by
      refine ⟨fun k => by have := k.isLt; omega, fun c hc => by simp [hLnil] at hc⟩
    simp only [cap1Vertex, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    split_ifs with h
    · rfl
    · exact absurd hcond h
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : (consumers C s).length = 1
    · simp only [h1, ↓reduceDIte]
      have hmem0 : ∀ c, c ∈ consumers C s ↔ c = (consumers C s)[0]'(by omega) := by
        intro c
        constructor
        · intro hc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hi0 : i = 0 := by omega
          subst hi0; rfl
        · rintro rfl; exact List.getElem_mem (by omega)
      have hiff :
          (val (srcWire s) = val (targetWire ((consumers C s)[0]'(by omega)))) ↔
          ((∀ k : Fin ((consumers C s).length - 2), assign (.inr (.inr ⟨s, k⟩)) = val (srcWire s)) ∧
           (∀ c ∈ consumers C s, val (targetWire c) = val (srcWire s))) := by
        constructor
        · intro h
          exact ⟨fun k => by have := k.isLt; omega, fun c hc => by rw [(hmem0 c).mp hc, ← h]⟩
        · rintro ⟨_, hc⟩
          exact (hc ((consumers C s)[0]'(by omega)) (List.getElem_mem (by omega))).symm
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change (if val (srcWire s) = val (targetWire ((consumers C s)[0]'(by omega))) then (1 : K) else 0) = _
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    · simp only [h1, ↓reduceDIte]
      have hf2 : 2 ≤ (consumers C s).length := by omega
      rw [List.map_map]
      let stepP : Fin ((consumers C s).length - 1) → Prop := fun k =>
        val (if hk0 : k.val = 0 then srcWire s else fanMidW s ⟨k.val - 1, by omega⟩) =
          val (targetWire ((consumers C s)[k.val]'(by omega))) ∧
        val (targetWire ((consumers C s)[k.val]'(by omega))) =
          val (if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
               else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)))
      have hfun : ((fun v : IndexedVertex K (n + m) (CompiledWire C) =>
            v.table (fun j => val (v.legs j))) ∘
          fun k : Fin ((consumers C s).length - 1) =>
            eq3Vertex K
              (if hk0 : k.val = 0 then srcWire s else fanMidW s ⟨k.val - 1, by omega⟩)
              (targetWire ((consumers C s)[k.val]'(by omega)))
              (if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
               else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega)))) =
          fun k => if stepP k then (1 : K) else 0 := by
        funext k; rfl
      change ((List.finRange ((consumers C s).length - 1)).map _).prod = _
      rw [hfun, list_prod_ite_one_zero]
      have hiff :
          (∀ k ∈ List.finRange ((consumers C s).length - 1), stepP k) ↔
          ((∀ k : Fin ((consumers C s).length - 2), assign (.inr (.inr ⟨s, k⟩)) = val (srcWire s)) ∧
           (∀ c ∈ consumers C s, val (targetWire c) = val (srcWire s))) := by
        constructor
        · intro hall
          have hstep : ∀ k : Fin ((consumers C s).length - 1), stepP k := fun k => hall k (List.mem_finRange k)
          have hleg0 : ∀ (i : ℕ) (hi : i < (consumers C s).length - 1),
              val (if hk0 : i = 0 then srcWire s else fanMidW s ⟨i - 1, by omega⟩) =
                val (srcWire s) := by
            intro i
            induction i with
            | zero => intro _; simp
            | succ i ih =>
                intro hi
                have hi_prev : i < (consumers C s).length - 1 := by omega
                have hlt2 : i < (consumers C s).length - 2 := by omega
                have hprev := hstep ⟨i, hi_prev⟩
                have hprev0 := ih hi_prev
                have hprev2 : val (fanMidW s ⟨i, hlt2⟩) = val (srcWire s) := by
                  have := hprev.2
                  simp only [hlt2, ↓reduceDIte] at this
                  rw [← this, ← hprev.1, hprev0]
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel]
                exact hprev2
          refine ⟨fun r => ?_, fun c hc => ?_⟩
          · have hr1 : r.val < (consumers C s).length - 1 := by omega
            have hpr := hstep ⟨r.val, hr1⟩
            have hr0 := hleg0 r.val hr1
            have h2 := hpr.2
            simp only [r.isLt, ↓reduceDIte] at h2
            have hval : val (fanMidW s r) = val (srcWire s) := by
              rw [← h2, ← hpr.1, hr0]
            exact hval
          · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hc
            by_cases hplast : p = (consumers C s).length - 1
            · subst hplast
              have hlast : (consumers C s).length - 2 < (consumers C s).length - 1 := by omega
              have hpr := hstep ⟨(consumers C s).length - 2, hlast⟩
              have hr0 := hleg0 ((consumers C s).length - 2) hlast
              have h2 := hpr.2
              simp only [lt_self_iff_false, ↓reduceDIte] at h2
              rw [← h2, ← hpr.1, hr0]
            · have hplt : p < (consumers C s).length - 1 := by omega
              have hpr := hstep ⟨p, hplt⟩
              have hr0 := hleg0 p hplt
              rw [← hpr.1, hr0]
        · rintro ⟨hmid, hcons⟩ k _
          have h0 : val (if hk0 : k.val = 0 then srcWire s else fanMidW s ⟨k.val - 1, by omega⟩) =
              val (srcWire s) := by
            split_ifs with hk0
            · rfl
            · exact hmid ⟨k.val - 1, by omega⟩
          have h1 : val (targetWire ((consumers C s)[k.val]'(by omega))) = val (srcWire s) :=
            hcons _ (List.getElem_mem (by omega))
          have h2 : val (if hkl : k.val < (consumers C s).length - 2 then fanMidW s ⟨k.val, hkl⟩
              else targetWire ((consumers C s)[(consumers C s).length - 1]'(by omega))) = val (srcWire s) := by
            split_ifs with hkl
            · exact hmid ⟨k.val, hkl⟩
            · exact hcons _ (List.getElem_mem (by omega))
          exact ⟨h0.trans h1.symm, h1.trans h2.symm⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

private theorem compiledVertices_prod_eq_ite {K : Type*} [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) (x : Fin n → Bool) (y : Fin m → Bool)
    (assign : CompiledWire C → Bool) :
    ((compiledVertices K C).map fun v =>
        v.table (fun j => Sum.elim (Fin.append x y) assign (v.legs j))).prod =
      if y = evalBool C x ∧ assign = canonAssign C x then (1 : K) else 0 := by
  set xy : Fin (n + m) → Bool := Fin.append x y
  set val : Fin (n + m) ⊕ CompiledWire C → Bool := Sum.elim xy assign
  unfold compiledVertices
  rw [List.map_append, List.prod_append]
  -- Gate vertices product
  let gateP : Fin C.size → Prop := fun u =>
    assign (.inl u) =
      Boolean.interpretation (C.program.lines u).op (fun idx => assign (.inr (.inl ⟨u, idx⟩)))
  have hgates : (((List.finRange C.size).map (gateVertex K C)).map fun v =>
      v.table (fun j => val (v.legs j))).prod =
      if ∀ u : Fin C.size, gateP u then (1 : K) else 0 := by
    rw [List.map_map]
    have hfun : ((fun v : IndexedVertex K (n + m) (CompiledWire C) =>
          v.table (fun j => val (v.legs j))) ∘ gateVertex K C) =
        fun u => if gateP u then (1 : K) else 0 := by
      funext u
      simp [gateVertex, gateP, val, gateOutW, gateArgW]
    rw [hfun, list_prod_ite_one_zero]
    refine ite_congr (propext ⟨fun H u => H u (List.mem_finRange u), fun H u _ => H u⟩)
      (fun _ => rfl) (fun _ => rfl)
  -- Fanout vertices product
  let fanP : Wire n C.size → Prop := fun s =>
    (∀ k : Fin ((consumers C s).length - 2), assign (.inr (.inr ⟨s, k⟩)) = val (srcWire s)) ∧
    (∀ c ∈ consumers C s, val (targetWire c) = val (srcWire s))
  have hfan : (((allWiresList n C.size).flatMap (fanoutVertices K C)).map fun v =>
      v.table (fun j => val (v.legs j))).prod =
      if ∀ s : Wire n C.size, fanP s then (1 : K) else 0 := by
    rw [list_prod_map_flatMap]
    have hfun : (fun s : Wire n C.size =>
        ((fanoutVertices K C s).map fun v => v.table (fun j => val (v.legs j))).prod) =
        fun s => if fanP s then (1 : K) else 0 := by
      funext s
      exact fanoutVertices_prod_eq_ite C s xy assign
    rw [hfun, list_prod_ite_one_zero]
    refine ite_congr (propext ⟨fun H s => H s (mem_allWiresList s), fun H s _ => H s⟩)
      (fun _ => rfl) (fun _ => rfl)
  rw [hgates, hfan]
  -- Equivalence between `(∀ u, gateP u) ∧ (∀ s, fanP s)` and `y = evalBool C x ∧ assign = canonAssign C x`.
  have hiff :
      ((∀ u : Fin C.size, gateP u) ∧ (∀ s : Wire n C.size, fanP s)) ↔
      (y = evalBool C x ∧ assign = canonAssign C x) := by
    constructor
    · rintro ⟨hg, hf⟩
      -- Prove `assign (.inl u) = C.program.eval Boolean.interpretation x u` by strong induction on `u.val`.
      have hgate_val : ∀ (k : ℕ) (hk : k < C.size),
          assign (.inl ⟨k, hk⟩) = C.program.eval Boolean.interpretation x ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
            intro hk
            let u : Fin C.size := ⟨k, hk⟩
            have hgu := hg u
            have harg_eq : ∀ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                assign (.inr (.inl ⟨u, idx⟩)) =
                  C.program.trace Boolean.interpretation x ((C.program.lines u).wires idx) := by
              intro idx
              set s := (C.program.lines u).wires idx with hsdef
              have hmem : (Sum.inl ⟨u, idx⟩ : CircuitConsumer C) ∈ consumers C s :=
                (mem_consumers_iff C s _).mpr rfl
              have htc := (hf s).2 _ hmem
              change assign (.inr (.inl ⟨u, idx⟩)) = val (srcWire s) at htc
              rw [htc]
              cases hs : s with
              | input i =>
                  simp [val, xy, srcWire, Fin.append_left]
              | gate v =>
                  have hvlt : v.val < u.val := program_lines_gate_lt C.program u idx v hs
                  have hv := ih v.val hvlt v.isLt
                  simpa [val, srcWire, gateOutW] using hv
            have heval := Program.lines_eval C.program Boolean.interpretation x u
            rw [← heval]
            unfold Line.eval
            rw [hgu]
            congr 1
            funext idx
            exact harg_eq idx
      -- Therefore `val (srcWire s) = C.program.trace Boolean.interpretation x s` for every `s`!
      have hsrc : ∀ s : Wire n C.size, val (srcWire s) = C.program.trace Boolean.interpretation x s := by
        intro s
        cases s with
        | input i => simp [val, xy, srcWire, Fin.append_left]
        | gate u => simpa [val, srcWire, gateOutW] using hgate_val u.val u.isLt
      constructor
      · funext j
        have hmem : (Sum.inr j : CircuitConsumer C) ∈ consumers C (C.outputs j) :=
          (mem_consumers_iff C (C.outputs j) (.inr j)).mpr rfl
        have hj := (hf (C.outputs j)).2 _ hmem
        simpa [val, xy, targetWire, Fin.append_right, evalBool, Circuit.eval, hsrc] using hj
      · funext w
        rcases w with u | (⟨u, idx⟩ | ⟨s, k⟩)
        · simpa [canonAssign, wireSourceTag] using hgate_val u.val u.isLt
        · have hmem : (Sum.inl ⟨u, idx⟩ : CircuitConsumer C) ∈
              consumers C ((C.program.lines u).wires idx) :=
            (mem_consumers_iff C _ _).mpr rfl
          have htc := (hf ((C.program.lines u).wires idx)).2 _ hmem
          simpa [val, targetWire, gateArgW, canonAssign, wireSourceTag, hsrc] using htc
        · have hmk := (hf s).1 k
          simpa [canonAssign, wireSourceTag, hsrc] using hmk
    · rintro ⟨rfl, rfl⟩
      have hsrc : ∀ s : Wire n C.size,
          Sum.elim (Fin.append x (evalBool C x)) (canonAssign C x) (srcWire s) =
            C.program.trace Boolean.interpretation x s := by
        intro s
        cases s with
        | input i => simp [srcWire, Fin.append_left]
        | gate u => rfl
      refine ⟨fun u => ?_, fun s => ⟨fun k => ?_, fun c hc => ?_⟩⟩
      · have heval := Program.lines_eval C.program Boolean.interpretation x u
        simpa [gateP, canonAssign, wireSourceTag, Line.eval, Program.trace, Function.comp_def] using
          heval.symm
      · simp [val, xy, hsrc, canonAssign, wireSourceTag]
      · have hcs := (mem_consumers_iff C s c).mp hc
        subst hcs
        cases c with
        | inl ui =>
            rcases ui with ⟨u, idx⟩
            simp [val, xy, targetWire, gateArgW, hsrc, canonAssign, wireSourceTag, consumerSource]
        | inr j =>
            change Fin.append x (evalBool C x) (Fin.natAdd n j) =
              Sum.elim (Fin.append x (evalBool C x)) (canonAssign C x) (srcWire (C.outputs j))
            rw [Fin.append_right, hsrc (C.outputs j)]
            rfl
  have hmul_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (1 : K) else 0) * (if Q then (1 : K) else 0) = if P ∧ Q then (1 : K) else 0 := by
    intro P Q _ _
    split_ifs <;> simp_all
  rw [hmul_ite]
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

/-- **Exact Characteristic-Free Soundness of `boolCircuit_to_trivalentBitNet`:**
For EVERY commutative ring `K` (including `ZMod 2` and `ZMod Secp256k1.p`), EVERY multi-output
`Cslib` `BoolCircuit n m`, and EVERY input `x : Fin n → Bool` and output `y : Fin m → Bool`,
the contraction of `boolCircuit_to_trivalentBitNet K C` on `Fin.append x y` equals
`if y = evalBool C x then 1 else 0`. -/
theorem boolCircuit_to_trivalentBitNet_sound (K : Type*) [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) (x : Fin n → Bool) (y : Fin m → Bool) :
    (boolCircuit_to_trivalentBitNet K C).evalNet (Fin.append x y) =
      if y = evalBool C x then 1 else 0 := by
  unfold boolCircuit_to_trivalentBitNet
  rw [evalNet_reindex]
  simp_rw [compiledVertices_prod_eq_ite]
  by_cases hy : y = evalBool C x
  · simp [hy]
  · simp [hy]

private theorem fanoutVertices_length_le (K : Type*) [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) (s : Wire n C.size) :
    (fanoutVertices K C s).length ≤ 1 + (consumers C s).length := by
  unfold fanoutVertices
  dsimp only
  split_ifs with h0 h1
  · simp
  · simp
  · simp only [List.length_map, List.length_finRange]; omega

private theorem sum_arity_lines_le {n m : ℕ} (C : BoolCircuit n m) :
    (∑ u : Fin C.size, Boolean.signature.Arity (C.program.lines u).op) ≤ 2 * C.size := by
  calc (∑ u : Fin C.size, Boolean.signature.Arity (C.program.lines u).op)
      ≤ ∑ _u : Fin C.size, 2 := Finset.sum_le_sum fun u _ => boolean_arity_le_two _
    _ = 2 * C.size := by simp [Nat.mul_comm]

/-- **Explicit Linear Size & Volume Bounds for `boolCircuit_to_trivalentBitNet`:**
Every compiled circuit `C : BoolCircuit n m` produces a trivalent network with:
* `vertices.length ≤ n + m + 4 * C.size`,
* `intCount ≤ m + 5 * C.size`,
* `netSize ≤ 2 * n + 2 * m + 4 * C.size ≤ 4 * (n + m + C.size)`,
* `netVolume ≤ 2 * n + 3 * m + 9 * C.size ≤ 9 * (n + m + C.size)`. -/
theorem boolCircuit_to_trivalentBitNet_size_linear (K : Type*) [CommRing K] {n m : ℕ}
    (C : BoolCircuit n m) :
    (boolCircuit_to_trivalentBitNet K C).vertices.length ≤ n + m + 4 * C.size ∧
    (boolCircuit_to_trivalentBitNet K C).intCount ≤ m + 5 * C.size ∧
    netSize (boolCircuit_to_trivalentBitNet K C) ≤ 4 * (n + m + C.size) ∧
    netVolume (boolCircuit_to_trivalentBitNet K C) ≤ 9 * (n + m + C.size) := by
  have harity := sum_arity_lines_le C
  have hcons_sum : ∑ s : Wire n C.size, (consumers C s).length ≤ 2 * C.size + m := by
    rw [sum_consumers_length, allConsumers_length]
    omega
  have hv : (boolCircuit_to_trivalentBitNet K C).vertices.length ≤ n + m + 4 * C.size := by
    unfold boolCircuit_to_trivalentBitNet reindexToTrivalentBitNet compiledVertices
    dsimp only
    rw [List.length_map, List.length_append, List.length_map, List.length_finRange,
      List.length_flatMap, list_sum_map_allWiresList]
    have hfan_le :
        (∑ s : Wire n C.size, (fanoutVertices K C s).length) ≤
          ∑ s : Wire n C.size, (1 + (consumers C s).length) :=
      Finset.sum_le_sum fun s _ => fanoutVertices_length_le K C s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Wire.card, smul_eq_mul,
      mul_one] at hfan_le
    omega
  have hi : (boolCircuit_to_trivalentBitNet K C).intCount ≤ m + 5 * C.size := by
    unfold boolCircuit_to_trivalentBitNet reindexToTrivalentBitNet
    dsimp only
    change Fintype.card (Fin C.size ⊕
      (Σ u : Fin C.size, Fin (Boolean.signature.Arity (C.program.lines u).op)) ⊕
      (Σ s : Wire n C.size, Fin ((consumers C s).length - 2))) ≤ m + 5 * C.size
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change C.size + ((∑ u : Fin C.size, Boolean.signature.Arity (C.program.lines u).op) +
        (∑ s : Wire n C.size, ((consumers C s).length - 2))) ≤ m + 5 * C.size
    have hsub : (∑ s : Wire n C.size, ((consumers C s).length - 2)) ≤
        ∑ s : Wire n C.size, (consumers C s).length :=
      Finset.sum_le_sum fun s _ => Nat.sub_le _ 2
    omega
  refine ⟨hv, hi, ?_, ?_⟩
  · unfold netSize; omega
  · unfold netVolume; omega

/-! ### Part 1C. Output-Bit Pinning & Direct `𝔽₂` / Bitcoin `𝔽_p` Instantiations -/

/-- Pin the last exterior bit of a `TrivalentBitNet K (n + 1)` (whose exterior incidence is `1`)
to constant `b : Bool`, converting it into an internal wire capped by a 1-ary pin vertex. -/
def pinLastBit {K : Type*} [CommRing K] {n : ℕ} (N : TrivalentBitNet K (n + 1))
    (hlast : wireIncidence N.vertices (.inl (Fin.last n)) = 1) (b : Bool) :
    TrivalentBitNet K n :=
  let liftWire : NetWire (n + 1) N.intCount → NetWire n (N.intCount + 1)
    | .inl e => Fin.lastCases (.inr (Fin.last N.intCount)) (fun i => .inl i) e
    | .inr w => .inr w.castSucc
  let pinVertex : TrivalentVertex K n (N.intCount + 1) :=
    { arity := 1
      arity_le_three := by decide
      legs := fun _ => .inr (Fin.last N.intCount)
      table := fun bits => if bits 0 = b then 1 else 0 }
  { intCount := N.intCount + 1
    vertices := pinVertex :: N.vertices.map fun v =>
      { arity := v.arity
        arity_le_three := v.arity_le_three
        legs := fun j => liftWire (v.legs j)
        table := v.table }
    int_paired := fun w => by
      have hpin_card : (Finset.univ.filter fun j : Fin pinVertex.arity =>
          pinVertex.legs j = .inr w).card = if w = Fin.last N.intCount then 1 else 0 := by
        simp only [pinVertex, Finset.card_filter, Fin.sum_univ_one, Sum.inr.injEq, eq_comm]
      unfold wireIncidence
      rw [List.map_cons, List.sum_cons, hpin_card, List.map_map]
      cases w using Fin.lastCases with
      | last =>
          simp only [↓reduceIte]
          have hlift : ∀ v : TrivalentVertex K (n + 1) N.intCount,
              (Finset.univ.filter fun j : Fin v.arity => liftWire (v.legs j) = .inr (Fin.last N.intCount)).card =
                (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inl (Fin.last n)).card := by
            intro v
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases hw : v.legs j with
            | inl e =>
                cases e using Fin.lastCases with
                | last => simp [liftWire]
                | cast i => simp [liftWire]
            | inr u =>
                simp [liftWire, Fin.castSucc_ne_last]
          have hrest : (N.vertices.map ((fun v : TrivalentVertex K n (N.intCount + 1) =>
                (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inr (Fin.last N.intCount)).card) ∘
              fun v => { arity := v.arity, arity_le_three := v.arity_le_three,
                         legs := fun j => liftWire (v.legs j), table := v.table })).sum =
              wireIncidence N.vertices (.inl (Fin.last n)) := by
            unfold wireIncidence
            congr 1; refine List.map_congr_left fun v _ => hlift v
          rw [hrest, hlast]
      | cast u =>
          simp only [Fin.castSucc_ne_last, ↓reduceIte, zero_add]
          have hlift : ∀ v : TrivalentVertex K (n + 1) N.intCount,
              (Finset.univ.filter fun j : Fin v.arity => liftWire (v.legs j) = .inr u.castSucc).card =
                (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inr u).card := by
            intro v
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases hw : v.legs j with
            | inl e =>
                cases e using Fin.lastCases with
                | last => simp [liftWire, Ne.symm (Fin.castSucc_ne_last u)]
                | cast i => simp [liftWire]
            | inr u' =>
                simp [liftWire]
          have hrest : (N.vertices.map ((fun v : TrivalentVertex K n (N.intCount + 1) =>
                (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inr u.castSucc).card) ∘
              fun v => { arity := v.arity, arity_le_three := v.arity_le_three,
                         legs := fun j => liftWire (v.legs j), table := v.table })).sum =
              wireIncidence N.vertices (.inr u) := by
            unfold wireIncidence
            congr 1; refine List.map_congr_left fun v _ => hlift v
          rw [hrest, N.int_paired u]
    ext_atMostOne := fun i => by
      have hpin_card : (Finset.univ.filter fun j : Fin pinVertex.arity =>
          pinVertex.legs j = .inl i).card = 0 := by
        simp [pinVertex]
      unfold wireIncidence
      rw [List.map_cons, List.sum_cons, hpin_card, zero_add, List.map_map]
      have hlift : ∀ v : TrivalentVertex K (n + 1) N.intCount,
          (Finset.univ.filter fun j : Fin v.arity => liftWire (v.legs j) = .inl i).card =
            (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inl i.castSucc).card := by
        intro v
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hw : v.legs j with
        | inl e =>
            cases e using Fin.lastCases with
            | last => simp [liftWire, Ne.symm (Fin.castSucc_ne_last i)]
            | cast i' => simp [liftWire]
        | inr u =>
            simp [liftWire]
      have hrest : (N.vertices.map ((fun v : TrivalentVertex K n (N.intCount + 1) =>
            (Finset.univ.filter fun j : Fin v.arity => v.legs j = .inl i).card) ∘
          fun v => { arity := v.arity, arity_le_three := v.arity_le_three,
                     legs := fun j => liftWire (v.legs j), table := v.table })).sum =
          wireIncidence N.vertices (.inl i.castSucc) := by
        unfold wireIncidence
        congr 1; refine List.map_congr_left fun v _ => hlift v
      rw [hrest]
      exact N.ext_atMostOne i.castSucc }

theorem evalNet_pinLastBit {K : Type*} [CommRing K] {n : ℕ} (N : TrivalentBitNet K (n + 1))
    (hlast : wireIncidence N.vertices (.inl (Fin.last n)) = 1) (b : Bool) (x : Fin n → Bool) :
    (pinLastBit N hlast b).evalNet x = N.evalNet (Fin.snoc x b) := by
  let splitEquiv : (Fin (N.intCount + 1) → Bool) ≃ (Fin N.intCount → Bool) × Bool :=
    { toFun := fun a => (fun w => a w.castSucc, a (Fin.last N.intCount))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun a => by
        funext w
        cases w using Fin.lastCases <;> simp
      right_inv := fun ⟨a, bit⟩ => by
        ext
        · simp
        · simp }
  unfold TrivalentBitNet.evalNet pinLastBit
  dsimp only
  rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun assign _ => ?_
  have hterm : ∀ bit : Bool,
      ((if bit = b then (1 : K) else 0) *
        ((N.vertices.map fun v => v.table (fun j => readWire (Fin.snoc x bit) assign (v.legs j))).prod)) =
      (if bit = b then (1 : K) else 0) *
        ((N.vertices.map fun v => v.table (fun j => readWire (Fin.snoc x b) assign (v.legs j))).prod) := by
    intro bit
    by_cases hb : bit = b
    · subst hb; rfl
    · simp [hb]
  have hsimp : ∀ bit : Bool,
      (((({ arity := 1, arity_le_three := by decide,
            legs := fun _ => .inr (Fin.last N.intCount),
            table := fun bits => if bits 0 = b then (1 : K) else 0 } :
          TrivalentVertex K n (N.intCount + 1)) ::
        N.vertices.map fun v =>
          { arity := v.arity, arity_le_three := v.arity_le_three,
            legs := fun j => match v.legs j with
              | .inl e => Fin.lastCases (.inr (Fin.last N.intCount)) (fun i => .inl i) e
              | .inr w => .inr w.castSucc,
            table := v.table }).map fun v =>
          v.table (fun j => readWire x (splitEquiv.symm (assign, bit)) (v.legs j))).prod) =
      (if bit = b then (1 : K) else 0) *
        (N.vertices.map fun v => v.table (fun j => readWire (Fin.snoc x bit) assign (v.legs j))).prod := by
    intro bit
    simp only [List.map_cons, List.prod_cons, List.map_map, readWire, splitEquiv,
      Equiv.coe_fn_symm_mk, Fin.snoc_last]
    congr 1
    congr 1
    refine List.map_congr_left fun v _ => ?_
    dsimp only [Function.comp_apply]
    congr 1
    funext j
    cases hw : v.legs j with
    | inl e =>
        cases e using Fin.lastCases <;> simp
    | inr w =>
        simp
  simp_rw [hsimp, hterm]
  rw [← Finset.sum_mul]
  have hbool : (∑ bit : Bool, if bit = b then (1 : K) else 0) = 1 := by
    cases b <;> simp
  rw [hbool, one_mul]

theorem netVolume_pinLastBit {K : Type*} [CommRing K] {n : ℕ} (N : TrivalentBitNet K (n + 1))
    (hlast : wireIncidence N.vertices (.inl (Fin.last n)) = 1) (b : Bool) :
    netVolume (pinLastBit N hlast b) = netVolume N + 1 := by
  unfold netVolume pinLastBit
  simp only [List.length_cons, List.length_map]
  omega

/-- Compile a single-output `Cslib` `BoolCircuit n 1` directly into a `TrivalentBitNet K n`
whose contraction evaluates to `if evalBool C x 0 = true then 1 else 0`. -/
noncomputable def boolCircuit1_to_trivalentBitNet (K : Type*) [CommRing K] {n : ℕ}
    (C : BoolCircuit n 1) : TrivalentBitNet K n :=
  pinLastBit (boolCircuit_to_trivalentBitNet K C)
    (boolCircuit_to_trivalentBitNet_ext_exact K C (Fin.last n)) true

theorem boolCircuit1_to_trivalentBitNet_sound (K : Type*) [CommRing K] {n : ℕ}
    (C : BoolCircuit n 1) (x : Fin n → Bool) :
    (boolCircuit1_to_trivalentBitNet K C).evalNet x =
      if evalBool C x 0 = true then 1 else 0 := by
  unfold boolCircuit1_to_trivalentBitNet
  rw [evalNet_pinLastBit]
  have hsnoc : Fin.snoc x true = Fin.append x (fun _ : Fin 1 => true) := by
    funext i
    cases i using Fin.lastCases with
    | last =>
        have h : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
        rw [Fin.snoc_last, h, Fin.append_right]
    | cast j =>
        have h : j.castSucc = Fin.castAdd 1 j := by ext; simp
        rw [Fin.snoc_castSucc, h, Fin.append_left]
  rw [hsnoc, boolCircuit_to_trivalentBitNet_sound]
  have hiff : ((fun _ : Fin 1 => true) = evalBool C x) ↔ evalBool C x 0 = true := by
    constructor
    · intro h; exact (congrFun h 0).symm
    · intro h; funext i; fin_cases i; exact h.symm
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

theorem boolCircuit1_to_trivalentBitNet_volume_linear (K : Type*) [CommRing K] {n : ℕ}
    (C : BoolCircuit n 1) :
    netVolume (boolCircuit1_to_trivalentBitNet K C) ≤ 9 * (n + C.size) + 10 := by
  unfold boolCircuit1_to_trivalentBitNet
  rw [netVolume_pinLastBit]
  have h := (boolCircuit_to_trivalentBitNet_size_linear K C).2.2.2
  omega

/-- Direct instantiation of `boolCircuit_to_trivalentBitNet` over `𝔽₂ = ZMod 2`. -/
theorem boolCircuit_to_f2_trivalentNet {n m : ℕ} (C : BoolCircuit n m) :
    ∃ N : TrivalentBitNet (ZMod 2) (n + m),
      (∀ x y, N.evalNet (Fin.append x y) = if y = evalBool C x then 1 else 0) ∧
      netVolume N ≤ 9 * (n + m + C.size) :=
  ⟨boolCircuit_to_trivalentBitNet (ZMod 2) C,
    boolCircuit_to_trivalentBitNet_sound (ZMod 2) C,
    (boolCircuit_to_trivalentBitNet_size_linear (ZMod 2) C).2.2.2⟩

/-- Direct instantiation of `boolCircuit_to_trivalentBitNet` over Bitcoin's `secp256k1`
prime field `𝔽_p = ZMod Secp256k1.p`. -/
theorem secp256k1_boolCircuit_to_fp_trivalentNet {n m : ℕ} (C : BoolCircuit n m) :
    ∃ N : TrivalentBitNet (ZMod Secp256k1.p) (n + m),
      (∀ x y, N.evalNet (Fin.append x y) = if y = evalBool C x then 1 else 0) ∧
      netVolume N ≤ 9 * (n + m + C.size) :=
  ⟨boolCircuit_to_trivalentBitNet (ZMod Secp256k1.p) C,
    boolCircuit_to_trivalentBitNet_sound (ZMod Secp256k1.p) C,
    (boolCircuit_to_trivalentBitNet_size_linear (ZMod Secp256k1.p) C).2.2.2⟩

/-! ## Part 2A. Monoidal Tensor-Cover Gauge Duality Engine (`Ov/Duality/Abstract.lean` Port) -/

section MonoidalGauge

variable {M : Type*} [CommMonoid M]

/-- A covering relation between elements of a commutative monoid `M` and finite families of
elements: reflexive, transitive (`bind`), and compatible with multiplication (`mul`). -/
structure Cover (M : Type*) [CommMonoid M] where
  /-- The element is covered by the finite family. -/
  cov : ∀ {κ : Type} [Fintype κ], M → (κ → M) → Prop
  refl : ∀ t, cov t (fun _ : Unit => t)
  bind : ∀ {κ : Type} [Fintype κ] {μ : κ → Type} [∀ k, Fintype (μ k)] {t : M} {b : κ → M}
    {c : ∀ k, μ k → M}, cov t b → (∀ k, cov (b k) (c k)) → cov t (fun x : Σ k, μ k => c x.1 x.2)
  mul : ∀ {κ : Type} [Fintype κ] {t : M} {b : κ → M} (s : M), cov t b →
    cov (t * s) (fun k => b k * s)

/-- A pre-gauge (monoidal tensor gauge) with respect to cover `D`: nonnegative, normalized
`p 1 = 1`, submultiplicative `p (s * t) ≤ p s * p t`, and subadditive under covers. -/
structure IsPre (D : Cover M) (p : M → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ p t
  one : p 1 = 1
  mul_le : ∀ s t, p (s * t) ≤ p s * p t
  le_sum : ∀ {κ : Type} [Fintype κ] (t : M) (b : κ → M), D.cov t b → p t ≤ ∑ k, p (b k)

/-- The multiplicative stability inequality `p (t * x) ≤ c * p (t * y)` for all `t`. -/
def Keeps (p : M → ℝ) (x y : M) (c : ℝ) : Prop :=
  ∀ t, p (t * x) ≤ c * p (t * y)

variable {D : Cover M} {p : M → ℝ}

omit [CommMonoid M] in
/-- For finitely many elements, one member of a directed family is within `ε` of its infimum. -/
theorem le_iInf_add {ι : Type*} [Nonempty ι] {P : ι → M → ℝ} (dir : Directed (· ≥ ·) P)
    {q : M → ℝ} (hq : ∀ t, q t = ⨅ i, P i t) {ε : ℝ} (hε : 0 < ε) (b : Finset M) :
    ∃ i, ∀ t ∈ b, P i t ≤ q t + ε := by
  classical
  induction b using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | insert a b _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := exists_lt_of_ciInf_lt (show ⨅ i, P i a < q a + ε by rw [← hq]; linarith)
    obtain ⟨k, hki, hkj⟩ := dir i j
    refine ⟨k, fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact (hkj t).trans hj.le
    · exact (hki t).trans (hi t ht)

/-- A directed infimum of functions `P i` is a gauge if each is nonnegative, normalized,
cover-subadditive, and satisfies asymptotic submultiplicativity `∃ j, P j (s * t) ≤ P i s * P i t`. -/
theorem isPre_iInf {ι : Type*} [Nonempty ι] {P : ι → M → ℝ} (dir : Directed (· ≥ ·) P)
    (nonneg : ∀ i t, 0 ≤ P i t) (one : ∀ i, P i 1 = 1)
    (mul_le : ∀ i s t, ∃ j, P j (s * t) ≤ P i s * P i t)
    (le_sum : ∀ i, ∀ {κ : Type} [Fintype κ] (t : M) (b : κ → M), D.cov t b →
      P i t ≤ ∑ k, P i (b k)) :
    IsPre D (fun t => ⨅ i, P i t) := by
  classical
  have bdd : ∀ t, BddBelow (Set.range fun i => P i t) := fun t =>
    ⟨0, by rintro _ ⟨i, rfl⟩; exact nonneg i t⟩
  have hle : ∀ i t, ⨅ j, P j t ≤ P i t := fun i t => ciInf_le (bdd t) i
  have h0 : ∀ t, 0 ≤ ⨅ i, P i t := fun t => le_ciInf fun i => nonneg i t
  refine ⟨h0, ?_, ?_, ?_⟩
  · simp [one]
  · intro s t
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set A := ⨅ i, P i s with hA
    set B := ⨅ i, P i t with hB
    have hA0 : 0 ≤ A := h0 s
    have hB0 : 0 ≤ B := h0 t
    obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (A + B + 1) ≤ δ := by
      refine ⟨min 1 (δ / (A + B + 1)), by positivity, min_le_left _ _, ?_⟩
      calc min 1 (δ / (A + B + 1)) * (A + B + 1) ≤ δ / (A + B + 1) * (A + B + 1) := by
            gcongr; exact min_le_right _ _
        _ = δ := by field_simp
    obtain ⟨i, hi⟩ := le_iInf_add dir (q := fun t => ⨅ i, P i t) (fun _ => rfl) hε {s, t}
    have h1 := hi s (by simp)
    have h2 := hi t (by simp)
    obtain ⟨j, hj⟩ := mul_le i s t
    have h3 : P i s * P i t ≤ (A + ε) * (B + ε) :=
      mul_le_mul h1 h2 (nonneg _ _) (by positivity)
    have h4 := hle j (s * t)
    nlinarith
  · intro κ _ t b hb
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := δ / (Fintype.card κ + 1) with hεd
    have hε : 0 < ε := by positivity
    obtain ⟨i, hi⟩ := le_iInf_add dir (q := fun t => ⨅ i, P i t) (fun _ => rfl) hε
      (Finset.univ.image b)
    have h1 : ∑ k, P i (b k) ≤ ∑ k, ((⨅ i, P i (b k)) + ε) :=
      Finset.sum_le_sum fun k _ => hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card κ : ℝ) * ε ≤ δ := by
      rw [hεd, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h3 := (hle i t).trans (le_sum i t b hb)
    linarith

/-- `Keeps` is preserved under pointwise infima of nonnegative functions. -/
theorem keeps_iInf {ι : Type*} [Nonempty ι] {P : ι → M → ℝ} (nonneg : ∀ i t, 0 ≤ P i t)
    {x y : M} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, Keeps (P i) x y c) :
    Keeps (fun t => ⨅ i, P i t) x y c := by
  intro t
  rw [Real.mul_iInf_of_nonneg hc]
  refine le_ciInf fun i => (ciInf_le ⟨0, ?_⟩ i).trans (h i t)
  rintro _ ⟨i, rfl⟩
  exact nonneg i _

namespace IsPre

theorem pow_le (h : IsPre D p) (t : M) (n : ℕ) : p (t ^ n) ≤ p t ^ n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (h.mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (h.nonneg _))

/-- Asymptotic gauge radius set: all `a > 0` for which `∃ C, ∀ m, p (t ^ m) ≤ C * a ^ m`. -/
def rad (p : M → ℝ) (t : M) : Set ℝ :=
  {a | 0 < a ∧ ∃ C : ℝ, ∀ m : ℕ, p (t ^ m) ≤ C * a ^ m}

theorem rad_const_pos (h : IsPre D p) {t : M} {a C : ℝ} (hC : ∀ m : ℕ, p (t ^ m) ≤ C * a ^ m) :
    1 ≤ C := by
  simpa [h.one] using hC 0

theorem rad_mono (h : IsPre D p) {t : M} {a b : ℝ} (ha : a ∈ rad p t) (hab : a ≤ b) :
    b ∈ rad p t := by
  obtain ⟨ha0, C, hC⟩ := ha
  have hC1 := h.rad_const_pos hC
  refine ⟨ha0.trans_le hab, C, fun m => (hC m).trans ?_⟩
  gcongr

theorem rad_bdd (p : M → ℝ) (t : M) : BddBelow (rad p t) :=
  ⟨0, fun _ ha => ha.1.le⟩

theorem mem_rad (h : IsPre D p) (t : M) {δ : ℝ} (hδ : 0 < δ) : p t + δ ∈ rad p t :=
  ⟨by linarith [h.nonneg t], 1, fun m => by
    rw [one_mul]
    exact (h.pow_le t m).trans (pow_le_pow_left₀ (h.nonneg t) (by linarith) m)⟩

theorem mem_rad_of_lt (h : IsPre D p) {t : M} {a : ℝ} (ha : sInf (rad p t) < a) :
    a ∈ rad p t := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt ⟨_, h.mem_rad t one_pos⟩ ha
  exact h.rad_mono hb hba.le

/-- Product-of-powers bound for a monoidal gauge `p`. -/
theorem prod_bound (h : IsPre D p) (S : Finset M) (a C : M → ℝ)
    (ha : ∀ y, 0 < a y) (hC : ∀ y, ∀ m : ℕ, p (y ^ m) ≤ C y * a y ^ m) (e : M → ℕ) :
    p (∏ y ∈ S, y ^ e y) ≤ (∏ y ∈ S, C y) * ∏ y ∈ S, a y ^ e y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h.one]
  | insert y S hy ih =>
    rw [Finset.prod_insert hy, Finset.prod_insert hy, Finset.prod_insert hy]
    have h1 := mul_le_mul (hC y (e y)) ih (h.nonneg _)
      (mul_nonneg (zero_le_one.trans (h.rad_const_pos (hC y))) (pow_nonneg (ha y).le _))
    calc _ ≤ _ := (h.mul_le _ _).trans h1
      _ = _ := by ring

end IsPre

end MonoidalGauge

/-! ## Part 2B. Subadditive Metric Wire-Contraction & Uniform-Destination Routing Floors -/

/-- A symmetric nonnegative distance function on `V` satisfying `dist x x = 0` and the triangle
inequality (captures placements of a network's vertices into any metric or Hadamard spectral
space). -/
structure FiniteMetric (V : Type*) where
  dist : V → V → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Endpoints `(src, dst)` of an undirected edge `e` traversed forward (`false`) or backward (`true`). -/
def orientedEdge {V : Type*} (e : V × V) (rev : Bool) : V × V :=
  if rev then (e.2, e.1) else e

/-- A walk in edge-indexed multigraph `E : Fin m → V × V` from `u` to `v` using oriented steps. -/
def IsWalk {V : Type*} {m : ℕ} (E : Fin m → V × V) : V → V → List (Fin m × Bool) → Prop
  | u, v, [] => u = v
  | u, v, (e, rev) :: rest =>
      (orientedEdge (E e) rev).1 = u ∧ IsWalk E (orientedEdge (E e) rev).2 v rest

/-- Subadditivity of a metric along any walk in `E`: `d u v ≤ ∑_{e ∈ walk} d e.1 e.2`. -/
theorem IsWalk.dist_le_sum {V : Type*} {m : ℕ} (M : FiniteMetric V)
    (E : Fin m → V × V) {u v : V} {steps : List (Fin m × Bool)}
    (hw : IsWalk E u v steps) :
    M.dist u v ≤ (steps.map fun p => M.dist (E p.1).1 (E p.1).2).sum := by
  induction steps generalizing u with
  | nil =>
      subst hw
      simp [M.self]
  | cons p rest ih =>
      rcases p with ⟨e, rev⟩
      rcases hw with ⟨hsrc, hrest⟩
      simp only [List.map_cons, List.sum_cons]
      have hstep : M.dist (orientedEdge (E e) rev).1 (orientedEdge (E e) rev).2 =
          M.dist (E e).1 (E e).2 := by
        cases rev
        · rfl
        · exact M.symm (E e).2 (E e).1
      have htri := M.triangle u (orientedEdge (E e) rev).2 v
      have h1 : M.dist u (orientedEdge (E e) rev).2 = M.dist (E e).1 (E e).2 := by
        rw [← hsrc]; exact hstep
      linarith [ih hrest]

/-- A witness of `r` edge-disjoint paths in `E : Fin m → V × V` connecting `inTerm i` to
`outTerm (π i)` for all `i : Fin r`. -/
structure EdgeDisjointRouting {V : Type*} {m r : ℕ} (E : Fin m → V × V)
    (inTerm outTerm : Fin r → V) (π : Equiv.Perm (Fin r)) where
  paths : Fin r → List (Fin m × Bool)
  isWalk : ∀ i : Fin r, IsWalk E (inTerm i) (outTerm (π i)) (paths i)
  edgeDisjoint : ((List.finRange r).flatMap fun i => (paths i).map Prod.fst).Nodup

/-- **Subadditive Metric Wire-Contraction Lower Bound (`wire_contraction_metric_lower_bound`):**
For any finite metric space `(V, d)` and any edge-disjoint routing of `r` terminals `inTerm i`
to `outTerm (π i)` in edge multigraph `E : Fin m → V × V`, the sum of terminal-to-destination
distances is at most the sum of all edge lengths in `E`:
`∑ i, d (inTerm i) (outTerm (π i)) ≤ ∑ e, d (E e).1 (E e).2`. -/
theorem wire_contraction_metric_lower_bound {V : Type*} {m r : ℕ}
    (M : FiniteMetric V) (E : Fin m → V × V)
    (inTerm outTerm : Fin r → V) (π : Equiv.Perm (Fin r))
    (R : EdgeDisjointRouting E inTerm outTerm π) :
    ∑ i : Fin r, M.dist (inTerm i) (outTerm (π i)) ≤
      ∑ e : Fin m, M.dist (E e).1 (E e).2 := by
  let used : List (Fin m) := (List.finRange r).flatMap fun i => (R.paths i).map Prod.fst
  have h1 : (∑ i : Fin r, M.dist (inTerm i) (outTerm (π i))) ≤
      ∑ i : Fin r, ((R.paths i).map fun p => M.dist (E p.1).1 (E p.1).2).sum :=
    Finset.sum_le_sum fun i _ => (R.isWalk i).dist_le_sum M E
  have h2 : (∑ i : Fin r, ((R.paths i).map fun p => M.dist (E p.1).1 (E p.1).2).sum) =
      (used.map fun e => M.dist (E e).1 (E e).2).sum := by
    rw [← sum_map_finRange]
    dsimp only [used]
    rw [list_sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [List.map_map]
    rfl
  have h3 : (used.map fun e => M.dist (E e).1 (E e).2).sum =
      ∑ e ∈ used.toFinset, M.dist (E e).1 (E e).2 :=
    (List.sum_toFinset _ R.edgeDisjoint).symm
  have h4 : (∑ e ∈ used.toFinset, M.dist (E e).1 (E e).2) ≤
      ∑ e : Fin m, M.dist (E e).1 (E e).2 :=
    Finset.sum_le_univ_sum_of_nonneg fun e => M.nonneg (E e).1 (E e).2
  linarith

/-- **Expected Wire-Contraction Lower Bound (`expected_wire_contraction_lower_bound`):**
Averaging `wire_contraction_metric_lower_bound` over any probability distribution `μ` on
permutations `Equiv.Perm (Fin r)` whose support is routed by `E` yields
`∑ π, μ π * (∑ i, d (inTerm i) (outTerm (π i))) ≤ ∑ e, d (E e).1 (E e).2`. -/
theorem expected_wire_contraction_lower_bound {V : Type*} {m r : ℕ}
    (M : FiniteMetric V) (E : Fin m → V × V)
    (inTerm outTerm : Fin r → V)
    (μ : Equiv.Perm (Fin r) → ℝ)
    (hμ_nonneg : ∀ π, 0 ≤ μ π)
    (hμ_sum : ∑ π : Equiv.Perm (Fin r), μ π = 1)
    (hroute : ∀ π, 0 < μ π → Nonempty (EdgeDisjointRouting E inTerm outTerm π)) :
    ∑ π : Equiv.Perm (Fin r), μ π * (∑ i : Fin r, M.dist (inTerm i) (outTerm (π i))) ≤
      ∑ e : Fin m, M.dist (E e).1 (E e).2 := by
  have hterm : ∀ π : Equiv.Perm (Fin r),
      μ π * (∑ i : Fin r, M.dist (inTerm i) (outTerm (π i))) ≤
        μ π * (∑ e : Fin m, M.dist (E e).1 (E e).2) := by
    intro π
    rcases lt_or_eq_of_le (hμ_nonneg π) with hpos | hzero
    · obtain ⟨R⟩ := hroute π hpos
      exact mul_le_mul_of_nonneg_left
        (wire_contraction_metric_lower_bound M E inTerm outTerm π R) hpos.le
    · rw [← hzero, zero_mul, zero_mul]
  calc ∑ π : Equiv.Perm (Fin r), μ π * (∑ i : Fin r, M.dist (inTerm i) (outTerm (π i)))
      ≤ ∑ π : Equiv.Perm (Fin r), μ π * (∑ e : Fin m, M.dist (E e).1 (E e).2) :=
        Finset.sum_le_sum fun π _ => hterm π
    _ = (∑ π : Equiv.Perm (Fin r), μ π) * (∑ e : Fin m, M.dist (E e).1 (E e).2) := by
        rw [Finset.sum_mul]
    _ = ∑ e : Fin m, M.dist (E e).1 (E e).2 := by rw [hμ_sum, one_mul]

/-- **OpenAI's Uniform-Destination Routing Lower Bound (`uniform_demand_edge_lower_bound`):**
If `E : Fin m → V × V` routes every permutation in the support of `μ` via edge-disjoint paths,
the average edge length satisfies `𝔼_α[d] ≤ 1` (`∑ e, d (E e).1 (E e).2 ≤ m`), and the average
input-to-destination distance satisfies `𝔼_μ[d] ≥ Δ`
(`r * Δ ≤ ∑ π, μ π * ∑ i, d (inTerm i) (outTerm (π i))`), then **`(r : ℝ) * Δ ≤ (m : ℝ)`**. -/
theorem uniform_demand_edge_lower_bound {V : Type*} {m r : ℕ}
    (M : FiniteMetric V) (E : Fin m → V × V)
    (inTerm outTerm : Fin r → V)
    (μ : Equiv.Perm (Fin r) → ℝ)
    (hμ_nonneg : ∀ π, 0 ≤ μ π)
    (hμ_sum : ∑ π : Equiv.Perm (Fin r), μ π = 1)
    (hroute : ∀ π, 0 < μ π → Nonempty (EdgeDisjointRouting E inTerm outTerm π))
    (Δ : ℝ)
    (hEdgeAvg : ∑ e : Fin m, M.dist (E e).1 (E e).2 ≤ (m : ℝ))
    (hDemandAvg : (r : ℝ) * Δ ≤
      ∑ π : Equiv.Perm (Fin r), μ π * (∑ i : Fin r, M.dist (inTerm i) (outTerm (π i)))) :
    (r : ℝ) * Δ ≤ (m : ℝ) := by
  have hexp := expected_wire_contraction_lower_bound M E inTerm outTerm μ hμ_nonneg hμ_sum hroute
  linarith

/-- Normalized expectation form of `uniform_demand_edge_lower_bound` with explicit averages
`𝔼_α[d] := (∑ e, d e) / m ≤ 1` and `𝔼_μ[d] := (∑ π, μ π * (∑ i, d(in_i, out_{π i})) / r) ≥ Δ`. -/
theorem uniform_demand_edge_lower_bound_avg {V : Type*} {m r : ℕ}
    (hm : 0 < m) (hr : 0 < r)
    (M : FiniteMetric V) (E : Fin m → V × V)
    (inTerm outTerm : Fin r → V)
    (μ : Equiv.Perm (Fin r) → ℝ)
    (hμ_nonneg : ∀ π, 0 ≤ μ π)
    (hμ_sum : ∑ π : Equiv.Perm (Fin r), μ π = 1)
    (hroute : ∀ π, 0 < μ π → Nonempty (EdgeDisjointRouting E inTerm outTerm π))
    (Δ : ℝ)
    (hEdgeAvg : (∑ e : Fin m, M.dist (E e).1 (E e).2) / (m : ℝ) ≤ 1)
    (hDemandAvg : Δ ≤
      (∑ π : Equiv.Perm (Fin r), μ π * (∑ i : Fin r, M.dist (inTerm i) (outTerm (π i)))) / (r : ℝ)) :
    (r : ℝ) * Δ ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  refine uniform_demand_edge_lower_bound M E inTerm outTerm μ hμ_nonneg hμ_sum hroute Δ ?_ ?_
  · exact (div_le_one hm_pos).mp hEdgeAvg
  · rw [le_div_iff₀ hr_pos] at hDemandAvg
    linarith

/-- Port-free Hadamard spectral separation specialization of `lem:uniform-demand`:
when average input-to-destination distance is at least `c * √(log q)` with unit average edge
length, the multigraph edge count satisfies `r * (c * √(log q)) ≤ m`. -/
theorem uniform_demand_hadamard_sqrt_log_bound {V : Type*} {m r q : ℕ}
    (M : FiniteMetric V) (E : Fin m → V × V)
    (inTerm outTerm : Fin r → V)
    (μ : Equiv.Perm (Fin r) → ℝ)
    (hμ_nonneg : ∀ π, 0 ≤ μ π)
    (hμ_sum : ∑ π : Equiv.Perm (Fin r), μ π = 1)
    (hroute : ∀ π, 0 < μ π → Nonempty (EdgeDisjointRouting E inTerm outTerm π))
    (c : ℝ)
    (hEdgeAvg : ∑ e : Fin m, M.dist (E e).1 (E e).2 ≤ (m : ℝ))
    (hHadamard : (r : ℝ) * (c * Real.sqrt (Real.log (q : ℝ))) ≤
      ∑ π : Equiv.Perm (Fin r), μ π * (∑ i : Fin r, M.dist (inTerm i) (outTerm (π i)))) :
    (r : ℝ) * (c * Real.sqrt (Real.log (q : ℝ))) ≤ (m : ℝ) :=
  uniform_demand_edge_lower_bound M E inTerm outTerm μ hμ_nonneg hμ_sum hroute
    (c * Real.sqrt (Real.log (q : ℝ))) hEdgeAvg hHadamard

/-! ## Part 3. Characteristic-Free `Tag(h, h)` → Two-Call `D_w` Reduction & `secp256k1` Pullback -/

/-- A fixed-width `w`-bit Boolean word. -/
abbrev Word (w : ℕ) : Type :=
  Fin w → Bool

theorem decodeNat_lt {w : ℕ} (bits : Word w) : decodeNat bits < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
      unfold decodeNat
      rw [Fin.sum_univ_succ]
      have hshift :
          (∑ i : Fin w, if bits i.succ then 2 ^ i.succ.val else 0) =
            2 * decodeNat (fun i : Fin w => bits i.succ) := by
        unfold decodeNat
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, pow_succ']
        split_ifs <;> ring
      rw [hshift]
      have hrec := ih (fun i : Fin w => bits i.succ)
      rw [pow_succ']
      cases bits 0 <;> (simp; omega)

theorem encodeNat_decodeNat {w : ℕ} (bits : Word w) :
    encodeNat w (decodeNat bits) = bits := by
  induction w with
  | zero => funext i; exact Fin.elim0 i
  | succ w ih =>
      have hdecomp : decodeNat bits =
          (if bits 0 then 1 else 0) + 2 * decodeNat (fun i : Fin w => bits i.succ) := by
        unfold decodeNat
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, pow_succ']
        split_ifs <;> ring
      funext i
      cases i using Fin.cases with
      | zero =>
          simp only [encodeNat, Fin.val_zero, hdecomp, Nat.testBit_zero]
          cases bits 0 <;> simp
      | succ j =>
          have hdiv : decodeNat bits / 2 = decodeNat (fun k : Fin w => bits k.succ) := by
            rw [hdecomp]
            cases bits 0
            · simp
            · simp; omega
          have hrec := congrFun (ih (fun k : Fin w => bits k.succ)) j
          simpa [encodeNat, Fin.val_succ, Nat.testBit_succ, hdiv] using hrec

theorem decodeNat_injective {w : ℕ} : Function.Injective (decodeNat (w := w)) := by
  intro a b h
  have := congrArg (encodeNat w) h
  rwa [encodeNat_decodeNat a, encodeNat_decodeNat b] at this

/-- Canonical little-endian bijection between `h`-bit words and `Fin (2 ^ h)`. -/
def wordEquivFin (h : ℕ) : Word h ≃ Fin (2 ^ h) where
  toFun u := ⟨decodeNat u, decodeNat_lt u⟩
  invFun k := encodeNat h k.val
  left_inv u := encodeNat_decodeNat u
  right_inv k := Fin.ext (decodeNat_encodeNat h k.val k.isLt)

/-- Unflatten `m * k` bits into `m` words of `k` bits each (matching `AC0ECBridge` layout:
word `i`, bit `j` sits at index `i * k + j`). -/
def unflattenWords (m k : ℕ) (x : Fin (m * k) → Bool) : Fin m → Word k :=
  fun i j => x ⟨i.val * k + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hmul : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k hi
    have hj : j.val < k := j.isLt
    rw [Nat.add_mul, one_mul] at hmul
    omega⟩

/-- Flatten `m` words of `k` bits each into a flat `(m * k)`-bit vector. -/
def flattenWords {m k : ℕ} (ws : Fin m → Word k) : Fin (m * k) → Bool :=
  fun idx =>
    if hk : k = 0 then
      False.elim (by have := idx.isLt; subst hk; simp at this)
    else
      ws ⟨idx.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ idx.isLt)⟩
         ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩

theorem unflattenWords_flattenWords {m k : ℕ} (ws : Fin m → Word k) :
    unflattenWords m k (flattenWords ws) = ws := by
  funext i j
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
  unfold unflattenWords flattenWords
  simp only [hk, ↓reduceDIte]
  have hdiv : (i.val * k + j.val) / k = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hk),
      Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (i.val * k + j.val) % k = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

theorem flattenWords_unflattenWords {m k : ℕ} (x : Fin (m * k) → Bool) :
    flattenWords (unflattenWords m k x) = x := by
  funext idx
  by_cases hk : k = 0
  · exfalso; have := idx.isLt; subst hk; simp at this
  · unfold flattenWords unflattenWords
    simp only [hk, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (idx.val / k) k, Nat.div_add_mod]

/-- **List Distinctness `D_w` on structured word lists (`2^w` words of `2w` bits):**
evaluates to `1 : K` iff all `2^w` words are pairwise distinct, else `0 : K`. -/
def listDistinctWords (K : Type*) [CommRing K] (w : ℕ)
    (words : Fin (2 ^ w) → Word (2 * w)) : K :=
  if Function.Injective words then 1 else 0

/-- **List Distinctness Bit Tensor `D_w : BitTensor K (2^w * (2 * w))`:**
flattened `2w · 2^w`-bit tensor equal to `1` iff the `2^w` words are pairwise distinct. -/
def listDistinctTensor (K : Type*) [CommRing K] (w : ℕ) : BitTensor K (2 ^ w * (2 * w)) :=
  fun x => listDistinctWords K w (unflattenWords (2 ^ w) (2 * w) x)

/-- **Tagged Permutation Tensor `Tag(h, h)`** (OpenAI `list.tex`, indexed by `h`-bit words):
takes `N = 2^h` records `(tags i, xs i)` and ordered payloads `ys j` (`i, j : Word h`),
returning `1 : K` iff `tags` is a bijection and `xs i = ys (tags i)` for all `i`, else `0 : K`. -/
def taggedPermTensor (K : Type*) [CommRing K] (h : ℕ)
    (tags xs ys : Word h → Word h) : K :=
  if Function.Bijective tags ∧ ∀ i : Word h, xs i = ys (tags i) then 1 else 0

/-- Canonical split of `Fin (2 ^ (h + 1))` into two halves `Bool × Word h`:
`false` indexes the first `2^h` words, `true` indexes the second `2^h` words. -/
def splitHalfEquiv (h : ℕ) : Fin (2 ^ (h + 1)) ≃ Bool × Word h where
  toFun idx :=
    if hlt : idx.val < 2 ^ h then
      (false, (wordEquivFin h).symm ⟨idx.val, hlt⟩)
    else
      (true, (wordEquivFin h).symm ⟨idx.val - 2 ^ h, by
        have hlt2 : idx.val < 2 * 2 ^ h := pow_succ' 2 h ▸ idx.isLt
        omega⟩)
  invFun p :=
    match p with
    | (false, u) => ⟨(wordEquivFin h u).val, lt_of_lt_of_le (wordEquivFin h u).isLt
        (by rw [pow_succ']; omega)⟩
    | (true, u) => ⟨2 ^ h + (wordEquivFin h u).val, by
        have hu : (wordEquivFin h u).val < 2 ^ h := (wordEquivFin h u).isLt
        rw [pow_succ']
        omega⟩
  left_inv idx := by
    dsimp only
    split_ifs with hlt
    · simp only [Equiv.apply_symm_apply]
    · simp only [Equiv.apply_symm_apply]
      apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨b, u⟩
    cases b
    · dsimp only
      have hlt : (wordEquivFin h u).val < 2 ^ h := (wordEquivFin h u).isLt
      simp [hlt]
    · dsimp only
      have hnot : ¬ (2 ^ h + (wordEquivFin h u).val < 2 ^ h) := by omega
      simp [hnot]

/-- Pack `(bit0, word, 0^{h+1})` into a `2*(h+1)`-bit word for the tag-check `D_{h+1}` call. -/
def packTagWord (h : ℕ) (flag : Bool) (tag : Word h) : Word (2 * (h + 1)) :=
  fun k =>
    if hk0 : k.val = 0 then flag
    else if hk : k.val ≤ h then tag ⟨k.val - 1, by omega⟩
    else false

private theorem packTagWord_inj {h : ℕ} {f₁ f₂ : Bool} {t₁ t₂ : Word h}
    (hEq : packTagWord h f₁ t₁ = packTagWord h f₂ t₂) :
    f₁ = f₂ ∧ t₁ = t₂ := by
  have hf : f₁ = f₂ := by
    have h0 := congrFun hEq ⟨0, by omega⟩
    simpa [packTagWord] using h0
  have ht : t₁ = t₂ := by
    funext j
    have hj := congrFun hEq ⟨j.val + 1, by omega⟩
    have hne : j.val + 1 ≠ 0 := by omega
    have hle : j.val + 1 ≤ h := by omega
    simpa [packTagWord, hne, hle] using hj
  exact ⟨hf, ht⟩

/-- First `D_{h+1}` word list checking that `tags` is a permutation (`list.tex`):
first `2^h` words `(0, tags i, 0^{h+1})`, second `2^h` words `(1, j, 0^{h+1})`. -/
def tagCheckWords {h : ℕ} (tags : Word h → Word h) : Fin (2 ^ (h + 1)) → Word (2 * (h + 1)) :=
  fun idx =>
    match splitHalfEquiv h idx with
    | (false, i) => packTagWord h false (tags i)
    | (true, j) => packTagWord h true j

/-- Pack `(addr, flag, payload, 0)` into a `2*(h+1)`-bit word for the payload-check `D_{h+1}` call. -/
def packPayloadWord (h : ℕ) (addr : Word h) (flag : Bool) (payload : Word h) :
    Word (2 * (h + 1)) :=
  fun k =>
    if hk1 : k.val < h then addr ⟨k.val, hk1⟩
    else if hk2 : k.val = h then flag
    else if hk3 : k.val < 2 * h + 1 then payload ⟨k.val - (h + 1), by omega⟩
    else false

private theorem packPayloadWord_inj {h : ℕ} {a₁ a₂ : Word h} {f₁ f₂ : Bool} {p₁ p₂ : Word h}
    (hEq : packPayloadWord h a₁ f₁ p₁ = packPayloadWord h a₂ f₂ p₂) :
    a₁ = a₂ ∧ f₁ = f₂ ∧ p₁ = p₂ := by
  have ha : a₁ = a₂ := by
    funext j
    have hj := congrFun hEq ⟨j.val, by omega⟩
    simpa [packPayloadWord, j.isLt] using hj
  have hf : f₁ = f₂ := by
    have hh := congrFun hEq ⟨h, by omega⟩
    simpa [packPayloadWord] using hh
  have hp : p₁ = p₂ := by
    funext j
    have hj := congrFun hEq ⟨j.val + h + 1, by omega⟩
    have h1 : ¬ (j.val + h + 1 < h) := by omega
    have h2 : j.val + h + 1 ≠ h := by omega
    have h3 : j.val + h + 1 < 2 * h + 1 := by omega
    have hsub : j.val + h + 1 - (h + 1) = j.val := by omega
    simpa [packPayloadWord, h1, h2, h3, hsub] using hj
  exact ⟨ha, hf, hp⟩

/-- Second `D_{h+1}` word list parameterized by selector bits `b : Word h → Bool` (`list.tex`):
* first `2^h` words: `(tags i, 0, xs i, 0)`
* second `2^h` words at `j`: reserve word `(j, 1, 0^h, 0)` when `b j = false` (weight `+1`),
  comparison word `(j, 0, ys j, 0)` when `b j = true` (weight `-1`). -/
def payloadCheckWords {h : ℕ} (tags xs ys : Word h → Word h) (b : Word h → Bool) :
    Fin (2 ^ (h + 1)) → Word (2 * (h + 1)) :=
  fun idx =>
    match splitHalfEquiv h idx with
    | (false, i) => packPayloadWord h (tags i) false (xs i)
    | (true, j) =>
        if b j then packPayloadWord h j false (ys j)
        else packPayloadWord h j true (fun _ => false)

private theorem tagCheckWords_injective_iff {h : ℕ} (tags : Word h → Word h) :
    Function.Injective (tagCheckWords tags) ↔ Function.Bijective tags := by
  rw [Fintype.bijective_iff_injective_and_card, and_iff_left rfl]
  have hinj_equiv : Function.Injective (tagCheckWords tags) ↔
      Function.Injective (fun p : Bool × Word h =>
        match p with
        | (false, i) => packTagWord h false (tags i)
        | (true, j) => packTagWord h true j) := by
    constructor
    · intro H p₁ p₂ hEq
      have := H (a₁ := (splitHalfEquiv h).symm p₁) (a₂ := (splitHalfEquiv h).symm p₂)
        (by simpa [tagCheckWords] using hEq)
      exact (splitHalfEquiv h).symm.injective this
    · intro H a₁ a₂ hEq
      exact (splitHalfEquiv h).injective (H hEq)
  rw [hinj_equiv]
  constructor
  · intro H i₁ i₂ hEq
    have := H (a₁ := (false, i₁)) (a₂ := (false, i₂)) (by simp [hEq])
    exact (Prod.mk.inj this).2
  · intro H ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ hEq
    cases b₁ <;> cases b₂
    · dsimp only at hEq
      obtain ⟨_, ht⟩ := packTagWord_inj hEq
      exact Prod.ext rfl (H ht)
    · dsimp only at hEq
      obtain ⟨hf, _⟩ := packTagWord_inj hEq
      cases hf
    · dsimp only at hEq
      obtain ⟨hf, _⟩ := packTagWord_inj hEq
      cases hf
    · dsimp only at hEq
      obtain ⟨_, ht⟩ := packTagWord_inj hEq
      exact Prod.ext rfl ht

private theorem payloadCheckWords_injective_iff {h : ℕ} {tags xs ys : Word h → Word h}
    (hbij : Function.Bijective tags) (b : Word h → Bool) :
    Function.Injective (payloadCheckWords tags xs ys b) ↔
      ∀ j : Word h, b j = true → xs ((Equiv.ofBijective tags hbij).symm j) ≠ ys j := by
  let e : Word h ≃ Word h := Equiv.ofBijective tags hbij
  have he_apply : ∀ i, e i = tags i := fun _ => rfl
  have hinj_equiv : Function.Injective (payloadCheckWords tags xs ys b) ↔
      Function.Injective (fun p : Bool × Word h =>
        match p with
        | (false, i) => packPayloadWord h (tags i) false (xs i)
        | (true, j) =>
            if b j then packPayloadWord h j false (ys j)
            else packPayloadWord h j true (fun _ => false)) := by
    constructor
    · intro H p₁ p₂ hEq
      have := H (a₁ := (splitHalfEquiv h).symm p₁) (a₂ := (splitHalfEquiv h).symm p₂)
        (by simpa [payloadCheckWords] using hEq)
      exact (splitHalfEquiv h).symm.injective this
    · intro H a₁ a₂ hEq
      exact (splitHalfEquiv h).injective (H hEq)
  rw [hinj_equiv]
  constructor
  · intro H j hbj hEq
    have hcol : packPayloadWord h (tags (e.symm j)) false (xs (e.symm j)) =
        (if b j then packPayloadWord h j false (ys j)
         else packPayloadWord h j true (fun _ => false)) := by
      simp only [hbj, ↓reduceIte]
      rw [← he_apply, e.apply_symm_apply, hEq]
    have := H (a₁ := (false, e.symm j)) (a₂ := (true, j)) hcol
    cases (Prod.mk.inj this).1
  · intro H ⟨f₁, u₁⟩ ⟨f₂, u₂⟩ hEq
    cases f₁ <;> cases f₂
    · dsimp only at hEq
      obtain ⟨ha, _, _⟩ := packPayloadWord_inj hEq
      exact Prod.ext rfl (hbij.1 ha)
    · dsimp only at hEq
      cases hbu : b u₂ with
      | false =>
          rw [hbu] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          obtain ⟨_, hf, _⟩ := packPayloadWord_inj hEq
          cases hf
      | true =>
          rw [hbu] at hEq; simp only [↓reduceIte] at hEq
          obtain ⟨htag, _, hpay⟩ := packPayloadWord_inj hEq
          have hu₁ : u₁ = e.symm u₂ := by
            apply e.injective; rw [he_apply, htag, e.apply_symm_apply]
          rw [hu₁] at hpay
          exact absurd hpay (H u₂ hbu)
    · dsimp only at hEq
      cases hbu : b u₁ with
      | false =>
          rw [hbu] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          obtain ⟨_, hf, _⟩ := packPayloadWord_inj hEq
          cases hf
      | true =>
          rw [hbu] at hEq; simp only [↓reduceIte] at hEq
          obtain ⟨htag, _, hpay⟩ := packPayloadWord_inj hEq
          have hu₂ : u₂ = e.symm u₁ := by
            apply e.injective; rw [he_apply, ← htag, e.apply_symm_apply]
          rw [hu₂] at hpay
          exact absurd hpay.symm (H u₁ hbu)
    · dsimp only at hEq
      cases hb1 : b u₁ <;> cases hb2 : b u₂ <;> simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hEq <;>
        obtain ⟨ha, hf, _⟩ := packPayloadWord_inj hEq
      · exact Prod.ext rfl ha
      · cases hf
      · cases hf
      · exact Prod.ext rfl ha

private theorem neg_one_pow_card_filter_eq_prod {K : Type*} [CommRing K] {α : Type*} [Fintype α]
    (b : α → Bool) :
    ((-1 : K) ^ (Finset.univ.filter fun j : α => b j = true).card) =
      ∏ j : α, if b j then (-1 : K) else 1 := by
  rw [← Finset.prod_filter (p := fun j => b j = true) (f := fun _ => (-1 : K))]
  simp [Finset.prod_const]

private theorem finset_prod_ite_one_zero {K : Type*} [CommRing K] {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (∏ j : α, if P j then (1 : K) else 0) = if ∀ j : α, P j then (1 : K) else 0 := by
  by_cases h : ∀ j : α, P j
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])

/-- **OpenAI's Characteristic-Free `Tag(h, h)` → Two-Call `D_{h+1}` Algebraic Identity (`list.tex`):**
In **EVERY** commutative ring `K` (including `𝔽₂ = ZMod 2` and Bitcoin's `𝔽_p = ZMod Secp256k1.p`),
the tagged-permutation tensor `Tag(h, h)` equals the product of the tag-check `D_{h+1}` call and
the signed sum over selector bits `b : Word h → Bool` of the payload-check `D_{h+1}` call:
`∏_j (1 - 1_{x_{π⁻¹(j)} ≠ y_j}) = ∏_j 1_{x_{π⁻¹(j)} = y_j}`. -/
theorem taggedPerm_eq_signed_distinctness_product (K : Type*) [CommRing K] (h : ℕ)
    (tags xs ys : Word h → Word h) :
    taggedPermTensor K h tags xs ys =
      listDistinctWords K (h + 1) (tagCheckWords tags) *
        ∑ b : Word h → Bool,
          ((-1 : K) ^ (Finset.univ.filter fun j : Word h => b j = true).card) *
            listDistinctWords K (h + 1) (payloadCheckWords tags xs ys b) := by
  by_cases hbij : Function.Bijective tags
  · let e : Word h ≃ Word h := Equiv.ofBijective tags hbij
    have htag1 : listDistinctWords K (h + 1) (tagCheckWords tags) = 1 := by
      unfold listDistinctWords
      simp only [(tagCheckWords_injective_iff tags).mpr hbij, ↓reduceIte]
    rw [htag1, one_mul]
    let f : Word h → Bool → K := fun j bit =>
      if bit then (if xs (e.symm j) ≠ ys j then (-1 : K) else 0) else 1
    have hterm : ∀ b : Word h → Bool,
        ((-1 : K) ^ (Finset.univ.filter fun j : Word h => b j = true).card) *
          listDistinctWords K (h + 1) (payloadCheckWords tags xs ys b) =
        ∏ j : Word h, f j (b j) := by
      intro b
      rw [neg_one_pow_card_filter_eq_prod]
      unfold listDistinctWords
      have hpay : (if Function.Injective (payloadCheckWords tags xs ys b) then (1 : K) else 0) =
          ∏ j : Word h, if b j = true → xs (e.symm j) ≠ ys j then (1 : K) else 0 := by
        rw [finset_prod_ite_one_zero]
        exact ite_congr (propext (payloadCheckWords_injective_iff hbij b)) (fun _ => rfl) (fun _ => rfl)
      rw [hpay, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [f]
      cases hb : b j <;> by_cases hneq : xs (e.symm j) ≠ ys j <;> simp [hneq]
    simp_rw [hterm]
    rw [← Fintype.prod_sum f]
    have hinner : ∀ j : Word h,
        (∑ bit : Bool, f j bit) = if xs (e.symm j) = ys j then (1 : K) else 0 := by
      intro j
      simp only [f, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      by_cases heq : xs (e.symm j) = ys j <;> simp [heq]
    simp_rw [hinner, finset_prod_ite_one_zero]
    unfold taggedPermTensor
    have hall : (∀ j : Word h, xs (e.symm j) = ys j) ↔ (∀ i : Word h, xs i = ys (tags i)) := by
      constructor
      · intro H i
        have := H (tags i)
        have hinv : e.symm (tags i) = i := e.symm_apply_apply i
        rwa [hinv] at this
      · intro H j
        have := H (e.symm j)
        have happ : tags (e.symm j) = j := e.apply_symm_apply j
        rwa [happ] at this
    exact ite_congr (propext ⟨fun H => hall.mpr H.2, fun H => ⟨hbij, hall.mp H⟩⟩)
      (fun _ => rfl) (fun _ => rfl)
  · unfold taggedPermTensor listDistinctWords
    have hnot : ¬ Function.Injective (tagCheckWords tags) :=
      fun hinj => hbij ((tagCheckWords_injective_iff tags).mp hinj)
    simp only [hbij, hnot, false_and, ↓reduceIte, zero_mul]

/-- Direct instantiation of `taggedPerm_eq_signed_distinctness_product` over `𝔽₂ = ZMod 2`. -/
theorem taggedPerm_eq_signed_distinctness_product_f2 (h : ℕ)
    (tags xs ys : Word h → Word h) :
    taggedPermTensor (ZMod 2) h tags xs ys =
      listDistinctWords (ZMod 2) (h + 1) (tagCheckWords tags) *
        ∑ b : Word h → Bool,
          ((-1 : ZMod 2) ^ (Finset.univ.filter fun j : Word h => b j = true).card) *
            listDistinctWords (ZMod 2) (h + 1) (payloadCheckWords tags xs ys b) :=
  taggedPerm_eq_signed_distinctness_product (ZMod 2) h tags xs ys

/-- Direct instantiation of `taggedPerm_eq_signed_distinctness_product` over Bitcoin's
`𝔽_p = ZMod Secp256k1.p`. -/
theorem taggedPerm_eq_signed_distinctness_product_secp_fp (h : ℕ)
    (tags xs ys : Word h → Word h) :
    taggedPermTensor (ZMod Secp256k1.p) h tags xs ys =
      listDistinctWords (ZMod Secp256k1.p) (h + 1) (tagCheckWords tags) *
        ∑ b : Word h → Bool,
          ((-1 : ZMod Secp256k1.p) ^ (Finset.univ.filter fun j : Word h => b j = true).card) *
            listDistinctWords (ZMod Secp256k1.p) (h + 1) (payloadCheckWords tags xs ys b) :=
  taggedPerm_eq_signed_distinctness_product (ZMod Secp256k1.p) h tags xs ys

/-! ### Part 3B. Direct `secp256k1` Batch Public-Key Distinctness Embedding of `D_w` -/

/-- Map a `2w`-bit word `u` to the nonzero scalar `decodeNat u + 1`. -/
def wordToSecpScalar {w : ℕ} (u : Word (2 * w)) : ℕ :=
  decodeNat u + 1

/-- Map a `2w`-bit word `u` to the valid nonzero `secp256k1` public key `(decodeNat u + 1) • G`. -/
def wordToSecpPoint {w : ℕ} (u : Word (2 * w)) : Secp256k1.Subgroup :=
  (wordToSecpScalar u) • Secp256k1.gen

/-- Map a `2w`-bit word `u` to its 257-bit SEC1 compressed `secp256k1` public key encoding. -/
noncomputable def wordToCompressedSecp {w : ℕ} (u : Word (2 * w)) : Fin 257 → Bool :=
  encodeCompressedSecp (wordToSecpScalar u)

theorem wordToSecpScalar_mem_Icc {w : ℕ} (hw : w ≤ 120) (u : Word (2 * w)) :
    wordToSecpScalar u ∈ Finset.Icc 1 (Secp256k1.n - 1) := by
  rw [Finset.mem_Icc]
  have hlt : decodeNat u < 2 ^ (2 * w) := decodeNat_lt u
  have hpow : 2 ^ (2 * w) ≤ 2 ^ 240 := Nat.pow_le_pow_right (by decide) (by omega)
  have h240 : 2 ^ 240 < 2 ^ 255 := by decide
  have hn : 2 ^ 255 ≤ Secp256k1.n := Secp256k1.n_bit_bounds.1
  unfold wordToSecpScalar
  omega

theorem wordToSecpPoint_ne_zero {w : ℕ} (hw : w ≤ 120) (u : Word (2 * w)) :
    wordToSecpPoint u ≠ 0 := by
  intro h0
  have hmem := Finset.mem_Icc.mp (wordToSecpScalar_mem_Icc hw u)
  have hlt : wordToSecpScalar u < Secp256k1.n := by
    have hn : 1 < Secp256k1.n := by decide
    omega
  have hdlog := secpDlog_nsmul_gen hlt
  change secpDlog (wordToSecpPoint u) = wordToSecpScalar u at hdlog
  rw [h0, secpDlog_zero] at hdlog
  omega

theorem encodeCompressedSecpPoint_wordToSecpPoint {w : ℕ} (hw : w ≤ 120) (u : Word (2 * w)) :
    encodeCompressedSecpPoint (wordToSecpPoint u) = wordToCompressedSecp u := by
  have hmem := Finset.mem_Icc.mp (wordToSecpScalar_mem_Icc hw u)
  have hlt : wordToSecpScalar u < Secp256k1.n := by
    have hn : 1 < Secp256k1.n := by decide
    omega
  unfold encodeCompressedSecpPoint wordToCompressedSecp
  simp only [wordToSecpPoint_ne_zero hw u, ↓reduceIte,
    show secpDlog (wordToSecpPoint u) = wordToSecpScalar u from secpDlog_nsmul_gen hlt]

/-- For every `w ≤ 120`, the map `u ↦ encodeCompressedSecp (decodeNat u + 1)` injects all `2^(2w)`
words into valid 257-bit compressed `secp256k1` public keys (via `encodeCompressedSecp_injOn`
and `Secp256k1.n ≥ 2^255`). -/
theorem wordToCompressedSecp_injective {w : ℕ} (hw : w ≤ 120) :
    Function.Injective (wordToCompressedSecp (w := w)) := by
  intro u₁ u₂ hEq
  have hsc : wordToSecpScalar u₁ = wordToSecpScalar u₂ :=
    encodeCompressedSecp_injOn (wordToSecpScalar_mem_Icc hw u₁)
      (wordToSecpScalar_mem_Icc hw u₂) hEq
  unfold wordToSecpScalar at hsc
  exact decodeNat_injective (by omega)

theorem wordToSecpPoint_injective {w : ℕ} (hw : w ≤ 120) :
    Function.Injective (wordToSecpPoint (w := w)) := by
  intro u₁ u₂ hEq
  apply wordToCompressedSecp_injective hw
  rw [← encodeCompressedSecpPoint_wordToSecpPoint hw u₁,
    ← encodeCompressedSecpPoint_wordToSecpPoint hw u₂, hEq]

/-- **Unconditional `secp256k1` Batch Public-Key Distinctness Embedding (`D_w`):**
For EVERY `w ≤ 120`, EVERY commutative ring `K` (including `ZMod 2` and `ZMod Secp256k1.p`), and
EVERY `Cslib` `BoolCircuit (2 ^ w * 257) 1` testing pairwise distinctness of `2 ^ w` valid
compressed 257-bit `secp256k1` public keys (e.g., batch Taproot/UTXO duplicate-key screening):
1. Compiling `C` produces a `TrivalentBitNet K (2 ^ w * 257)` `N` of linear volume
   `netVolume N ≤ 9 * (2 ^ w * 257 + C.size) + 10`, AND
2. Evaluating `N` on the injective `secp256k1` compressed public-key encoding
   `W ↦ encodeCompressedSecpTuple (fun i => wordToSecpPoint (W i))` computes
   `listDistinctTensor K w` **EXACTLY** on every input list `W`! -/
theorem secp256k1_batch_pubkey_distinctness_embeds_Dw (K : Type*) [CommRing K] {w : ℕ}
    (hw : w ≤ 120) (C : BoolCircuit (2 ^ w * 257) 1)
    (hcomp : ∀ Ps : Fin (2 ^ w) → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 = decide (Function.Injective Ps)) :
    ∃ N : TrivalentBitNet K (2 ^ w * 257),
      netVolume N ≤ 9 * (2 ^ w * 257 + C.size) + 10 ∧
      ∀ W : Fin (2 ^ w) → Word (2 * w),
        N.evalNet (encodeCompressedSecpTuple (fun i => wordToSecpPoint (W i))) =
          listDistinctTensor K w (flattenWords W) := by
  refine ⟨boolCircuit1_to_trivalentBitNet K C,
    boolCircuit1_to_trivalentBitNet_volume_linear K C, fun W => ?_⟩
  rw [boolCircuit1_to_trivalentBitNet_sound, hcomp]
  unfold listDistinctTensor listDistinctWords
  rw [unflattenWords_flattenWords]
  have hiff : Function.Injective (fun i => wordToSecpPoint (W i)) ↔ Function.Injective W := by
    constructor
    · intro h i j hij
      exact h (by simp [hij])
    · intro h i j hij
      exact h (wordToSecpPoint_injective hw hij)
  by_cases h : Function.Injective W
  · simp [h, hiff.mpr h]
  · have h' : ¬ Function.Injective (fun i => wordToSecpPoint (W i)) :=
      fun hp => h (hiff.mp hp)
    simp [h, h']

/-- Direct `𝔽₂ = ZMod 2` instantiation of `secp256k1_batch_pubkey_distinctness_embeds_Dw`. -/
theorem secp256k1_batch_pubkey_distinctness_embeds_Dw_f2 {w : ℕ} (hw : w ≤ 120)
    (C : BoolCircuit (2 ^ w * 257) 1)
    (hcomp : ∀ Ps : Fin (2 ^ w) → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 = decide (Function.Injective Ps)) :
    ∃ N : TrivalentBitNet (ZMod 2) (2 ^ w * 257),
      netVolume N ≤ 9 * (2 ^ w * 257 + C.size) + 10 ∧
      ∀ W : Fin (2 ^ w) → Word (2 * w),
        N.evalNet (encodeCompressedSecpTuple (fun i => wordToSecpPoint (W i))) =
          listDistinctTensor (ZMod 2) w (flattenWords W) :=
  secp256k1_batch_pubkey_distinctness_embeds_Dw (ZMod 2) hw C hcomp

/-- Direct Bitcoin `𝔽_p = ZMod Secp256k1.p` instantiation of
`secp256k1_batch_pubkey_distinctness_embeds_Dw`. -/
theorem secp256k1_batch_pubkey_distinctness_embeds_Dw_fp {w : ℕ} (hw : w ≤ 120)
    (C : BoolCircuit (2 ^ w * 257) 1)
    (hcomp : ∀ Ps : Fin (2 ^ w) → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 = decide (Function.Injective Ps)) :
    ∃ N : TrivalentBitNet (ZMod Secp256k1.p) (2 ^ w * 257),
      netVolume N ≤ 9 * (2 ^ w * 257 + C.size) + 10 ∧
      ∀ W : Fin (2 ^ w) → Word (2 * w),
        N.evalNet (encodeCompressedSecpTuple (fun i => wordToSecpPoint (W i))) =
          listDistinctTensor (ZMod Secp256k1.p) w (flattenWords W) :=
  secp256k1_batch_pubkey_distinctness_embeds_Dw (ZMod Secp256k1.p) hw C hcomp

/-- Zero-padding input map embedding `2^w` words of `2w` bits into `2^w` 257-bit compressed-key
slots (valid for all `w ≤ 120`, since `2 * 120 = 240 ≤ 257`). -/
def zeroPadKeyInMap (w : ℕ) :
    Fin (2 ^ w * 257) → Bool ⊕ Fin (2 ^ w * (2 * w)) :=
  fun idx =>
    let r := idx.val % 257
    if hr : r < 2 * w then
      .inr ⟨(idx.val / 257) * (2 * w) + r, by
        have hq : idx.val / 257 < 2 ^ w := Nat.div_lt_of_lt_mul (by omega)
        have hq1 : idx.val / 257 + 1 ≤ 2 ^ w := hq
        have hmul : (idx.val / 257 + 1) * (2 * w) ≤ 2 ^ w * (2 * w) :=
          Nat.mul_le_mul_right (2 * w) hq1
        rw [Nat.add_mul, one_mul] at hmul
        omega⟩
    else
      .inl false

private theorem size_boolCircuit_substPosConst_le {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m) :
    (boolCircuit_substPosConst C inMap).size ≤ C.size + 1 := by
  have hcons := simplifyProgram_size_add_eliminated inMap C.program
  unfold boolCircuit_substPosConst
  dsimp only
  cases (simplifyProgram inMap C.program).env (C.outputs 0) <;> dsimp only <;> omega

/-- **Zero-Overhead Bitstring Restriction to Exact `TrivalentBitNet K (2^w * (2 * w))` for `D_w`:**
Any `Cslib` `BoolCircuit (2^w * 257) 1` testing pairwise distinctness on 257-bit compressed
key bitstrings (which automatically decides batch `secp256k1` public-key distinctness via
`encodeCompressedSecpPoint_injective`) restricts via `GateElimFloor.boolCircuit_substPosConst`
with at most `+1` gate and compiles directly into a `TrivalentBitNet K (2^w * (2 * w))` whose
contraction equals `listDistinctTensor K w` on **EVERY** input `x`, with linear volume
`≤ 9 * (2^w * (2 * w) + C.size) + 19`. -/
theorem secp256k1_bitstring_distinctness_to_Dw_trivalentNet (K : Type*) [CommRing K] {w : ℕ}
    (hw : w ≤ 120) (C : BoolCircuit (2 ^ w * 257) 1)
    (hcomp : ∀ ks : Fin (2 ^ w) → (Fin 257 → Bool),
      evalBool C (flattenWords ks) 0 = decide (Function.Injective ks)) :
    (∀ Ps : Fin (2 ^ w) → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 = decide (Function.Injective Ps)) ∧
    ∃ N : TrivalentBitNet K (2 ^ w * (2 * w)),
      netVolume N ≤ 9 * (2 ^ w * (2 * w) + C.size) + 19 ∧
      ∀ x : Fin (2 ^ w * (2 * w)) → Bool, N.evalNet x = listDistinctTensor K w x := by
  constructor
  · intro Ps
    have hflat : encodeCompressedSecpTuple Ps =
        flattenWords (fun i => encodeCompressedSecpPoint (Ps i)) := by
      funext idx
      unfold encodeCompressedSecpTuple flattenWords
      have h257 : (257 : ℕ) ≠ 0 := by decide
      simp [h257]
    rw [hflat, hcomp]
    have hiff : Function.Injective (fun i => encodeCompressedSecpPoint (Ps i)) ↔
        Function.Injective Ps :=
      ⟨fun h i j hij => h (by simp [hij]),
       fun h i j hij => h (encodeCompressedSecpPoint_injective hij)⟩
    by_cases h : Function.Injective Ps
    · simp [h, hiff.mpr h]
    · have h' : ¬ Function.Injective (fun i => encodeCompressedSecpPoint (Ps i)) :=
        fun hp => h (hiff.mp hp)
      simp [h, h']
  · let C' : BoolCircuit (2 ^ w * (2 * w)) 1 := boolCircuit_substPosConst C (zeroPadKeyInMap w)
    refine ⟨boolCircuit1_to_trivalentBitNet K C', ?_, fun x => ?_⟩
    · have hv := boolCircuit1_to_trivalentBitNet_volume_linear K C'
      have hs : C'.size ≤ C.size + 1 := size_boolCircuit_substPosConst_le C (zeroPadKeyInMap w)
      omega
    · rw [boolCircuit1_to_trivalentBitNet_sound]
      change (if evalBool (boolCircuit_substPosConst C (zeroPadKeyInMap w)) x 0 = true
        then (1 : K) else 0) = listDistinctTensor K w x
      rw [eval_boolCircuit_substPosConst]
      let W : Fin (2 ^ w) → Word (2 * w) := unflattenWords (2 ^ w) (2 * w) x
      let padded : Fin (2 ^ w) → (Fin 257 → Bool) := fun i j =>
        if hj : j.val < 2 * w then W i ⟨j.val, hj⟩ else false
      have heval : evalInMap (zeroPadKeyInMap w) x = flattenWords padded := by
        funext idx
        unfold evalInMap zeroPadKeyInMap flattenWords padded W unflattenWords
        have h257 : (257 : ℕ) ≠ 0 := by decide
        simp only [h257, ↓reduceDIte]
        split_ifs with hr <;> rfl
      rw [heval, hcomp]
      have hpad_inj : Function.Injective padded ↔ Function.Injective W := by
        constructor
        · intro h i j hij
          apply h
          funext b
          dsimp only [padded]
          split_ifs with hb
          · exact congrFun hij ⟨b.val, hb⟩
          · rfl
        · intro h i j hij
          apply h
          funext b
          have hb : b.val < 257 := by have := b.isLt; omega
          have hbit := congrFun hij ⟨b.val, hb⟩
          simpa [padded, b.isLt] using hbit
      unfold listDistinctTensor listDistinctWords
      change (if decide (Function.Injective padded) = true then (1 : K) else 0) =
        if Function.Injective W then (1 : K) else 0
      by_cases h : Function.Injective W
      · simp [h, hpad_inj.mpr h]
      · have h' : ¬ Function.Injective padded := fun hp => h (hpad_inj.mp hp)
        simp [h, h']

end RhoFloor.BitTensorGauge
