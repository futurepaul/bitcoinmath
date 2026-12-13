module

public import RhoFloor.Compression
public import RhoFloor.Secp256k1
public import RhoFloor.AlgebraicFloor
public import Mathlib.Data.Finset.Powerset

/-!
# Shallow Circuit (`AC⁰`) Floor via Razborov's Compression Switching Lemma & Compressed `secp256k1` Edges

This module weaponizes `RhoFloor.Compression.lossless_incompressibility` to carve out the entire
**constant-depth unbounded-fan-in Boolean circuit (`AC⁰`)** continent of the haystack, and connects
it directly to Bitcoin's compressed `secp256k1` public-key representation:

1. **Razborov's Compression Proof of Håstad's Switching Lemma (`razborov_switching_lemma`,
   `hastad_switching_ratio`):**
   * Formalizes clean `w`-DNFs, restrictions with exactly `p` stars (`ResSpace n p`), and the
     canonical decision tree `canonicalDT F ρ`.
   * Constructs Razborov's explicit lossless encoder/decoder mapping every bad restriction
     `ρ ∈ ResSpace n p` (`s ≤ (canonicalDT F ρ).depth`) into `ResSpace n (p - s) × (Fin s → Fin w × Bool × Bool)`.
   * Calls **`RhoFloor.Compression.lossless_incompressibility`** directly to prove:
     $$|\mathrm{BadRes}| \le |\mathrm{ResSpace}\ n\ (p - s)| \cdot (4 w)^s,$$
     and hence the exact integer switching inequality (with constant `8`!):
     $$(n - p + 1)^s \cdot |\mathrm{BadRes}| \le (8 p w)^s \cdot |\mathrm{ResSpace}\ n\ p|.$$

2. **Exponential Depth-`d` Layered-DAG `AC⁰` Lower Bound (`AC0Circuit`, `ac0_switching_collapse`,
   `ac0_floor_of_subcube_sensitive`, `parity_not_in_AC0`):**
   * Formalizes genuine **layered DAG** unbounded-fan-in `AC⁰` circuits (arbitrary fan-out across
     `d` alternating `OR`/`AND` layers of total gate count `S`).
   * Applies iterative switching + union bound across layers `1, ..., d - 1` to prove that every
     depth-`d` (`d ≥ 2`) `AC⁰` circuit of size `S < 2 ^ s` collapses under a `p_final`-star
     restriction to a single clean `s`-DNF or `s`-CNF whenever `32 * (32 * s)^(d - 2) * p_final ≤ n`.
   * Instantiates on `Parity n` to prove Håstad's optimal exponential bound: whenever
     `32 * (32 * s)^(d - 2) * (s + 1) ≤ n`, every depth-`d` `AC⁰` circuit computing `Parity n`
     must have **`2 ^ s ≤ S`** (i.e., `S = 2 ^ Ω(n ^ (1 / (d - 1)))`).
   * Exposes the general conditional bridge `ac0_floor_of_subcube_sensitive` for arbitrary Boolean
     functions (making explicit the open subcube-sensitivity frontier for `secp256k1` ECDLP).

3. **Direct Compressed `secp256k1` Boolean Edges (`encodeCompressedSecp`, `encodeCompressedSecp_injOn`,
   `secp256k1_lsb_negation_flip`, `secp256k1_lsb_dnf_reads_sign`,
   `secp256k1_compressed_tree_depth_ge_256`, `secp256k1_compressed_half_tree_depth_ge_255`):**
   * Formalizes Bitcoin's 257-bit SEC1 compressed public key (`256`-bit `x` + `1`-bit `y`-parity).
   * Proves injectivity on all `n - 1` non-zero keys, proves flipping bit `256` (`y`-parity)
     always negates the key and **always flips the private key's LSB (bit 0)** (since `n` is odd),
     proves every satisfiable term in any DNF for `secp256k1` LSB must read bit `256`, and proves
     exact (`≥ 256`) and `50%`-approximate (`≥ 255`) decision-tree depth lower bounds.
-/

@[expose] public section

namespace RhoFloor.AC0Floor

open RhoFloor.Compression
open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor

/-! ## 1. Literals, Clean `w`-DNFs, Restrictions, and Decision Trees -/

/-- A Boolean literal specifying `x_var = val` (`val = true` is `x_var`, `val = false` is `¬x_var`). -/
structure Literal (n : ℕ) where
  var : Fin n
  val : Bool
deriving DecidableEq

/-- A conjunction (term) of literals. -/
abbrev Term (n : ℕ) := List (Literal n)

/-- A Disjunctive Normal Form formula (disjunction of terms). -/
abbrev DNF (n : ℕ) := List (Term n)

/-- A partial restriction `ρ : Fin n → Option Bool` (`none` = star/free, `some b` = fixed to `b`). -/
abbrev Restriction (n : ℕ) := Fin n → Option Bool

/-- Update restriction `ρ` at coordinate `v` to `b : Option Bool`. -/
def Restriction.set {n : ℕ} (ρ : Restriction n) (v : Fin n) (b : Option Bool) : Restriction n :=
  fun i => if i = v then b else ρ i

/-- Total assignment `x : Fin n → Bool` extends restriction `ρ` if it agrees on all fixed coordinates. -/
def Extends {n : ℕ} (x : Fin n → Bool) (ρ : Restriction n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, ρ i = some b → x i = b

/-- The set of star (unassigned / `none`) coordinates of restriction `ρ`. -/
def stars {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ρ i = none

/-- The space of all restrictions on `n` variables leaving **exactly `p` stars**. -/
abbrev ResSpace (n p : ℕ) := { ρ : Restriction n // (stars ρ).card = p }

/-- Evaluate a term on total Boolean assignment `x`. -/
def evalTerm {n : ℕ} (C : Term n) (x : Fin n → Bool) : Bool :=
  C.all fun ℓ => decide (x ℓ.var = ℓ.val)

/-- Evaluate a DNF on total Boolean assignment `x`. -/
def evalDNF {n : ℕ} (F : DNF n) (x : Fin n → Bool) : Bool :=
  F.any fun C => evalTerm C x

/-- Does restriction `ρ` falsify term `C` (fix some literal of `C` to the opposite value)? -/
def termFalsified {n : ℕ} (C : Term n) (ρ : Restriction n) : Bool :=
  C.any fun ℓ => decide (ρ ℓ.var = some (!ℓ.val))

/-- The free (still `none` under `ρ`) literals of term `C`, in their original order. -/
def termFreeLits {n : ℕ} (C : Term n) (ρ : Restriction n) : List (Literal n) :=
  C.filter fun ℓ => (ρ ℓ.var).isNone

/-- A DNF `F` is a **clean `w`-DNF** if every term has length `≤ w` and distinct variables. -/
def IsCleanDNF {n : ℕ} (w : ℕ) (F : DNF n) : Prop :=
  ∀ C ∈ F, C.length ≤ w ∧ (C.map Literal.var).Nodup

/-- Boolean decision tree on `Fin n → Bool`. -/
inductive DecTree (n : ℕ) : Type where
  | leaf (b : Bool) : DecTree n
  | branch (var : Fin n) (lo hi : DecTree n) : DecTree n

/-- Depth (maximum number of queried variables on any root-to-leaf path) of a `DecTree`. -/
def DecTree.depth {n : ℕ} : DecTree n → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => max lo.depth hi.depth + 1

/-- Evaluate a `DecTree` on input `x : Fin n → Bool`. -/
def DecTree.eval {n : ℕ} : DecTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Negate all leaves of a `DecTree` (preserving depth). -/
def DecTree.negate {n : ℕ} : DecTree n → DecTree n
  | .leaf b => .leaf (!b)
  | .branch v lo hi => .branch v lo.negate hi.negate

theorem DecTree.depth_negate {n : ℕ} (t : DecTree n) : t.negate.depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihl ihr => simp [negate, depth, ihl, ihr]

theorem DecTree.eval_negate {n : ℕ} (t : DecTree n) (x : Fin n → Bool) :
    t.negate.eval x = !(t.eval x) := by
  induction t with
  | leaf _ => rfl
  | branch v _ _ ihl ihr =>
      simp only [negate, eval]
      split_ifs <;> simp [ihl, ihr]

/-! ### Helper Lemmas on `Restriction.set`, `stars`, and `ResSpace` Cardinality -/

private theorem stars_set_some {n : ℕ} (ρ : Restriction n) {v : Fin n} (_hv : ρ v = none) (b : Bool) :
    stars (ρ.set v (some b)) = (stars ρ).erase v := by
  ext i
  rw [stars, stars, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
  by_cases h : i = v
  · subst h; simp [Restriction.set]
  · simp [Restriction.set, h]

private theorem card_stars_set_some {n : ℕ} (ρ : Restriction n) {v : Fin n} (hv : ρ v = none) (b : Bool) :
    (stars (ρ.set v (some b))).card + 1 = (stars ρ).card := by
  rw [stars_set_some ρ hv b]
  have hmem : v ∈ stars ρ := by simp [stars, hv]
  have hpos : 0 < (stars ρ).card := Finset.card_pos.mpr ⟨v, hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

private theorem stars_set_none {n : ℕ} (ρ : Restriction n) {v : Fin n} (_hv : ρ v ≠ none) :
    stars (ρ.set v none) = insert v (stars ρ) := by
  ext i
  by_cases h : i = v
  · subst h; simp [stars, Restriction.set]
  · simp [stars, Restriction.set, h]

/-- Exact cardinality of `ResSpace n p`: `n.choose p * 2 ^ (n - p)`. -/
theorem card_resSpace (n p : ℕ) :
    Fintype.card (ResSpace n p) = n.choose p * 2 ^ (n - p) := by
  classical
  let e : ResSpace n p ≃
      Σ (S : { S : Finset (Fin n) // S.card = p }), ({ i : Fin n // i ∈ S.1ᶜ } → Bool) :=
    { toFun := fun ⟨ρ, hρ⟩ =>
        ⟨⟨stars ρ, hρ⟩, fun ⟨i, hi⟩ =>
          (ρ i).get (Option.isSome_iff_ne_none.mpr fun h =>
            Finset.mem_compl.mp hi (by simp [stars, h]))⟩
      invFun := fun ⟨⟨S, hS⟩, vals⟩ =>
        ⟨fun i => if h : i ∈ S then none else some (vals ⟨i, Finset.mem_compl.mpr h⟩), by
          have heq : stars (fun i => if h : i ∈ S then none else some (vals ⟨i, Finset.mem_compl.mpr h⟩)) = S := by
            ext i
            simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h : i ∈ S <;> simp [h]
          rw [heq, hS]⟩
      left_inv := fun ⟨ρ, hρ⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i ∈ stars ρ
        · simp only [h, ↓reduceDIte]
          simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h.symm
        · simp only [h, ↓reduceDIte, Option.some_get]
      right_inv := fun ⟨⟨S, hS⟩, vals⟩ => by
        dsimp only
        have hst : stars (fun i => if h : i ∈ S then none else some (vals ⟨i, Finset.mem_compl.mpr h⟩)) = S := by
          ext i
          simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ S <;> simp [h]
        refine Sigma.ext (Subtype.ext hst) ?_
        refine Function.hfunext (by dsimp only; rw [hst]) fun x y hxy => ?_
        rcases x with ⟨i, hi⟩
        rcases y with ⟨j, hj⟩
        have hij : i = j := by
          have := (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hst])).mp hxy
          exact this
        subst hij
        have hnot : i ∉ S := Finset.mem_compl.mp hj
        simp only [hnot, ↓reduceDIte, Option.get_some, heq_eq_eq] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have heach : ∀ S : { S : Finset (Fin n) // S.card = p },
      Fintype.card ({ i : Fin n // i ∈ S.1ᶜ } → Bool) = 2 ^ (n - p) := by
    intro ⟨S, hS⟩
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hpow : Fintype.card { S : Finset (Fin n) // S.card = p } =
      (Finset.powersetCard p (Finset.univ : Finset (Fin n))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact integer ratio lemma between `ResSpace n (p - s)` and `ResSpace n p`:
$$(n - p + 1)^s \cdot |\mathrm{ResSpace}\ n\ (p - s)| \le (2 p)^s \cdot |\mathrm{ResSpace}\ n\ p|.$$ -/
theorem card_resSpace_ratio {n p s : ℕ} (hsp : s ≤ p) (hpn : p ≤ n) :
    (n - p + 1) ^ s * Fintype.card (ResSpace n (p - s)) ≤
      (2 * p) ^ s * Fintype.card (ResSpace n p) := by
  rw [card_resSpace, card_resSpace]
  -- Prove by induction on `k ≤ s` that `(n - p + 1)^k * C(n, p - k) * 2^(n - (p - k)) ≤ (2*p)^k * C(n, p) * 2^(n - p)`.
  have hstep : ∀ k : ℕ, k ≤ p →
      (n - p + 1) ^ k * (n.choose (p - k) * 2 ^ (n - (p - k))) ≤
        (2 * p) ^ k * (n.choose p * 2 ^ (n - p)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        -- Use `(p - k) * C(n, p - k) = (n - (p - (k + 1))) * C(n, p - (k + 1))`!
        have hbinom : (p - k) * n.choose (p - k) = (n - (p - (k + 1))) * n.choose (p - (k + 1)) := by
          have hsucc : p - (k + 1) + 1 = p - k := by omega
          have h1 := Nat.choose_succ_right_eq n (p - (k + 1))
          rw [hsucc] at h1
          linarith
        have hone : (n - p + 1) * (n.choose (p - (k + 1)) * 2 ^ (n - (p - (k + 1)))) ≤
            (2 * p) * (n.choose (p - k) * 2 ^ (n - (p - k))) := by
          have hpow2 : 2 ^ (n - (p - (k + 1))) = 2 * 2 ^ (n - (p - k)) := by
            have he : n - (p - (k + 1)) = n - (p - k) + 1 := by omega
            rw [he, pow_succ']
          rw [hpow2]
          have hle1 : n - p + 1 ≤ n - (p - (k + 1)) := by omega
          have hle2 : p - k ≤ p := by omega
          calc (n - p + 1) * (n.choose (p - (k + 1)) * (2 * 2 ^ (n - (p - k))))
              = ((n - p + 1) * n.choose (p - (k + 1))) * (2 * 2 ^ (n - (p - k))) := by ring
            _ ≤ ((n - (p - (k + 1))) * n.choose (p - (k + 1))) * (2 * 2 ^ (n - (p - k))) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle1)
            _ = ((p - k) * n.choose (p - k)) * (2 * 2 ^ (n - (p - k))) := by rw [← hbinom]
            _ ≤ (p * n.choose (p - k)) * (2 * 2 ^ (n - (p - k))) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle2)
            _ = (2 * p) * (n.choose (p - k) * 2 ^ (n - (p - k))) := by ring
        calc (n - p + 1) ^ (k + 1) * (n.choose (p - (k + 1)) * 2 ^ (n - (p - (k + 1))))
            = (n - p + 1) ^ k * ((n - p + 1) * (n.choose (p - (k + 1)) * 2 ^ (n - (p - (k + 1))))) := by
                rw [pow_succ]; ring
          _ ≤ (n - p + 1) ^ k * ((2 * p) * (n.choose (p - k) * 2 ^ (n - (p - k)))) :=
                Nat.mul_le_mul_left _ hone
          _ = (2 * p) * ((n - p + 1) ^ k * (n.choose (p - k) * 2 ^ (n - (p - k)))) := by ring
          _ ≤ (2 * p) * ((2 * p) ^ k * (n.choose p * 2 ^ (n - p))) :=
                Nat.mul_le_mul_left _ (ih (by omega))
          _ = (2 * p) ^ (k + 1) * (n.choose p * 2 ^ (n - p)) := by rw [pow_succ']; ring
  exact hstep s hsp

/-! ## 2. Canonical Decision Tree & Razborov's Lossless Compression Proof of Håstad's Switching Lemma -/

/-- Expand a list of literals into a complete binary tree querying each variable in order,
continuing at every leaf with `cont`. -/
def expandLits {n : ℕ} (cont : Restriction n → DecTree n) (ρ : Restriction n) :
    List (Literal n) → DecTree n
  | [] => cont ρ
  | ℓ :: rest =>
      .branch ℓ.var
        (expandLits cont (ρ.set ℓ.var (some false)) rest)
        (expandLits cont (ρ.set ℓ.var (some true)) rest)

/-- Fuel-bounded Canonical Decision Tree `canonicalDTFuel F fuel ρ` for DNF `F` under restriction `ρ`. -/
def canonicalDTFuel {n : ℕ} (F : DNF n) : ℕ → Restriction n → DecTree n
  | 0, _ => .leaf false
  | fuel + 1, ρ =>
      match F.find? fun C => !termFalsified C ρ with
      | none => .leaf false
      | some C =>
          match termFreeLits C ρ with
          | [] => .leaf true
          | ℓ :: rest => expandLits (canonicalDTFuel F fuel) ρ (ℓ :: rest)

/-- The **Canonical Decision Tree `canonicalDT F ρ`** for DNF `F` under restriction `ρ`
(with sufficient fuel `(stars ρ).card + 1` so it never truncates). -/
def canonicalDT {n : ℕ} (F : DNF n) (ρ : Restriction n) : DecTree n :=
  canonicalDTFuel F ((stars ρ).card + 1) ρ

private theorem setMany_stars_card {n : ℕ} (L : List (Literal n)) :
    ∀ (ρ : Restriction n), (∀ ℓ ∈ L, ρ ℓ.var = none) → (L.map Literal.var).Nodup →
      ∀ (b : List Bool),
      (stars (L.zip b |>.foldl (fun r p => r.set p.1.var (some p.2)) ρ)).card + min L.length b.length =
        (stars ρ).card := by
  induction L with
  | nil => intro _ _ _ _; simp
  | cons ℓ rest ih =>
      intro ρ hfree hnodup b
      cases b with
      | nil => simp
      | cons b₀ brest =>
          simp only [List.zip_cons_cons, List.foldl_cons, List.length_cons]
          have hℓ_free : ρ ℓ.var = none := hfree ℓ List.mem_cons_self
          have hnodup' := List.nodup_cons.mp hnodup
          have hrest_free : ∀ ℓ' ∈ rest, (ρ.set ℓ.var (some b₀)) ℓ'.var = none := by
            intro ℓ' hℓ'
            have hne : ℓ'.var ≠ ℓ.var := fun h => hnodup'.1 (h ▸ List.mem_map_of_mem hℓ')
            simp [Restriction.set, hne, hfree ℓ' (List.mem_cons_of_mem _ hℓ')]
          have hrec := ih (ρ.set ℓ.var (some b₀)) hrest_free hnodup'.2 brest
          have h1 := card_stars_set_some ρ hℓ_free b₀
          omega

/-- Fuel irrelevance: `canonicalDTFuel F fuel ρ` is independent of `fuel` whenever `(stars ρ).card < fuel`. -/
private theorem canonicalDTFuel_eq_of_gt {n w : ℕ} {F : DNF n} (hF : IsCleanDNF w F) :
    ∀ (m : ℕ) (ρ : Restriction n), (stars ρ).card = m →
      ∀ (f₁ f₂ : ℕ), m < f₁ → m < f₂ →
        canonicalDTFuel F f₁ ρ = canonicalDTFuel F f₂ ρ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro ρ hm f₁ f₂ hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ f₁ =>
        cases f₂ with
        | zero => omega
        | succ f₂ =>
          simp only [canonicalDTFuel]
          cases hfind : F.find? fun C => !termFalsified C ρ with
          | none => rfl
          | some C =>
            dsimp only
            have hCmem : C ∈ F := List.mem_of_find?_eq_some hfind
            have hCnodup : (C.map Literal.var).Nodup := (hF C hCmem).2
            cases hL : termFreeLits C ρ with
            | nil => rfl
            | cons ℓ rest =>
              dsimp only
              have hL_free : ∀ ℓ' ∈ ℓ :: rest, ρ ℓ'.var = none := by
                intro ℓ' hℓ'
                rw [← hL] at hℓ'
                have hspec := (List.mem_filter.mp hℓ').2
                exact Option.isNone_iff_eq_none.mp hspec
              have hL_nodup : ((ℓ :: rest).map Literal.var).Nodup := by
                rw [← hL]
                exact hCnodup.sublist ((List.filter_sublist).map Literal.var)
              have hexp : ∀ (L : List (Literal n)) (ρ' : Restriction n),
                  (∀ ℓ' ∈ L, ρ' ℓ'.var = none) →
                  (L.map Literal.var).Nodup →
                  (stars ρ').card < m + L.length →
                  expandLits (canonicalDTFuel F f₁) ρ' L = expandLits (canonicalDTFuel F f₂) ρ' L := by
                intro L
                induction L with
                | nil =>
                    intro ρ' _ _ hlt
                    simp only [expandLits]
                    simp only [List.length_nil, Nat.add_zero] at hlt
                    exact ih (stars ρ').card hlt ρ' rfl f₁ f₂ (by omega) (by omega)
                | cons a as iha =>
                    intro ρ' hfree' hnod' hlt'
                    simp only [expandLits]
                    have ha_free : ρ' a.var = none := hfree' a List.mem_cons_self
                    have hnod_cons := List.nodup_cons.mp hnod'
                    have hsub_free : ∀ (b : Bool), ∀ ℓ' ∈ as, (ρ'.set a.var (some b)) ℓ'.var = none := by
                      intro b ℓ' hℓ'
                      have hne : ℓ'.var ≠ a.var := fun h => hnod_cons.1 (h ▸ List.mem_map_of_mem hℓ')
                      simp [Restriction.set, hne, hfree' ℓ' (List.mem_cons_of_mem _ hℓ')]
                    have hcard_b : ∀ b : Bool, (stars (ρ'.set a.var (some b))).card + 1 = (stars ρ').card :=
                      fun b => card_stars_set_some ρ' ha_free b
                    congr 1
                    · exact iha _ (hsub_free false) hnod_cons.2 (by have := hcard_b false; simp only [List.length_cons] at hlt'; omega)
                    · exact iha _ (hsub_free true) hnod_cons.2 (by have := hcard_b true; simp only [List.length_cons] at hlt'; omega)
              exact hexp (ℓ :: rest) ρ hL_free hL_nodup (by simp only [List.length_cons, hm]; omega)

/-- **Correctness of `canonicalDT`:** for every clean DNF `F`, restriction `ρ`, and assignment `x`
extending `ρ`, `(canonicalDT F ρ).eval x = evalDNF F x`! -/
theorem canonicalDT_eval {n w : ℕ} {F : DNF n} (hF : IsCleanDNF w F) :
    ∀ (ρ : Restriction n) (x : Fin n → Bool), Extends x ρ →
      (canonicalDT F ρ).eval x = evalDNF F x := by
  have hgo : ∀ (m : ℕ) (ρ : Restriction n) (x : Fin n → Bool),
      (stars ρ).card = m → Extends x ρ →
      (canonicalDT F ρ).eval x = evalDNF F x := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ρ x hm hext
      unfold canonicalDT
      rw [hm]
      simp only [canonicalDTFuel]
      cases hfind : F.find? fun C => !termFalsified C ρ with
      | none =>
          simp only [DecTree.eval]
          symm
          rw [evalDNF, Bool.eq_false_iff]
          intro htrue
          rw [List.any_eq_true] at htrue
          rcases htrue with ⟨C, hCmem, hCeval⟩
          have hfals : termFalsified C ρ = true := by
            have := List.find?_eq_none.mp hfind C hCmem
            simpa using this
          rw [termFalsified, List.any_eq_true] at hfals
          rcases hfals with ⟨ℓ, hℓC, hℓf⟩
          have hρℓ : ρ ℓ.var = some (!ℓ.val) := of_decide_eq_true hℓf
          have hxℓ := hext ℓ.var (!ℓ.val) hρℓ
          rw [evalTerm, List.all_eq_true] at hCeval
          have hxℓ' : x ℓ.var = ℓ.val := of_decide_eq_true (hCeval ℓ hℓC)
          rw [hxℓ] at hxℓ'
          cases h : ℓ.val <;> simp [h] at hxℓ'
      | some C =>
          dsimp only
          have hCmem : C ∈ F := List.mem_of_find?_eq_some hfind
          have hCnotf : termFalsified C ρ = false := by
            have h0 := List.find?_some hfind
            simpa using h0
          have hCnodup : (C.map Literal.var).Nodup := (hF C hCmem).2
          cases hL : termFreeLits C ρ with
          | nil =>
              dsimp only [DecTree.eval]
              symm
              rw [evalDNF, List.any_eq_true]
              refine ⟨C, hCmem, ?_⟩
              rw [evalTerm, List.all_eq_true]
              intro ℓ hℓC
              have hnotnone : ρ ℓ.var ≠ none := by
                intro hnone
                have : ℓ ∈ termFreeLits C ρ :=
                  List.mem_filter.mpr ⟨hℓC, Option.isNone_iff_eq_none.mpr hnone⟩
                rw [hL] at this; simp at this
              cases hρℓ : ρ ℓ.var with
              | none => exact absurd hρℓ hnotnone
              | some b =>
                  have hb : b = ℓ.val := by
                    by_contra hne
                    have hbf : b = !ℓ.val := by cases b <;> cases h : ℓ.val <;> simp_all
                    have : termFalsified C ρ = true := by
                      rw [termFalsified, List.any_eq_true]
                      exact ⟨ℓ, hℓC, by rw [hρℓ, hbf]; simp⟩
                    rw [hCnotf] at this; simp at this
                  have hxℓ := hext ℓ.var b hρℓ
                  simp [hxℓ, hb]
          | cons ℓ rest =>
              dsimp only
              have hL_free : ∀ ℓ' ∈ ℓ :: rest, ρ ℓ'.var = none := by
                intro ℓ' hℓ'
                rw [← hL] at hℓ'
                exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp hℓ').2
              have hL_nodup : ((ℓ :: rest).map Literal.var).Nodup := by
                rw [← hL]
                exact hCnodup.sublist (List.filter_sublist.map Literal.var)
              have hexp : ∀ (L : List (Literal n)) (ρ' : Restriction n),
                  (∀ ℓ' ∈ L, ρ' ℓ'.var = none) →
                  (L.map Literal.var).Nodup →
                  (stars ρ').card < m + L.length →
                  Extends x ρ' →
                  (expandLits (canonicalDTFuel F m) ρ' L).eval x = evalDNF F x := by
                intro L
                induction L with
                | nil =>
                    intro ρ' _ _ hlt hext'
                    simp only [expandLits]
                    simp only [List.length_nil, Nat.add_zero] at hlt
                    have hceq : canonicalDTFuel F m ρ' = canonicalDT F ρ' := by
                      unfold canonicalDT
                      exact canonicalDTFuel_eq_of_gt hF (stars ρ').card ρ' rfl m
                        ((stars ρ').card + 1) hlt (by omega)
                    rw [hceq]
                    exact ih (stars ρ').card hlt ρ' x rfl hext'
                | cons a as iha =>
                    intro ρ' hfree' hnod' hlt' hext'
                    simp only [expandLits, DecTree.eval]
                    have ha_free : ρ' a.var = none := hfree' a List.mem_cons_self
                    have hnod_cons := List.nodup_cons.mp hnod'
                    have hsub_free : ∀ (b : Bool), ∀ ℓ' ∈ as, (ρ'.set a.var (some b)) ℓ'.var = none := by
                      intro b ℓ' hℓ'
                      have hne : ℓ'.var ≠ a.var := fun h => hnod_cons.1 (h ▸ List.mem_map_of_mem hℓ')
                      simp [Restriction.set, hne, hfree' ℓ' (List.mem_cons_of_mem _ hℓ')]
                    have hcard_b : ∀ b : Bool, (stars (ρ'.set a.var (some b))).card + 1 = (stars ρ').card :=
                      fun b => card_stars_set_some ρ' ha_free b
                    split_ifs with hxa
                    · apply iha _ (hsub_free true) hnod_cons.2 (by have := hcard_b true; simp only [List.length_cons] at hlt'; omega)
                      intro i b hi
                      simp only [Restriction.set] at hi
                      split_ifs at hi with hiv
                      · subst hiv; cases hi; exact hxa
                      · exact hext' i b hi
                    · apply iha _ (hsub_free false) hnod_cons.2 (by have := hcard_b false; simp only [List.length_cons] at hlt'; omega)
                      intro i b hi
                      simp only [Restriction.set] at hi
                      split_ifs at hi with hiv
                      · subst hiv; cases hi; simp [hxa]
                      · exact hext' i b hi
              exact hexp (ℓ :: rest) ρ hL_free hL_nodup (by simp only [List.length_cons, hm]; omega) hext
  intro ρ x hext
  exact hgo (stars ρ).card ρ x rfl hext

/-- **Deterministic Deep-Path Selector** inside `expandLits cont ρ L`:
given `k ≤ L.length` and `rem ≤ (expandLits cont ρ L).depth` (`k ≤ rem`), deterministically chooses
`k` path bits `b_0, ..., b_{k-1}` (always preferring `false` when deep enough) and returns the
resulting updated restriction `ρ_next` along with the `k` bits. -/
private def pickPath {n : ℕ} (cont : Restriction n → DecTree n) :
    (k rem : ℕ) → (ρ : Restriction n) → (L : List (Literal n)) →
      (Restriction n × List Bool)
  | 0, _, ρ, _ => (ρ, [])
  | _ + 1, _, ρ, [] => (ρ, [])
  | k + 1, rem, ρ, ℓ :: rest =>
      let ρlo := ρ.set ℓ.var (some false)
      let ρhi := ρ.set ℓ.var (some true)
      if rem - 1 ≤ (expandLits cont ρlo rest).depth then
        let (ρ', bs) := pickPath cont k (rem - 1) ρlo rest
        (ρ', false :: bs)
      else
        let (ρ', bs) := pickPath cont k (rem - 1) ρhi rest
        (ρ', true :: bs)

private theorem pickPath_spec {n : ℕ} (cont : Restriction n → DecTree n) :
    ∀ (k rem : ℕ) (ρ : Restriction n) (L : List (Literal n)),
      k ≤ L.length → k ≤ rem → rem ≤ (expandLits cont ρ L).depth →
      let (ρ', bs) := pickPath cont k rem ρ L
      bs.length = k ∧
      ρ' = ((L.take k).zip bs).foldl (fun r p => r.set p.1.var (some p.2)) ρ ∧
      rem - k ≤ (expandLits cont ρ' (L.drop k)).depth := by
  intro k
  induction k with
  | zero =>
      intro rem ρ L _ _ hrem
      simp [pickPath, hrem]
  | succ k ih =>
      intro rem ρ L hkL hkrem hrem
      cases L with
      | nil => simp at hkL
      | cons ℓ rest =>
          simp only [expandLits, DecTree.depth] at hrem
          simp only [pickPath]
          split_ifs with hlo
          · have hrec := ih (rem - 1) (ρ.set ℓ.var (some false)) rest
              (by simp at hkL; omega) (by omega) hlo
            dsimp only at hrec ⊢
            have hsub : rem - 1 - k = rem - (k + 1) := by omega
            refine ⟨by simp [hrec.1], ?_, by rw [← hsub]; exact hrec.2.2⟩
            simp only [List.take_succ_cons, List.zip_cons_cons, List.foldl_cons]
            exact hrec.2.1
          · have hhi : rem - 1 ≤ (expandLits cont (ρ.set ℓ.var (some true)) rest).depth := by omega
            have hrec := ih (rem - 1) (ρ.set ℓ.var (some true)) rest
              (by simp at hkL; omega) (by omega) hhi
            dsimp only at hrec ⊢
            have hsub : rem - 1 - k = rem - (k + 1) := by omega
            refine ⟨by simp [hrec.1], ?_, by rw [← hsub]; exact hrec.2.2⟩
            simp only [List.take_succ_cons, List.zip_cons_cons, List.foldl_cons]
            exact hrec.2.1

/-- Locate the index of literal `ℓ` inside term `C` (of length `≤ w`) as a `Fin w`. -/
private def litIndex {n : ℕ} (w : ℕ) (C : Term n) (ℓ : Literal n) (hCw : C.length ≤ w)
    (hmem : ℓ ∈ C) : Fin w :=
  let idx := C.idxOf ℓ
  ⟨idx, lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) hCw⟩

private theorem getElem_litIndex {n : ℕ} (w : ℕ) (C : Term n) (ℓ : Literal n) (hCw : C.length ≤ w)
    (hmem : ℓ ∈ C) :
    C[(litIndex w C ℓ hCw hmem).val]'(lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) (le_refl _)) = ℓ := by
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)

/-- Build the `k` auxiliary triples `(pos_j, isLast_j, b_j)` for stage literals `Ls` and path bits `bs`. -/
private def buildChunk {n : ℕ} (w : ℕ) (C : Term n) (hCw : C.length ≤ w) :
    (Ls : List (Literal n)) → (∀ ℓ ∈ Ls, ℓ ∈ C) → List Bool → List (Fin w × Bool × Bool)
  | [], _, _ => []
  | _ :: _, _, [] => []
  | [ℓ], hsub, b :: _ => [(litIndex w C ℓ hCw (hsub ℓ List.mem_cons_self), true, b)]
  | ℓ :: ℓ₂ :: rest, hsub, b :: bs =>
      (litIndex w C ℓ hCw (hsub ℓ List.mem_cons_self), false, b) ::
        buildChunk w C hCw (ℓ₂ :: rest) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) bs

/-- Split a code list at the first entry with `isLast = true` (inclusive). -/
private def takeChunk {w : ℕ} :
    List (Fin w × Bool × Bool) → List (Fin w × Bool × Bool) × List (Fin w × Bool × Bool)
  | [] => ([], [])
  | e :: rest =>
      if e.2.1 then ([e], rest)
      else
        let (hd, tl) := takeChunk rest
        (e :: hd, tl)

private theorem takeChunk_buildChunk_append {n w : ℕ} (C : Term n) (hCw : C.length ≤ w) :
    ∀ (Ls : List (Literal n)) (hsub : ∀ ℓ ∈ Ls, ℓ ∈ C) (bs : List Bool)
      (_hne : Ls ≠ []) (_hlen : bs.length = Ls.length) (tail : List (Fin w × Bool × Bool)),
      takeChunk (buildChunk w C hCw Ls hsub bs ++ tail) =
        (buildChunk w C hCw Ls hsub bs, tail) := by
  intro Ls
  induction Ls with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons ℓ rest ih =>
      intro hsub bs _ hlen tail
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
          cases rest with
          | nil =>
              simp [buildChunk, takeChunk]
          | cons ℓ₂ rest' =>
              simp only [buildChunk, List.cons_append, takeChunk, Bool.false_eq_true, ↓reduceIte]
              have hrec := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) bs'
                (List.cons_ne_nil _ _) (by simp at hlen; omega) tail
              rw [hrec]

private theorem buildChunk_length {n w : ℕ} (C : Term n) (hCw : C.length ≤ w) :
    ∀ (Ls : List (Literal n)) (hsub : ∀ ℓ ∈ Ls, ℓ ∈ C) (bs : List Bool),
      bs.length = Ls.length → (buildChunk w C hCw Ls hsub bs).length = Ls.length := by
  intro Ls
  induction Ls with
  | nil => intro _ _ _; rfl
  | cons ℓ rest ih =>
      intro hsub bs hlen
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
          cases rest with
          | nil => simp [buildChunk]
          | cons ℓ₂ rest' =>
              simp only [buildChunk, List.length_cons]
              rw [ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) bs' (by simp at hlen; omega)]
              simp only [List.length_cons]

/-- Look up the `(var, b)` pairs decoded from a chunk using term `C`. -/
private def decodeChunkVars {n w : ℕ} (C : Term n) (chunk : List (Fin w × Bool × Bool)) :
    List (Fin n × Bool) :=
  chunk.filterMap fun e =>
    if h : e.1.val < C.length then some ((C[e.1.val]'h).var, e.2.2) else none

private theorem decodeChunkVars_buildChunk {n w : ℕ} (C : Term n) (hCw : C.length ≤ w) :
    ∀ (Ls : List (Literal n)) (hsub : ∀ ℓ ∈ Ls, ℓ ∈ C) (bs : List Bool),
      bs.length = Ls.length →
      decodeChunkVars C (buildChunk w C hCw Ls hsub bs) = (Ls.map Literal.var).zip bs := by
  intro Ls
  induction Ls with
  | nil => intro _ bs hlen; cases bs <;> simp_all [buildChunk, decodeChunkVars]
  | cons ℓ rest ih =>
      intro hsub bs hlen
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
          have hmem : ℓ ∈ C := hsub ℓ List.mem_cons_self
          have hlt : (litIndex w C ℓ hCw hmem).val < C.length := List.idxOf_lt_length_of_mem hmem
          have hget : C[(litIndex w C ℓ hCw hmem).val]'hlt = ℓ := getElem_litIndex w C ℓ hCw hmem
          cases rest with
          | nil =>
              cases bs' with
              | nil =>
                  simp only [buildChunk, decodeChunkVars, List.filterMap_cons, List.filterMap_nil,
                    hlt, ↓reduceDIte, hget, List.map_cons, List.map_nil, List.zip_cons_cons,
                    List.zip_nil_right]
              | cons _ _ => simp at hlen
          | cons ℓ₂ rest' =>
              simp only [buildChunk, decodeChunkVars, List.filterMap_cons, hlt, ↓reduceDIte, hget,
                List.map_cons, List.zip_cons_cons]
              congr 1
              exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) bs' (by simp at hlen; omega)

/-- **Razborov's Recursive Encoder (`razborovEncode`):**
Given clean `w`-DNF `F`, step budget `rem`, and restriction `ρ` with `rem ≤ (canonicalDT F ρ).depth`,
returns `(σ_out, code)` where `σ_out` fixes `rem` distinct stars of `ρ` to their satisfying values
and `code` has exact length `rem`. -/
private def razborovEncode {n w : ℕ} (F : DNF n) (hF : IsCleanDNF w F) :
    (rem : ℕ) → (ρ : Restriction n) → (Restriction n × List (Fin w × Bool × Bool))
  | 0, ρ => (ρ, [])
  | rem + 1, ρ =>
      match hfind : F.find? fun C => !termFalsified C ρ with
      | none => (ρ, [])
      | some C =>
          let L := termFreeLits C ρ
          match _hL : L with
          | [] => (ρ, [])
          | _ :: _ =>
              let k := min (rem + 1) L.length
              let (ρ_next, bs) := pickPath (canonicalDTFuel F (stars ρ).card) k (rem + 1) ρ L
              let (σ_tail, code_tail) := razborovEncode F hF (rem + 1 - k) ρ_next
              let Ls := L.take k
              let hCmem : C ∈ F := List.mem_of_find?_eq_some hfind
              let hCw : C.length ≤ w := (hF C hCmem).1
              let hsub : ∀ ℓ ∈ Ls, ℓ ∈ C := fun ℓ hℓ =>
                (List.mem_filter.mp (List.mem_of_mem_take hℓ)).1
              let chunk := buildChunk w C hCw Ls hsub bs
              -- Overwrite `σ_tail` on `Ls` with their SATISFYING values `ℓ.val`!
              let σ_out := Ls.foldl (fun r ℓ => r.set ℓ.var (some ℓ.val)) σ_tail
              (σ_out, chunk ++ code_tail)
termination_by rem _ => rem
decreasing_by
  have hLpos : 0 < L.length := by rw [_hL]; simp
  exact Nat.sub_lt (Nat.succ_pos rem) (lt_min (Nat.succ_pos rem) hLpos)

/-- **Razborov's Recursive Decoder (`razborovDecode`):**
Given `F`, encoded restriction `σ`, and auxiliary code list `code`, deterministically reconstructs
the original restriction `ρ`. -/
private def razborovDecode {n w : ℕ} (F : DNF n) :
    Restriction n → List (Fin w × Bool × Bool) → Restriction n
  | σ, [] => σ
  | σ, e :: rest =>
      match F.find? fun C => !termFalsified C σ with
      | none => σ
      | some C =>
          let split := takeChunk (e :: rest)
          let pairs := decodeChunkVars C split.1
          -- Overwrite `σ` on decoded chunk variables with their path bits `b` to recover `σ_tail`!
          let σ_tail := pairs.foldl (fun r p => r.set p.1 (some p.2)) σ
          let ρ_next := razborovDecode F σ_tail split.2
          -- Reset decoded chunk variables back to `none` to recover `ρ`!
          pairs.foldl (fun r p => r.set p.1 none) ρ_next
termination_by _ code => code.length
decreasing_by
  have hlen : ∀ (hd : Fin w × Bool × Bool) (tl : List (Fin w × Bool × Bool)),
      (takeChunk (hd :: tl)).2.length < (hd :: tl).length := by
    intro hd tl
    induction tl generalizing hd with
    | nil => simp [takeChunk]
    | cons a as ih =>
        conv_lhs => unfold takeChunk
        split_ifs
        · simp
        · have := ih a
          simp only [List.length_cons] at this ⊢
          omega
  exact hlen e rest

private theorem foldl_set_apply_not_mem {n : ℕ} {α : Type*} (f : α → Fin n) (g : α → Option Bool) :
    ∀ (l : List α) (ρ : Restriction n) (v : Fin n),
      v ∉ l.map f →
      (l.foldl (fun r a => r.set (f a) (g a)) ρ) v = ρ v := by
  intro l
  induction l with
  | nil => intro _ _ _; rfl
  | cons a rest ih =>
      intro ρ v hnot
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [List.foldl_cons]
      rw [ih _ v hnot.2]
      simp [Restriction.set, hnot.1]

private theorem foldl_set_apply_mem {n : ℕ} {α : Type*} (f : α → Fin n) (g : α → Option Bool) :
    ∀ (l : List α) (ρ : Restriction n) (a : α),
      (l.map f).Nodup → a ∈ l →
      (l.foldl (fun r x => r.set (f x) (g x)) ρ) (f a) = g a := by
  intro l
  induction l with
  | nil => intro _ _ _ h; simp at h
  | cons x rest ih =>
      intro ρ a hnod hmem
      simp only [List.map_cons, List.nodup_cons] at hnod
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [foldl_set_apply_not_mem f g rest _ (f a) hnod.1]
        simp [Restriction.set]
      · exact ih _ a hnod.2 hrest

/-- **Master Round-Trip & Invariant Theorem for Razborov's Encoder/Decoder:**
For every clean `w`-DNF `F`, `rem : ℕ`, and `ρ : Restriction n` with `rem ≤ (canonicalDT F ρ).depth`,
let `(σ, code) := razborovEncode F hF rem ρ`. Then:
1. `code.length = rem`;
2. `σ` agrees with `ρ` on every non-star coordinate (`ρ i ≠ none → σ i = ρ i`);
3. `(stars σ).card + rem = (stars ρ).card`;
4. **`razborovDecode F σ code = ρ`**! -/
private theorem razborovEncode_spec {n w : ℕ} (F : DNF n) (hF : IsCleanDNF w F) :
    ∀ (rem : ℕ) (ρ : Restriction n), rem ≤ (canonicalDT F ρ).depth →
      let res := razborovEncode F hF rem ρ
      res.2.length = rem ∧
      (∀ i, ρ i ≠ none → res.1 i = ρ i) ∧
      (stars res.1).card + rem = (stars ρ).card ∧
      razborovDecode F res.1 res.2 = ρ := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro ρ hdepth
      cases rem with
      | zero =>
          simp [razborovEncode, razborovDecode]
      | succ rem' =>
          -- Unfold `canonicalDT` to extract `C` and `L = termFreeLits C ρ ≠ []`!
          have hdepth' := hdepth
          unfold canonicalDT at hdepth'
          simp only [canonicalDTFuel] at hdepth'
          cases hfind : F.find? fun C => !termFalsified C ρ with
          | none =>
              rw [hfind] at hdepth'; simp [DecTree.depth] at hdepth'
          | some C =>
              rw [hfind] at hdepth'
              dsimp only at hdepth'
              cases hL : termFreeLits C ρ with
              | nil =>
                  rw [hL] at hdepth'; simp [DecTree.depth] at hdepth'
              | cons ℓ₀ rest₀ =>
                  rw [hL] at hdepth'
                  dsimp only at hdepth'
                  set L := termFreeLits C ρ
                  have hL_eq : L = ℓ₀ :: rest₀ := hL
                  have hCmem : C ∈ F := List.mem_of_find?_eq_some hfind
                  have hCw : C.length ≤ w := (hF C hCmem).1
                  have hCnodup : (C.map Literal.var).Nodup := (hF C hCmem).2
                  have hL_nodup : (L.map Literal.var).Nodup :=
                    hCnodup.sublist (List.filter_sublist.map Literal.var)
                  have hL_free : ∀ ℓ ∈ L, ρ ℓ.var = none := fun ℓ hℓ =>
                    Option.isNone_iff_eq_none.mp (List.mem_filter.mp hℓ).2
                  set k := min (rem' + 1) L.length
                  have hk_pos : 0 < k := by
                    have : 0 < L.length := by rw [hL_eq]; simp
                    omega
                  have hk_leL : k ≤ L.length := Nat.min_le_right _ _
                  have hk_lerem : k ≤ rem' + 1 := Nat.min_le_left _ _
                  set pp := pickPath (canonicalDTFuel F (stars ρ).card) k (rem' + 1) ρ L
                  have hpp := pickPath_spec (canonicalDTFuel F (stars ρ).card) k (rem' + 1) ρ L
                    hk_leL hk_lerem (by rw [hL_eq]; exact hdepth')
                  set ρ_next := pp.1
                  set bs := pp.2
                  have hbs_len : bs.length = k := hpp.1
                  have hρnext_eq : ρ_next = ((L.take k).zip bs).foldl (fun r p => r.set p.1.var (some p.2)) ρ :=
                    hpp.2.1
                  have hρnext_depth_exp : rem' + 1 - k ≤
                      (expandLits (canonicalDTFuel F (stars ρ).card) ρ_next (L.drop k)).depth := hpp.2.2
                  set Ls := L.take k
                  have hLs_len : Ls.length = k := List.length_take_of_le hk_leL
                  have hLs_nodup : (Ls.map Literal.var).Nodup :=
                    hL_nodup.sublist ((List.take_sublist k L).map Literal.var)
                  have hLs_free : ∀ ℓ ∈ Ls, ρ ℓ.var = none := fun ℓ hℓ =>
                    hL_free ℓ (List.mem_of_mem_take hℓ)
                  -- Compute `(stars ρ_next).card + k = (stars ρ).card`!
                  have hstars_next : (stars ρ_next).card + k = (stars ρ).card := by
                    have h1 := setMany_stars_card Ls ρ hLs_free hLs_nodup bs
                    rw [← hρnext_eq, hLs_len, hbs_len, Nat.min_self] at h1
                    exact h1
                  -- Compute `rem' + 1 - k ≤ (canonicalDT F ρ_next).depth`!
                  have hnext_depth : rem' + 1 - k ≤ (canonicalDT F ρ_next).depth := by
                    by_cases hrem0 : rem' + 1 - k = 0
                    · rw [hrem0]; exact Nat.zero_le _
                    · have hk_eqL : k = L.length := by omega
                      have hdrop : L.drop k = [] := List.drop_eq_nil_of_le (le_of_eq hk_eqL.symm)
                      rw [hdrop, expandLits] at hρnext_depth_exp
                      have hceq : canonicalDTFuel F (stars ρ).card ρ_next = canonicalDT F ρ_next := by
                        unfold canonicalDT
                        exact canonicalDTFuel_eq_of_gt hF (stars ρ_next).card ρ_next rfl
                          (stars ρ).card ((stars ρ_next).card + 1) (by omega) (by omega)
                      rwa [← hceq]
                  -- Apply IH to `rem' + 1 - k < rem' + 1`!
                  have hrec := ih (rem' + 1 - k) (by omega) ρ_next hnext_depth
                  set tailRes := razborovEncode F hF (rem' + 1 - k) ρ_next
                  set σ_tail := tailRes.1
                  set code_tail := tailRes.2
                  have hsub : ∀ ℓ ∈ Ls, ℓ ∈ C := fun ℓ hℓ =>
                    (List.mem_filter.mp (List.mem_of_mem_take hℓ)).1
                  set chunk := buildChunk w C hCw Ls hsub bs
                  set σ_out := Ls.foldl (fun r ℓ => r.set ℓ.var (some ℓ.val)) σ_tail
                  -- Show `razborovEncode F hF (rem' + 1) ρ = (σ_out, chunk ++ code_tail)`!
                  have henc_eq : razborovEncode F hF (rem' + 1) ρ = (σ_out, chunk ++ code_tail) := by
                    conv_lhs => unfold razborovEncode
                    split
                    · rename_i h; rw [hfind] at h; cases h
                    · rename_i C' hC'
                      have hCC : C' = C := Option.some.inj (hC'.symm.trans hfind)
                      subst hCC
                      dsimp only
                      split
                      · rename_i h; have hcontra : ℓ₀ :: rest₀ = [] := hL.symm.trans h; cases hcontra
                      · rfl
                  rw [henc_eq]
                  dsimp only
                  -- Helpers on `ρ_next` and `σ_tail` at `v ∈ Ls` vs `v ∉ Ls`!
                  have hρnext_notLs : ∀ v, v ∉ Ls.map Literal.var → ρ_next v = ρ v := by
                    intro v hv
                    rw [hρnext_eq]
                    apply foldl_set_apply_not_mem (fun p : Literal n × Bool => p.1.var) (fun p => some p.2)
                    intro hmem
                    apply hv
                    rcases List.mem_map.mp hmem with ⟨⟨ℓ, b⟩, hzip, rfl⟩
                    exact List.mem_map_of_mem (List.of_mem_zip hzip).1
                  have hρnext_Ls : ∀ p ∈ Ls.zip bs, ρ_next p.1.var = some p.2 := by
                    intro p hp
                    rw [hρnext_eq]
                    have hnod_zip : ((Ls.zip bs).map fun q : Literal n × Bool => q.1.var).Nodup := by
                      have hmeq : ((Ls.zip bs).map fun q : Literal n × Bool => q.1.var) = Ls.map Literal.var := by
                        change ((Ls.zip bs).map (Literal.var ∘ Prod.fst)) = Ls.map Literal.var
                        rw [← List.map_map, List.map_fst_zip (by omega)]
                      rw [hmeq]; exact hLs_nodup
                    exact foldl_set_apply_mem (fun q : Literal n × Bool => q.1.var) (fun q => some q.2)
                      (Ls.zip bs) ρ p hnod_zip hp
                  -- Crucial fact: `σ_out` extends `ρ` on every non-star of `ρ`!
                  have hσout_ext : ∀ i, ρ i ≠ none → σ_out i = ρ i := by
                    intro i hi
                    have hnotLs : i ∉ Ls.map Literal.var := by
                      intro hmem
                      rcases List.mem_map.mp hmem with ⟨ℓ, hℓ, rfl⟩
                      exact hi (hLs_free ℓ hℓ)
                    dsimp only [σ_out, σ_tail]
                    rw [foldl_set_apply_not_mem Literal.var (fun ℓ => some ℓ.val) Ls tailRes.1 i hnotLs]
                    have hρnext_i : ρ_next i = ρ i := hρnext_notLs i hnotLs
                    rw [hrec.2.1 i (by rw [hρnext_i]; exact hi), hρnext_i]
                  -- Crucial fact: `stars σ_out = stars σ_tail`! (Because `σ_tail` ALREADY had `some b` on all `Ls`!)
                  have hstars_eq : stars σ_out = stars σ_tail := by
                    ext i
                    simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
                    by_cases hmem : i ∈ Ls.map Literal.var
                    · rcases List.mem_map.mp hmem with ⟨ℓ, hℓ, rfl⟩
                      have h1 : σ_out ℓ.var = some ℓ.val :=
                        foldl_set_apply_mem Literal.var (fun x => some x.val) Ls σ_tail ℓ hLs_nodup hℓ
                      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hℓ
                      have hb_mem : (ℓ, bs[idx]'(by omega)) ∈ Ls.zip bs := by
                        rw [List.mem_iff_getElem]
                        exact ⟨idx, by simp [hLs_len, hbs_len]; omega, by simp [hget]⟩
                      have hρn : ρ_next ℓ.var = some (bs[idx]'(by omega)) := hρnext_Ls _ hb_mem
                      have h2 : σ_tail ℓ.var = some (bs[idx]'(by omega)) := by
                        dsimp only [σ_tail]
                        rw [hrec.2.1 ℓ.var (by rw [hρn]; simp), hρn]
                      simp [h1, h2]
                    · dsimp only [σ_out]
                      rw [foldl_set_apply_not_mem Literal.var (fun x => some x.val) Ls σ_tail i hmem]
                  -- Crucial fact: `F.find? (!termFalsified · σ_out) = some C`!!
                  have hfind_σout : F.find? (fun C' => !termFalsified C' σ_out) = some C := by
                    rw [List.find?_eq_some_iff_append]
                    have hfind_orig := List.find?_eq_some_iff_append.mp hfind
                    rcases hfind_orig with ⟨hC_ok, xs, ys, hFsplit, hxs_bad⟩
                    refine ⟨?_, xs, ys, hFsplit, ?_⟩
                    · -- `C` is NOT falsified by `σ_out`!
                      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
                      rw [termFalsified, Bool.eq_false_iff]
                      intro hfals
                      rw [List.any_eq_true] at hfals
                      rcases hfals with ⟨ℓ, hℓC, hℓf⟩
                      have hσℓ : σ_out ℓ.var = some (!ℓ.val) := of_decide_eq_true hℓf
                      by_cases hρℓ : ρ ℓ.var = none
                      · have hℓL : ℓ ∈ L := List.mem_filter.mpr ⟨hℓC, Option.isNone_iff_eq_none.mpr hρℓ⟩
                        by_cases hℓLs : ℓ ∈ Ls
                        · have hsat : σ_out ℓ.var = some ℓ.val :=
                            foldl_set_apply_mem Literal.var (fun x => some x.val) Ls σ_tail ℓ hLs_nodup hℓLs
                          rw [hsat] at hσℓ
                          cases h : ℓ.val <;> simp [h] at hσℓ
                        · -- `ℓ ∈ L \ Ls`, so `k < L.length`, hence `rem' + 1 - k = 0`, so `σ_tail = ρ_next`!
                          have hrem0 : rem' + 1 - k = 0 := by
                            by_contra hne
                            have hkL : k = L.length := by omega
                            have : Ls = L := List.take_of_length_le (le_of_eq hkL.symm)
                            exact hℓLs (this ▸ hℓL)
                          have hnotLs : ℓ.var ∉ Ls.map Literal.var := by
                            intro hmem
                            rcases List.mem_map.mp hmem with ⟨ℓ', hℓ', hveq⟩
                            have hℓ'L : ℓ' ∈ L := List.mem_of_mem_take hℓ'
                            -- Since `(L.map Literal.var).Nodup`, `ℓ'.var = ℓ.var` implies `ℓ' = ℓ`!
                            have heq : ℓ' = ℓ := by
                              obtain ⟨i₁, hi₁, hg₁⟩ := List.mem_iff_getElem.mp hℓ'L
                              obtain ⟨i₂, hi₂, hg₂⟩ := List.mem_iff_getElem.mp hℓL
                              have hi_eq : i₁ = i₂ := by
                                have := List.nodup_iff_injective_getElem.mp hL_nodup
                                have h1 : (L.map Literal.var)[i₁]'(by simpa using hi₁) =
                                    (L.map Literal.var)[i₂]'(by simpa using hi₂) := by
                                  simp [hg₁, hg₂, hveq]
                                exact congrArg Fin.val (@this ⟨i₁, by simpa using hi₁⟩ ⟨i₂, by simpa using hi₂⟩ h1)
                              subst hi_eq; rw [← hg₁, ← hg₂]
                            exact hℓLs (heq ▸ hℓ')
                          have hσ_eq : σ_out ℓ.var = σ_tail ℓ.var :=
                            foldl_set_apply_not_mem Literal.var (fun x => some x.val) Ls σ_tail ℓ.var hnotLs
                          have htail_eq : σ_tail = ρ_next := by
                            change (razborovEncode F hF (rem' + 1 - k) ρ_next).1 = ρ_next
                            rw [hrem0]
                            simp [razborovEncode]
                          rw [hσ_eq, htail_eq, hρnext_notLs ℓ.var hnotLs, hρℓ] at hσℓ
                          simp at hσℓ
                      · -- `ρ ℓ.var ≠ none`, so `σ_out ℓ.var = ρ ℓ.var`, contradicting `¬termFalsified C ρ`!
                        rw [hσout_ext ℓ.var hρℓ] at hσℓ
                        have : termFalsified C ρ = true := by
                          rw [termFalsified, List.any_eq_true]
                          exact ⟨ℓ, hℓC, by rw [hσℓ]; simp⟩
                        simp [this] at hC_ok
                    · -- Every term `C' ∈ xs` was ALREADY falsified by `ρ`, hence STILL falsified by `σ_out`!
                      intro C' hC'
                      have hfals_ρ : termFalsified C' ρ = true := by
                        have := hxs_bad C' hC'
                        simpa using this
                      rw [termFalsified, List.any_eq_true] at hfals_ρ
                      rcases hfals_ρ with ⟨ℓ, hℓC', hℓf⟩
                      have hρℓ : ρ ℓ.var = some (!ℓ.val) := of_decide_eq_true hℓf
                      have hσℓ : σ_out ℓ.var = some (!ℓ.val) := by
                        rw [hσout_ext ℓ.var (by rw [hρℓ]; simp), hρℓ]
                      have hfals_σ : termFalsified C' σ_out = true := by
                        rw [termFalsified, List.any_eq_true]
                        exact ⟨ℓ, hℓC', by rw [hσℓ]; simp⟩
                      simp [hfals_σ]
                  refine ⟨?_, hσout_ext, ?_, ?_⟩
                  · rw [List.length_append, buildChunk_length C hCw Ls hsub bs (by omega),
                      hrec.1, hLs_len]; omega
                  · have hst_tail : (stars σ_tail).card + (rem' + 1 - k) = (stars ρ_next).card := hrec.2.2.1
                    rw [hstars_eq]; omega
                  · -- Decode round-trip!
                    have hchunk_ne : chunk ≠ [] := by
                      intro h0
                      have hcl : chunk.length = Ls.length := buildChunk_length C hCw Ls hsub bs (by omega)
                      rw [h0, hLs_len] at hcl; simp at hcl; omega
                    cases hch : chunk ++ code_tail with
                    | nil =>
                        have := List.append_eq_nil_iff.mp hch
                        exact absurd this.1 hchunk_ne
                    | cons e rest =>
                        rw [← hch]
                        conv_lhs => rw [hch]; unfold razborovDecode
                        rw [← hch, hfind_σout]
                        dsimp only
                        have hLs_ne : Ls ≠ [] := by
                          intro h0; rw [h0] at hLs_len; simp at hLs_len; omega
                        rw [takeChunk_buildChunk_append C hCw Ls hsub bs hLs_ne (by omega) code_tail]
                        dsimp only
                        rw [decodeChunkVars_buildChunk C hCw Ls hsub bs (by omega)]
                        -- Show overwriting `σ_out` on `(Ls.map Literal.var).zip bs` yields `σ_tail`!
                        have hrec_σtail : ((Ls.map Literal.var).zip bs).foldl
                            (fun r p => r.set p.1 (some p.2)) σ_out = σ_tail := by
                          funext i
                          by_cases hmem : i ∈ Ls.map Literal.var
                          · rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hget⟩
                            have hidx' : idx < k := by rw [List.length_map, hLs_len] at hidx; exact hidx
                            have hpair_mem : (i, bs[idx]'(by omega)) ∈ (Ls.map Literal.var).zip bs := by
                              rw [List.mem_iff_getElem]
                              exact ⟨idx, by simp [hLs_len, hbs_len]; omega, by simp [hget]⟩
                            have hnod_p : (((Ls.map Literal.var).zip bs).map Prod.fst).Nodup := by
                              rw [List.map_fst_zip (by rw [List.length_map, hLs_len, hbs_len])]
                              exact hLs_nodup
                            rw [foldl_set_apply_mem Prod.fst (fun p : Fin n × Bool => some p.2)
                              ((Ls.map Literal.var).zip bs) σ_out (i, bs[idx]'(by omega)) hnod_p hpair_mem]
                            have hℓ_get : (Ls[idx]'(by omega)).var = i := by
                              simpa [List.getElem_map] using hget
                            have hz_mem : (Ls[idx]'(by omega), bs[idx]'(by omega)) ∈ Ls.zip bs := by
                              rw [List.mem_iff_getElem]
                              exact ⟨idx, by simp [hLs_len, hbs_len]; omega, by simp⟩
                            have hρn : ρ_next i = some (bs[idx]'(by omega)) := by
                              rw [← hℓ_get]; exact hρnext_Ls _ hz_mem
                            dsimp only [σ_tail]
                            rw [hrec.2.1 i (by rw [hρn]; simp), hρn]
                          · have hnot_fst : i ∉ ((Ls.map Literal.var).zip bs).map Prod.fst := by
                              rw [List.map_fst_zip (by rw [List.length_map, hLs_len, hbs_len])]
                              exact hmem
                            rw [foldl_set_apply_not_mem Prod.fst (fun p : Fin n × Bool => some p.2)
                              ((Ls.map Literal.var).zip bs) σ_out i hnot_fst]
                            exact foldl_set_apply_not_mem Literal.var (fun ℓ => some ℓ.val) Ls σ_tail i hmem
                        rw [hrec_σtail, hrec.2.2.2]
                        -- Finally, resetting `(Ls.map Literal.var).zip bs` to `none` in `ρ_next` gives `ρ`!
                        funext i
                        by_cases hmem : i ∈ Ls.map Literal.var
                        · rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hget⟩
                          have hidx' : idx < k := by rw [List.length_map, hLs_len] at hidx; exact hidx
                          have hpair_mem : (i, bs[idx]'(by omega)) ∈ (Ls.map Literal.var).zip bs := by
                            rw [List.mem_iff_getElem]
                            exact ⟨idx, by simp [hLs_len, hbs_len]; omega, by simp [hget]⟩
                          have hnod_p : (((Ls.map Literal.var).zip bs).map Prod.fst).Nodup := by
                            rw [List.map_fst_zip (by rw [List.length_map, hLs_len, hbs_len])]
                            exact hLs_nodup
                          rw [foldl_set_apply_mem Prod.fst (fun _ : Fin n × Bool => none)
                            ((Ls.map Literal.var).zip bs) ρ_next (i, bs[idx]'(by omega)) hnod_p hpair_mem]
                          have hℓ_get : (Ls[idx]'(by omega)).var = i := by
                            simpa [List.getElem_map] using hget
                          rw [← hℓ_get, hLs_free (Ls[idx]'(by omega)) (List.getElem_mem _)]
                        · have hnot_fst : i ∉ ((Ls.map Literal.var).zip bs).map Prod.fst := by
                            rw [List.map_fst_zip (by rw [List.length_map, hLs_len, hbs_len])]
                            exact hmem
                          rw [foldl_set_apply_not_mem Prod.fst (fun _ : Fin n × Bool => none)
                            ((Ls.map Literal.var).zip bs) ρ_next i hnot_fst]
                          exact hρnext_notLs i hmem

/-- **Razborov's Compression Proof of Håstad's Switching Lemma (Direct Shannon Form):**
For any clean `w`-DNF `F` on `n` variables, any `s ≤ p ≤ n`, the number of bad restrictions
`ρ ∈ ResSpace n p` whose canonical decision tree has depth `≥ s` is at most
`Fintype.card (ResSpace n (p - s)) * (4 * w) ^ s` — proved **directly** via
`RhoFloor.Compression.lossless_incompressibility`! -/
theorem razborov_switching_lemma {n w p s : ℕ} (F : DNF n) (hF : IsCleanDNF w F)
    (hsp : s ≤ p) :
    (Finset.univ.filter fun ρ : ResSpace n p => s ≤ (canonicalDT F ρ.1).depth).card ≤
      Fintype.card (ResSpace n (p - s)) * (4 * w) ^ s := by
  classical
  let Bad := { ρ : ResSpace n p // s ≤ (canonicalDT F ρ.1).depth }
  let Code := ResSpace n (p - s) × (Fin s → Fin w × Bool × Bool)
  -- Explicit lossless encoder `Bad → Code`!
  let enc : Bad → Code := fun ⟨⟨ρ, hρ⟩, hdep⟩ =>
    let res := razborovEncode F hF s ρ
    have hsp' := razborovEncode_spec F hF s ρ hdep
    let σ : ResSpace n (p - s) := ⟨res.1, by
      have h1 : (stars res.1).card + s = (stars ρ).card := hsp'.2.2.1
      rw [hρ] at h1; omega⟩
    let aux : Fin s → Fin w × Bool × Bool := fun j => res.2[j.val]'(by rw [hsp'.1]; exact j.isLt)
    (σ, aux)
  -- Explicit decoder `Code → Bad` (mapping out-of-range codes to an arbitrary default if `Bad` is nonempty)!
  by_cases hne : Nonempty Bad
  · let defaultBad : Bad := Classical.arbitrary Bad
    let dec : Code → Bad := fun ⟨⟨σ, _⟩, aux⟩ =>
      let ρ := razborovDecode F σ (List.ofFn aux)
      if h : (stars ρ).card = p ∧ s ≤ (canonicalDT F ρ).depth then
        ⟨⟨ρ, h.1⟩, h.2⟩
      else defaultBad
    have hinv : ∀ x : Bad, dec (enc x) = x := by
      rintro ⟨⟨ρ, hρ⟩, hdep⟩
      have hsp' := razborovEncode_spec F hF s ρ hdep
      have hlist : List.ofFn (fun j : Fin s =>
          (razborovEncode F hF s ρ).2[j.val]'(by rw [hsp'.1]; exact j.isLt)) =
          (razborovEncode F hF s ρ).2 := by
        apply List.ext_getElem
        · simp [hsp'.1]
        · intro i h1 h2; simp
      have hdec_ρ : razborovDecode F (razborovEncode F hF s ρ).1
          (List.ofFn fun j : Fin s =>
            (razborovEncode F hF s ρ).2[j.val]'(by rw [hsp'.1]; exact j.isLt)) = ρ := by
        rw [hlist]; exact hsp'.2.2.2
      simp only [dec, enc, hdec_ρ, hρ, hdep, and_self, ↓reduceDIte]
    -- Apply `RhoFloor.Compression.lossless_incompressibility` DIRECTLY!!
    have hcomp := lossless_incompressibility enc dec hinv
    have hcard_bad : (Finset.univ.filter fun ρ : ResSpace n p => s ≤ (canonicalDT F ρ.1).depth).card =
        Fintype.card Bad := (Fintype.card_subtype _).symm
    have hcard_code : Fintype.card Code = Fintype.card (ResSpace n (p - s)) * (4 * w) ^ s := by
      simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      congr 1; ring
    rw [hcard_bad, ← hcard_code]
    exact hcomp
  · have hemp : (Finset.univ.filter fun ρ : ResSpace n p => s ≤ (canonicalDT F ρ.1).depth) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      exact hne ⟨⟨ρ, hρ⟩⟩
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- **Håstad's Switching Lemma (Exact Integer Ratio Form, Constant `8`):**
For every clean `w`-DNF `F` on `n` variables and `s ≤ p ≤ n`:
$$(n - p + 1)^s \cdot |\{\rho \in \mathrm{ResSpace}\ n\ p \mid s \le \mathrm{depth}(\mathrm{CDT}(F, \rho))\}|
  \le (8 \cdot p \cdot w)^s \cdot |\mathrm{ResSpace}\ n\ p|.$$ -/
theorem hastad_switching_ratio {n w p s : ℕ} (F : DNF n) (hF : IsCleanDNF w F)
    (hsp : s ≤ p) (hpn : p ≤ n) :
    (n - p + 1) ^ s *
        (Finset.univ.filter fun ρ : ResSpace n p => s ≤ (canonicalDT F ρ.1).depth).card ≤
      (8 * p * w) ^ s * Fintype.card (ResSpace n p) := by
  have hraz := razborov_switching_lemma F hF hsp
  have hrat := card_resSpace_ratio (n := n) (p := p) (s := s) hsp hpn
  calc (n - p + 1) ^ s *
          (Finset.univ.filter fun ρ : ResSpace n p => s ≤ (canonicalDT F ρ.1).depth).card
      ≤ (n - p + 1) ^ s * (Fintype.card (ResSpace n (p - s)) * (4 * w) ^ s) :=
        Nat.mul_le_mul_left _ hraz
    _ = ((n - p + 1) ^ s * Fintype.card (ResSpace n (p - s))) * (4 * w) ^ s := by ring
    _ ≤ ((2 * p) ^ s * Fintype.card (ResSpace n p)) * (4 * w) ^ s :=
        Nat.mul_le_mul_right _ hrat
    _ = ((2 * p) ^ s * (4 * w) ^ s) * Fintype.card (ResSpace n p) := by ring
    _ = ((2 * p) * (4 * w)) ^ s * Fintype.card (ResSpace n p) := by rw [← mul_pow]
    _ = (8 * p * w) ^ s * Fintype.card (ResSpace n p) := by
        have h8 : 2 * p * (4 * w) = 8 * p * w := by ring
        rw [h8]

/-! ## 3. Layered-DAG Unbounded-Fan-In `AC⁰` Circuits & Exponential Lower Bounds -/

/-- Gate polarity in an `AC⁰` circuit (`OR` or `AND`). -/
inductive GateKind : Type where
  | orGate : GateKind
  | andGate : GateKind
deriving DecidableEq

/-- A single layer of unbounded-fan-in `OR`/`AND` gates over `prevWires` input wires. -/
structure AC0Layer (prevWires numGates : ℕ) where
  kind : Fin numGates → GateKind
  inputs : Fin numGates → List (Fin prevWires)

/-- Evaluate one `AC0Layer` given the Boolean values of the previous layer's wires. -/
def AC0Layer.eval {prevWires numGates : ℕ} (L : AC0Layer prevWires numGates)
    (prev : Fin prevWires → Bool) (g : Fin numGates) : Bool :=
  match L.kind g with
  | .orGate => (L.inputs g).any prev
  | .andGate => (L.inputs g).all prev

/-- **Layered-DAG `AC⁰` Circuit** of depth `d` on `n` Boolean inputs:
layer `0` supplies all `2 * n + 2` literals and constants (`x_i`, `¬x_i`, `false`, `true`);
layers `1, ..., d` are arbitrary unbounded-fan-in `OR`/`AND` DAG layers with arbitrary fan-out,
ending in a single output gate (`numGates = 1`) at layer `d`. -/
inductive AC0DAG (n : ℕ) : ℕ → ℕ → Type where
  /-- Base layer (depth `0`): the `2 * n + 2` input literals and Boolean constants. -/
  | base : AC0DAG n 0 (2 * n + 2)
  /-- Add one unbounded-fan-in `OR`/`AND` layer of `m` gates above a depth-`d` DAG of `w` wires. -/
  | layer {d w m : ℕ} (prev : AC0DAG n d w) (L : AC0Layer w m) : AC0DAG n (d + 1) m

/-- A complete depth-`d` `AC⁰` circuit on `n` bits is an `AC0DAG n d 1` (single output wire). -/
abbrev AC0Circuit (n d : ℕ) := AC0DAG n d 1

/-- Total number of `OR`/`AND` gates in an `AC0DAG` (strictly counting layers `1..d`). -/
def AC0DAG.size {n d w : ℕ} : AC0DAG n d w → ℕ
  | .base => 0
  | .layer (m := m) prev _ => prev.size + m

/-- Evaluate wire `i` of an `AC0DAG` on input `x : Fin n → Bool`. -/
def AC0DAG.evalWire {n : ℕ} (x : Fin n → Bool) : ∀ {d w : ℕ}, AC0DAG n d w → Fin w → Bool
  | 0, _, .base, i =>
      if h1 : i.val < n then x ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then !(x ⟨i.val - n, by omega⟩)
      else if i.val = 2 * n then false
      else true
  | _ + 1, _, .layer prev L, g => L.eval (prev.evalWire x) g

/-- Evaluate a complete `AC0Circuit n d` on input `x : Fin n → Bool`. -/
def AC0Circuit.eval {n d : ℕ} (C : AC0Circuit n d) (x : Fin n → Bool) : Bool :=
  C.evalWire x ⟨0, by decide⟩

/-! ### Converting Decision Trees to Clean `w`-DNFs and Lifting Restrictions Across Star Subcubes -/

/-- Convert any `DecTree n` into a clean `(t.depth)`-DNF agreeing with `t` on all `x` extending `ρ`. -/
def dtToDNF {n : ℕ} (ρ : Restriction n) : DecTree n → DNF n
  | .leaf false => []
  | .leaf true => [[]]
  | .branch v lo hi =>
      match ρ v with
      | some false => dtToDNF ρ lo
      | some true => dtToDNF ρ hi
      | none =>
          (dtToDNF (ρ.set v (some false)) lo).map (fun C => ⟨v, false⟩ :: C) ++
          (dtToDNF (ρ.set v (some true)) hi).map (fun C => ⟨v, true⟩ :: C)

private theorem dtToDNF_spec {n : ℕ} (t : DecTree n) :
    ∀ (ρ : Restriction n),
      IsCleanDNF t.depth (dtToDNF ρ t) ∧
      (∀ C ∈ dtToDNF ρ t, ∀ ℓ ∈ C, ρ ℓ.var = none) ∧
      (∀ x, Extends x ρ → evalDNF (dtToDNF ρ t) x = t.eval x) := by
  induction t with
  | leaf b =>
      intro ρ
      cases b
      · refine ⟨fun C h => by simp [dtToDNF] at h, fun C h => by simp [dtToDNF] at h,
          fun _ _ => by simp [dtToDNF, evalDNF, DecTree.eval]⟩
      · refine ⟨fun C h => by simp [dtToDNF] at h; subst h; simp [DecTree.depth],
          fun C h => by simp [dtToDNF] at h; subst h; simp,
          fun _ _ => by simp [dtToDNF, evalDNF, evalTerm, DecTree.eval]⟩
  | branch v lo hi ihl ihh =>
      intro ρ
      simp only [dtToDNF]
      cases hρv : ρ v with
      | some b =>
          cases b
          · rcases ihl ρ with ⟨hcl, hfr, hev⟩
            refine ⟨fun C hC => ⟨le_trans (hcl C hC).1 (by simp [DecTree.depth]; omega), (hcl C hC).2⟩,
              hfr, fun x hx => ?_⟩
            have hxv := hx v false hρv
            simp [DecTree.eval, hxv, hev x hx]
          · rcases ihh ρ with ⟨hch, hfr, hev⟩
            refine ⟨fun C hC => ⟨le_trans (hch C hC).1 (by simp [DecTree.depth]; omega), (hch C hC).2⟩,
              hfr, fun x hx => ?_⟩
            have hxv := hx v true hρv
            simp [DecTree.eval, hxv, hev x hx]
      | none =>
          rcases ihl (ρ.set v (some false)) with ⟨hcl, hfrl, hevl⟩
          rcases ihh (ρ.set v (some true)) with ⟨hch, hfrh, hevh⟩
          refine ⟨?_, ?_, ?_⟩
          · intro C hC
            rcases List.mem_append.mp hC with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨C', hC', rfl⟩
              have hnv : v ∉ C'.map Literal.var := by
                intro hm
                rcases List.mem_map.mp hm with ⟨ℓ, hℓ, hveq⟩
                have := hfrl C' hC' ℓ hℓ
                rw [hveq] at this; simp [Restriction.set] at this
              exact ⟨by simp [DecTree.depth]; have := (hcl C' hC').1; omega,
                by simp [List.nodup_cons, hnv, (hcl C' hC').2]⟩
            · rcases List.mem_map.mp h2 with ⟨C', hC', rfl⟩
              have hnv : v ∉ C'.map Literal.var := by
                intro hm
                rcases List.mem_map.mp hm with ⟨ℓ, hℓ, hveq⟩
                have := hfrh C' hC' ℓ hℓ
                rw [hveq] at this; simp [Restriction.set] at this
              exact ⟨by simp [DecTree.depth]; have := (hch C' hC').1; omega,
                by simp [List.nodup_cons, hnv, (hch C' hC').2]⟩
          · intro C hC ℓ hℓ
            rcases List.mem_append.mp hC with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨C', hC', rfl⟩
              rcases List.mem_cons.mp hℓ with rfl | hℓ'
              · exact hρv
              · have htmp := hfrl C' hC' ℓ hℓ'
                simp only [Restriction.set] at htmp
                by_cases hv : ℓ.var = v
                · simp [hv] at htmp
                · simpa [hv] using htmp
            · rcases List.mem_map.mp h2 with ⟨C', hC', rfl⟩
              rcases List.mem_cons.mp hℓ with rfl | hℓ'
              · exact hρv
              · have htmp := hfrh C' hC' ℓ hℓ'
                simp only [Restriction.set] at htmp
                by_cases hv : ℓ.var = v
                · simp [hv] at htmp
                · simpa [hv] using htmp
          · intro x hx
            simp only [evalDNF, List.any_append, List.any_map, DecTree.eval]
            have hterm_cons : ∀ (b : Bool) (C' : Term n),
                evalTerm (⟨v, b⟩ :: C') x = (decide (x v = b) && evalTerm C' x) := fun _ _ => by
              simp [evalTerm]
            by_cases hxv : x v = true
            · have hext_hi : Extends x (ρ.set v (some true)) := by
                intro i b hi; simp only [Restriction.set] at hi
                split_ifs at hi with hiv
                · subst hiv; cases hi; exact hxv
                · exact hx i b hi
              have hlo_false : ((dtToDNF (ρ.set v (some false)) lo).any
                  fun C' => evalTerm (⟨v, false⟩ :: C') x) = false := by
                rw [Bool.eq_false_iff]; intro ht; rw [List.any_eq_true] at ht
                rcases ht with ⟨C', _, hC'⟩; simp [hterm_cons, hxv] at hC'
              have hhi_eq : ((dtToDNF (ρ.set v (some true)) hi).any
                  fun C' => evalTerm (⟨v, true⟩ :: C') x) =
                  evalDNF (dtToDNF (ρ.set v (some true)) hi) x := by
                simp only [evalDNF]; congr 1; funext C'; simp [hterm_cons, hxv]
              simp only [Function.comp_def, hxv, ↓reduceIte]
              rw [hlo_false, hhi_eq, Bool.false_or, hevh x hext_hi]
            · have hxvf : x v = false := by cases h : x v <;> simp_all
              have hext_lo : Extends x (ρ.set v (some false)) := by
                intro i b hi; simp only [Restriction.set] at hi
                split_ifs at hi with hiv
                · subst hiv; cases hi; exact hxvf
                · exact hx i b hi
              have hhi_false : ((dtToDNF (ρ.set v (some true)) hi).any
                  fun C' => evalTerm (⟨v, true⟩ :: C') x) = false := by
                rw [Bool.eq_false_iff]; intro ht; rw [List.any_eq_true] at ht
                rcases ht with ⟨C', _, hC'⟩; simp [hterm_cons, hxvf] at hC'
              have hlo_eq : ((dtToDNF (ρ.set v (some false)) lo).any
                  fun C' => evalTerm (⟨v, false⟩ :: C') x) =
                  evalDNF (dtToDNF (ρ.set v (some false)) lo) x := by
                simp only [evalDNF]; congr 1; funext C'; simp [hterm_cons, hxvf]
              simp only [Function.comp_def, hxvf, Bool.false_eq_true, ↓reduceIte]
              rw [hlo_eq, hhi_false, Bool.or_false, hevl x hext_lo]

/-- Re-index a DNF on `Fin n` (whose literals all lie in `stars ρ`) onto `Fin p` via an equivalence
`e : Fin p ≃ { i : Fin n // i ∈ stars ρ }`. -/
private def pullDNF {n p : ℕ} (ρ : Restriction n) (e : Fin p ≃ { i : Fin n // i ∈ stars ρ })
    (F : DNF n) : DNF p :=
  F.map fun C => C.filterMap fun ℓ =>
    if h : ℓ.var ∈ stars ρ then some ⟨e.symm ⟨ℓ.var, h⟩, ℓ.val⟩ else none

/-- Lift a `DecTree p` back to `DecTree n` along `e : Fin p ≃ { i : Fin n // i ∈ stars ρ }`. -/
private def pushDT {n p : ℕ} {ρ : Restriction n} (e : Fin p ≃ { i : Fin n // i ∈ stars ρ }) :
    DecTree p → DecTree n
  | .leaf b => .leaf b
  | .branch v lo hi => .branch (e v).1 (pushDT e lo) (pushDT e hi)

private theorem depth_pushDT {n p : ℕ} {ρ : Restriction n}
    (e : Fin p ≃ { i : Fin n // i ∈ stars ρ }) (t : DecTree p) :
    (pushDT e t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihl ihr => simp [pushDT, DecTree.depth, ihl, ihr]

private theorem eval_pushDT {n p : ℕ} {ρ : Restriction n}
    (e : Fin p ≃ { i : Fin n // i ∈ stars ρ }) (t : DecTree p) (x : Fin n → Bool) :
    (pushDT e t).eval x = t.eval (fun j => x (e j).1) := by
  induction t with
  | leaf _ => rfl
  | branch v _ _ ihl ihr =>
      simp only [pushDT, DecTree.eval]
      split_ifs <;> simp [ihl, ihr]

/-- Lift a sub-restriction `τ : Restriction p` onto the `p` stars of `ρ : Restriction n`. -/
private def liftRes {n p : ℕ} (ρ : Restriction n) (e : Fin p ≃ { i : Fin n // i ∈ stars ρ })
    (τ : Restriction p) : Restriction n :=
  fun i => if h : i ∈ stars ρ then τ (e.symm ⟨i, h⟩) else ρ i

private theorem card_stars_liftRes {n p : ℕ} (ρ : Restriction n)
    (e : Fin p ≃ { i : Fin n // i ∈ stars ρ }) (τ : Restriction p) :
    (stars (liftRes ρ e τ)).card = (stars τ).card := by
  have hmem_lift : ∀ i, i ∈ stars (liftRes ρ e τ) → i ∈ stars ρ := by
    intro i hi
    have hnone : liftRes ρ e τ i = none := (Finset.mem_filter.mp hi).2
    unfold liftRes at hnone
    by_contra hnot
    simp only [hnot, ↓reduceDIte] at hnone
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnone⟩)
  refine Finset.card_bij (fun i hi => e.symm ⟨i, hmem_lift i hi⟩) ?_ ?_ ?_
  · intro i hi
    have hnone : liftRes ρ e τ i = none := (Finset.mem_filter.mp hi).2
    have hst : i ∈ stars ρ := hmem_lift i hi
    unfold liftRes at hnone
    simp only [hst, ↓reduceDIte] at hnone
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have := e.symm.injective heq
    exact congrArg Subtype.val this
  · intro j hj
    have hj_none : τ j = none := (Finset.mem_filter.mp hj).2
    refine ⟨(e j).1, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold liftRes
    simp only [(e j).2, ↓reduceDIte]
    simpa using hj_none

private theorem extends_liftRes_iff {n p : ℕ} (ρ : Restriction n)
    (e : Fin p ≃ { i : Fin n // i ∈ stars ρ }) (τ : Restriction p) (x : Fin n → Bool) :
    Extends x (liftRes ρ e τ) → Extends x ρ ∧ Extends (fun j => x (e j).1) τ := by
  intro h
  refine ⟨fun i b hi => ?_, fun j b hj => ?_⟩
  · have hnot : i ∉ stars ρ := by simp [stars, hi]
    apply h i b
    simp [liftRes, hnot, hi]
  · apply h (e j).1 b
    simp [liftRes, (e j).2, hj]

private theorem pullDNF_clean {n p w : ℕ} (ρ : Restriction n)
    (e : Fin p ≃ { i : Fin n // i ∈ stars ρ }) (F : DNF n)
    (hF : IsCleanDNF w F) (hfree : ∀ C ∈ F, ∀ ℓ ∈ C, ℓ.var ∈ stars ρ) :
    IsCleanDNF w (pullDNF ρ e F) ∧
    (∀ x, evalDNF (pullDNF ρ e F) (fun j => x (e j).1) = evalDNF F x) := by
  have hterm : ∀ (C : Term n),
      (∀ ℓ ∈ C, ℓ.var ∈ stars ρ) → (C.map Literal.var).Nodup →
      let C' := C.filterMap fun ℓ => if h : ℓ.var ∈ stars ρ then some ⟨e.symm ⟨ℓ.var, h⟩, ℓ.val⟩ else none
      C'.length ≤ C.length ∧ (C'.map Literal.var).Nodup ∧
      ∀ x, evalTerm C' (fun j => x (e j).1) = evalTerm C x := by
    intro C
    induction C with
    | nil => intro _ _; simp [evalTerm]
    | cons ℓ rest ih =>
        intro hfrC hnodC
        have hℓ : ℓ.var ∈ stars ρ := hfrC ℓ List.mem_cons_self
        have hnod_cons := List.nodup_cons.mp hnodC
        have hrec := ih (fun x hx => hfrC x (List.mem_cons_of_mem _ hx)) hnod_cons.2
        dsimp only at hrec ⊢
        simp only [List.filterMap_cons, hℓ, ↓reduceDIte, List.length_cons, List.map_cons,
          List.nodup_cons, evalTerm, List.all_cons, Equiv.apply_symm_apply]
        refine ⟨by have := hrec.1; omega, ⟨?_, hrec.2.1⟩, fun x => ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨ℓ', hℓ', heq⟩
          rcases List.mem_filterMap.mp hℓ' with ⟨a, ha, hsome⟩
          split_ifs at hsome with ha_st
          · cases hsome
            have hveq : a.var = ℓ.var := by
              have := e.symm.injective heq
              exact congrArg Subtype.val this
            exact hnod_cons.1 (hveq ▸ List.mem_map_of_mem ha)
        · have hx := hrec.2.2 x
          simp only [evalTerm] at hx
          rw [hx]
  refine ⟨?_, ?_⟩
  · intro C' hC'
    rcases List.mem_map.mp hC' with ⟨C, hC, rfl⟩
    have ht := hterm C (hfree C hC) (hF C hC).2
    exact ⟨le_trans ht.1 (hF C hC).1, ht.2.1⟩
  · intro x
    simp only [pullDNF, evalDNF, List.any_map]
    induction F with
    | nil => rfl
    | cons C rest ih =>
        simp only [List.any_cons, Function.comp_def]
        have ht := (hterm C (hfree C List.mem_cons_self) (hF C List.mem_cons_self).2).2.2 x
        rw [ht]
        congr 1
        exact ih (fun C' hC' => hF C' (List.mem_cons_of_mem _ hC'))
          (fun C' hC' => hfree C' (List.mem_cons_of_mem _ hC'))

private theorem list_not_all {α : Type*} (l : List α) (p : α → Bool) :
    (!(l.all p)) = l.any fun a => !(p a) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.all_cons, List.any_cons, ih]

/-- **Single-Layer Switching Collapse Lemma:**
Given `m` gates, each represented as an `OR` or `AND` of wires computed on `ρ ∈ ResSpace n p` by
decision trees of depth `≤ w`, if `s ≤ p' ≤ p` and `m * (8 * p' * w) ^ s < (p - p' + 1) ^ s`,
then there exists a refined restriction `ρ' ∈ ResSpace n p'` extending `ρ` on which EVERY one of
the `m` gates is computed by a decision tree of depth `< s`! -/
private theorem single_layer_collapse {n p p' w s prevWires m : ℕ}
    (ρ : ResSpace n p) (L : AC0Layer prevWires m)
    (prevEval : (Fin n → Bool) → Fin prevWires → Bool)
    (prevDT : Fin prevWires → DecTree n)
    (hprev_depth : ∀ j, (prevDT j).depth ≤ w)
    (hprev_eval : ∀ j x, Extends x ρ.1 → (prevDT j).eval x = prevEval x j)
    (hsp' : s ≤ p') (hp'p : p' ≤ p)
    (hbound : m * (8 * p' * w) ^ s < (p - p' + 1) ^ s) :
    ∃ (ρ' : ResSpace n p'),
      (∀ x, Extends x ρ'.1 → Extends x ρ.1) ∧
      ∃ (gateDT : Fin m → DecTree n),
        (∀ g, (gateDT g).depth < s) ∧
        (∀ g x, Extends x ρ'.1 → (gateDT g).eval x = L.eval (prevEval x) g) := by
  classical
  have hcard_st : Fintype.card { i : Fin n // i ∈ stars ρ.1 } = p := by
    rw [Fintype.card_coe, ρ.2]
  let e : Fin p ≃ { i : Fin n // i ∈ stars ρ.1 } := (Fintype.equivFinOfCardEq hcard_st).symm
  -- Build a clean `w`-DNF on `Fin p` for each gate `g` (computing `g` for OR, `!g` for AND).
  let gateDNF : Fin m → DNF p := fun g =>
    match L.kind g with
    | .orGate =>
        let F : DNF n := (L.inputs g).flatMap fun j => dtToDNF ρ.1 (prevDT j)
        pullDNF ρ.1 e F
    | .andGate =>
        let F : DNF n := (L.inputs g).flatMap fun j => dtToDNF ρ.1 (prevDT j).negate
        pullDNF ρ.1 e F
  have hgate_spec : ∀ g : Fin m,
      IsCleanDNF w (gateDNF g) ∧
      ∀ x, Extends x ρ.1 →
        evalDNF (gateDNF g) (fun j => x (e j).1) =
          match L.kind g with
          | .orGate => L.eval (prevEval x) g
          | .andGate => !(L.eval (prevEval x) g) := by
    intro g
    simp only [gateDNF, AC0Layer.eval]
    cases hkg : L.kind g
    · -- OR gate
      let F : DNF n := (L.inputs g).flatMap fun j => dtToDNF ρ.1 (prevDT j)
      have hFclean : IsCleanDNF w F := by
        intro C hC
        rcases List.mem_flatMap.mp hC with ⟨j, _, hCj⟩
        have hspec := (dtToDNF_spec (prevDT j) ρ.1).1 C hCj
        exact ⟨le_trans hspec.1 (hprev_depth j), hspec.2⟩
      have hFfree : ∀ C ∈ F, ∀ ℓ ∈ C, ℓ.var ∈ stars ρ.1 := by
        intro C hC ℓ hℓ
        rcases List.mem_flatMap.mp hC with ⟨j, _, hCj⟩
        simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (dtToDNF_spec (prevDT j) ρ.1).2.1 C hCj ℓ hℓ
      have hpull := pullDNF_clean ρ.1 e F hFclean hFfree
      refine ⟨hpull.1, fun x hx => ?_⟩
      rw [hpull.2 x]
      simp only [F, evalDNF, List.any_flatMap]
      congr 1; funext j
      rw [← evalDNF, (dtToDNF_spec (prevDT j) ρ.1).2.2 x hx, hprev_eval j x hx]
    · -- AND gate (De Morgan: `! (all_j v_j) = any_j (!v_j)`)
      let F : DNF n := (L.inputs g).flatMap fun j => dtToDNF ρ.1 (prevDT j).negate
      have hFclean : IsCleanDNF w F := by
        intro C hC
        rcases List.mem_flatMap.mp hC with ⟨j, _, hCj⟩
        have hspec := (dtToDNF_spec (prevDT j).negate ρ.1).1 C hCj
        rw [DecTree.depth_negate] at hspec
        exact ⟨le_trans hspec.1 (hprev_depth j), hspec.2⟩
      have hFfree : ∀ C ∈ F, ∀ ℓ ∈ C, ℓ.var ∈ stars ρ.1 := by
        intro C hC ℓ hℓ
        rcases List.mem_flatMap.mp hC with ⟨j, _, hCj⟩
        simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (dtToDNF_spec (prevDT j).negate ρ.1).2.1 C hCj ℓ hℓ
      have hpull := pullDNF_clean ρ.1 e F hFclean hFfree
      refine ⟨hpull.1, fun x hx => ?_⟩
      rw [hpull.2 x]
      simp only [F, evalDNF, List.any_flatMap]
      rw [list_not_all]
      congr 1; funext j
      rw [← evalDNF, (dtToDNF_spec (prevDT j).negate ρ.1).2.2 x hx, DecTree.eval_negate,
        hprev_eval j x hx]
  -- Union bound over all `m` gates using `hastad_switching_ratio`!
  let Bad : Fin m → Finset (ResSpace p p') := fun g =>
    Finset.univ.filter fun τ : ResSpace p p' => s ≤ (canonicalDT (gateDNF g) τ.1).depth
  let AllBad : Finset (ResSpace p p') := Finset.univ.biUnion Bad
  have hpos_card : 0 < Fintype.card (ResSpace p p') := by
    rw [card_resSpace]
    exact Nat.mul_pos (Nat.choose_pos hp'p) (pow_pos (by decide) _)
  have hall_lt : AllBad.card < Fintype.card (ResSpace p p') := by
    have hmul_lt : (p - p' + 1) ^ s * AllBad.card <
        (p - p' + 1) ^ s * Fintype.card (ResSpace p p') := by
      calc (p - p' + 1) ^ s * AllBad.card
          ≤ (p - p' + 1) ^ s * ∑ g : Fin m, (Bad g).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ g : Fin m, (p - p' + 1) ^ s * (Bad g).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _g : Fin m, (8 * p' * w) ^ s * Fintype.card (ResSpace p p') :=
            Finset.sum_le_sum fun g _ =>
              hastad_switching_ratio (gateDNF g) (hgate_spec g).1 hsp' hp'p
        _ = m * ((8 * p' * w) ^ s * Fintype.card (ResSpace p p')) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = (m * (8 * p' * w) ^ s) * Fintype.card (ResSpace p p') := by ring
        _ < (p - p' + 1) ^ s * Fintype.card (ResSpace p p') :=
            Nat.mul_lt_mul_of_pos_right hbound hpos_card
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  -- Pick a good sub-restriction `τ ∈ ResSpace p p' \ AllBad`!
  have hgood_ne : (Finset.univ \ AllBad : Finset (ResSpace p p')).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨τ, hτ⟩ := hgood_ne
  rw [Finset.mem_sdiff] at hτ
  have hτ_good : ∀ g : Fin m, (canonicalDT (gateDNF g) τ.1).depth < s := by
    intro g
    by_contra hge
    push Not at hge
    exact hτ.2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g,
      Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hge⟩⟩)
  let ρ' : ResSpace n p' := ⟨liftRes ρ.1 e τ.1, by rw [card_stars_liftRes, τ.2]⟩
  refine ⟨ρ', fun x hx => (extends_liftRes_iff ρ.1 e τ.1 x hx).1, ?_⟩
  let gateDT : Fin m → DecTree n := fun g =>
    match L.kind g with
    | .orGate => pushDT e (canonicalDT (gateDNF g) τ.1)
    | .andGate => (pushDT e (canonicalDT (gateDNF g) τ.1)).negate
  refine ⟨gateDT, ?_, ?_⟩
  · intro g
    simp only [gateDT]
    cases L.kind g
    · rw [depth_pushDT]; exact hτ_good g
    · rw [DecTree.depth_negate, depth_pushDT]; exact hτ_good g
  · intro g x hx
    have hpair := extends_liftRes_iff ρ.1 e τ.1 x hx
    have hcdt := canonicalDT_eval (hgate_spec g).1 τ.1 (fun j => x (e j).1) hpair.2
    have hge := (hgate_spec g).2 x hpair.1
    simp only [gateDT]
    cases hkg : L.kind g
    · rw [eval_pushDT, hcdt, hge, hkg]
    · rw [DecTree.eval_negate, eval_pushDT, hcdt, hge, hkg, Bool.not_not]

/-- Base layer (depth `0`) of an `AC0DAG` is computed by decision trees of depth `≤ 1`. -/
private def baseDT {n : ℕ} (i : Fin (2 * n + 2)) : DecTree n :=
  if h1 : i.val < n then .branch ⟨i.val, h1⟩ (.leaf false) (.leaf true)
  else if h2 : i.val < 2 * n then .branch ⟨i.val - n, by omega⟩ (.leaf true) (.leaf false)
  else if i.val = 2 * n then .leaf false
  else .leaf true

private theorem baseDT_spec {n : ℕ} (i : Fin (2 * n + 2)) :
    (baseDT i).depth ≤ 1 ∧ ∀ x : Fin n → Bool, (baseDT i).eval x = AC0DAG.base.evalWire x i := by
  unfold baseDT AC0DAG.evalWire
  split_ifs with h1 h2 h3
  · exact ⟨by simp [DecTree.depth], fun x => by cases hx : x ⟨i.val, h1⟩ <;> simp [DecTree.eval, hx]⟩
  · exact ⟨by simp [DecTree.depth], fun x => by cases hx : x ⟨i.val - n, by omega⟩ <;> simp [DecTree.eval, hx]⟩
  · exact ⟨by simp [DecTree.depth], fun _ => rfl⟩
  · exact ⟨by simp [DecTree.depth], fun _ => rfl⟩

/-- Iterative switching collapse on an `AC0DAG` of depth `d` (`d ≥ 1`) with `S < 2 ^ s`:
collapses all `d` layers simultaneously to decision trees of depth `< s` under a restriction
leaving `p_final` stars whenever `32 * (32 * s) ^ (d - 1) * p_final ≤ n`! -/
private theorem ac0_dag_collapse {n s : ℕ} (hs : 1 ≤ s) :
    ∀ {d w : ℕ} (C : AC0DAG n d w) (p_final : ℕ),
      1 ≤ d → C.size < 2 ^ s → s ≤ p_final →
      32 * (32 * s) ^ (d - 1) * p_final ≤ n →
      ∃ (ρ : ResSpace n p_final) (wireDT : Fin w → DecTree n),
        (∀ j, (wireDT j).depth < s) ∧
        (∀ j x, Extends x ρ.1 → (wireDT j).eval x = C.evalWire x j) := by
  intro d
  induction d with
  | zero => intro _ _ _ hd; omega
  | succ d ih =>
      intro w C p_final _ hsz hsp hbudget
      cases C with
      | layer prev L =>
          rename_i prevW
          cases d with
          | zero =>
              -- Depth `1`: `prev` is `.base` (DT depth `≤ 1`), single switching step from `n` → `p_final`!
              cases prev
              simp only [Nat.add_sub_cancel, pow_zero, mul_one] at hbudget
              have hszL : w < 2 ^ s := by simp only [AC0DAG.size] at hsz; omega
              have hratio : 2 * (8 * p_final * 1) ≤ n - p_final + 1 := by omega
              have hbound : w * (8 * p_final * 1) ^ s < (n - p_final + 1) ^ s := by
                have h2p : 2 ^ s * (8 * p_final * 1) ^ s ≤ (n - p_final + 1) ^ s := by
                  rw [← mul_pow]; exact Nat.pow_le_pow_left hratio s
                by_cases hp0 : (8 * p_final * 1) ^ s = 0
                · rw [hp0, mul_zero]; exact pow_pos (by omega) s
                · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hszL (Nat.pos_of_ne_zero hp0)) h2p
              let ρ₀ : ResSpace n n := ⟨fun _ => none, by simp [stars]⟩
              obtain ⟨ρ', _, gateDT, hgd, hge⟩ := single_layer_collapse ρ₀ L
                (fun x => AC0DAG.base.evalWire x) baseDT
                (fun j => (baseDT_spec j).1) (fun j x _ => (baseDT_spec j).2 x)
                hsp (by omega) hbound
              exact ⟨ρ', gateDT, hgd, hge⟩
          | succ d' =>
              -- Depth `d' + 2`: collapse `prev` (depth `d' + 1`) to `p_mid := 32 * s * p_final` stars,
              -- then apply `single_layer_collapse` from `p_mid` → `p_final` with width `w = s`!
              set p_mid := 32 * s * p_final
              have hbudget_prev : 32 * (32 * s) ^ d' * p_mid ≤ n := by
                have heq : 32 * (32 * s) ^ d' * (32 * s * p_final) =
                    32 * (32 * s) ^ (d' + 1) * p_final := by rw [pow_succ]; ring
                rw [heq]
                simpa [Nat.add_sub_cancel] using hbudget
              have hsz_prev : prev.size < 2 ^ s := by simp only [AC0DAG.size] at hsz; omega
              have hszL : w < 2 ^ s := by simp only [AC0DAG.size] at hsz; omega
              have hs_mid : s ≤ p_mid := by
                calc s ≤ 1 * s * 1 := by omega
                  _ ≤ 32 * s * p_final := Nat.mul_le_mul (Nat.mul_le_mul_right s (by decide)) (by omega)
              obtain ⟨ρ_mid, prevDT, hpd, hpe⟩ :=
                ih prev p_mid (by omega) hsz_prev hs_mid hbudget_prev
              have hratio : 2 * (8 * p_final * s) ≤ p_mid - p_final + 1 := by
                have h1 : p_final ≤ s * p_final := Nat.le_mul_of_pos_left p_final (by omega)
                have h2 : p_mid = 32 * (s * p_final) := by dsimp only [p_mid]; ring
                have h3 : 2 * (8 * p_final * s) = 16 * (s * p_final) := by ring
                omega
              have hbound : w * (8 * p_final * s) ^ s < (p_mid - p_final + 1) ^ s := by
                have h2p : 2 ^ s * (8 * p_final * s) ^ s ≤ (p_mid - p_final + 1) ^ s := by
                  rw [← mul_pow]; exact Nat.pow_le_pow_left hratio s
                have hpos : 0 < (8 * p_final * s) ^ s := pow_pos (by nlinarith) s
                exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hszL hpos) h2p
              have hp_le : p_final ≤ p_mid := by
                calc p_final = 1 * p_final := by ring
                  _ ≤ (32 * s) * p_final := Nat.mul_le_mul_right p_final (by omega)
              obtain ⟨ρ', hsub_ext, gateDT, hgd, hge⟩ := single_layer_collapse ρ_mid L
                (fun x => prev.evalWire x) prevDT
                (fun j => le_of_lt (hpd j)) hpe hsp hp_le hbound
              exact ⟨ρ', gateDT, hgd, hge⟩

/-- **General `AC⁰` Collapse Theorem (`ac0_switching_collapse`):**
For every depth-`d` (`d ≥ 2`) layered-DAG `AC⁰` circuit `C` on `n` bits of size `S < 2 ^ s` (`s ≥ 1`),
and any `p_final ≥ s` satisfying `32 * (32 * s) ^ (d - 2) * p_final ≤ n`, there exists a restriction
`ρ ∈ ResSpace n p_final` and a clean `s`-DNF `F` such that on ALL inputs `x` extending `ρ`,
either `C.eval x = evalDNF F x` OR `C.eval x = !(evalDNF F x)` (i.e., `C|_ρ` collapses to a clean
`s`-DNF or `s`-CNF)! -/
theorem ac0_switching_collapse {n d s p_final : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (C : AC0Circuit n d) (hsz : C.size < 2 ^ s) (hsp : s ≤ p_final)
    (hbudget : 32 * (32 * s) ^ (d - 2) * p_final ≤ n) :
    ∃ (ρ : ResSpace n p_final) (F : DNF n) (negOut : Bool),
      IsCleanDNF s F ∧
      (∀ x, Extends x ρ.1 → C.eval x = if negOut then !(evalDNF F x) else evalDNF F x) := by
  cases d with
  | zero => omega
  | succ d' =>
      cases C with
      | layer prev L =>
          have hd' : 1 ≤ d' := by omega
          have hsz_prev : prev.size < 2 ^ s := by simp only [AC0DAG.size] at hsz; omega
          have hbud' : 32 * (32 * s) ^ (d' - 1) * p_final ≤ n := by
            have : d' + 1 - 2 = d' - 1 := by omega
            rwa [← this]
          obtain ⟨ρ, prevDT, hpd, hpe⟩ := ac0_dag_collapse hs prev p_final hd' hsz_prev hsp hbud'
          cases hkg : L.kind ⟨0, by decide⟩
          · -- Top gate is OR → clean `s`-DNF!
            let F : DNF n := (L.inputs ⟨0, by decide⟩).flatMap fun j => dtToDNF ρ.1 (prevDT j)
            refine ⟨ρ, F, false, ?_, ?_⟩
            · intro Cl hCl
              rcases List.mem_flatMap.mp hCl with ⟨j, _, hCj⟩
              have hspec := (dtToDNF_spec (prevDT j) ρ.1).1 Cl hCj
              exact ⟨le_trans hspec.1 (le_of_lt (hpd j)), hspec.2⟩
            · intro x hx
              simp only [Bool.false_eq_true, ↓reduceIte, AC0Circuit.eval, AC0DAG.evalWire,
                AC0Layer.eval, hkg, F, evalDNF, List.any_flatMap]
              congr 1; funext j
              rw [← evalDNF, (dtToDNF_spec (prevDT j) ρ.1).2.2 x hx, hpe j x hx]
          · -- Top gate is AND → negated clean `s`-DNF (clean `s`-CNF)!
            let F : DNF n := (L.inputs ⟨0, by decide⟩).flatMap fun j => dtToDNF ρ.1 (prevDT j).negate
            refine ⟨ρ, F, true, ?_, ?_⟩
            · intro Cl hCl
              rcases List.mem_flatMap.mp hCl with ⟨j, _, hCj⟩
              have hspec := (dtToDNF_spec (prevDT j).negate ρ.1).1 Cl hCj
              rw [DecTree.depth_negate] at hspec
              exact ⟨le_trans hspec.1 (le_of_lt (hpd j)), hspec.2⟩
            · intro x hx
              simp only [↓reduceIte, AC0Circuit.eval, AC0DAG.evalWire, AC0Layer.eval, hkg,
                F, evalDNF, List.any_flatMap]
              have hrev : ((L.inputs ⟨0, by decide⟩).all fun j => prev.evalWire x j) =
                  !((L.inputs ⟨0, by decide⟩).any fun j => !(prev.evalWire x j)) := by
                rw [← list_not_all, Bool.not_not]
              rw [hrev]
              congr 1; congr 1; funext j
              rw [← evalDNF, (dtToDNF_spec (prevDT j).negate ρ.1).2.2 x hx, DecTree.eval_negate,
                hpe j x hx]

/-- **General `AC⁰` Lower Bound from Subcube Sensitivity (`ac0_floor_of_subcube_sensitive`):**
If a Boolean function `f : (Fin n → Bool) → Bool` cannot be computed by any clean `s`-DNF or its
negation on ANY `p_final`-star subcube (`ρ ∈ ResSpace n p_final`), then every depth-`d` (`d ≥ 2`)
layered-DAG `AC⁰` circuit computing `f` must have size **`2 ^ s ≤ C.size`** whenever
`32 * (32 * s) ^ (d - 2) * p_final ≤ n`! -/
theorem ac0_floor_of_subcube_sensitive {n d s p_final : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hsp : s ≤ p_final) (hbudget : 32 * (32 * s) ^ (d - 2) * p_final ≤ n)
    (f : (Fin n → Bool) → Bool)
    (hsens : ∀ (ρ : ResSpace n p_final) (F : DNF n) (negOut : Bool),
      IsCleanDNF s F →
      ∃ x, Extends x ρ.1 ∧ f x ≠ if negOut then !(evalDNF F x) else evalDNF F x)
    (C : AC0Circuit n d) (hcomp : ∀ x, C.eval x = f x) :
    2 ^ s ≤ C.size := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ρ, F, negOut, hclean, heq⟩ := ac0_switching_collapse hd hs C hlt hsp hbudget
  obtain ⟨x, hx, hne⟩ := hsens ρ F negOut hclean
  exact hne ((hcomp x).symm.trans (heq x hx))

/-- The `n`-bit Parity (XOR) function. -/
def parityFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

private theorem parityFn_flip {n : ℕ} (x : Fin n → Bool) (v : Fin n) :
    parityFn n (fun i => if i = v then !(x v) else x i) = !(parityFn n x) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin n)) (acc : Bool), l.Nodup →
      l.foldl (fun a i => xor a (if i = v then !(x v) else x i)) acc =
        if v ∈ l then !(l.foldl (fun a i => xor a (x i)) acc)
        else l.foldl (fun a i => xor a (x i)) acc := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a rest ih =>
        intro acc hnod
        have hnc := List.nodup_cons.mp hnod
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hav : a = v
        · subst hav
          have hnot : a ∉ rest := hnc.1
          simp only [↓reduceIte, true_or]
          rw [ih _ hnc.2]
          simp only [hnot, ↓reduceIte]
          -- Show `foldl (xor · (x i)) (xor acc !(x a)) rest = !(foldl (xor · (x i)) (xor acc (x a)) rest)`!
          have hflip_acc : ∀ (l' : List (Fin n)) (u : Bool),
              l'.foldl (fun b i => xor b (x i)) (!u) = !(l'.foldl (fun b i => xor b (x i)) u) := by
            intro l'
            induction l' with
            | nil => intro _; rfl
            | cons z zs ihz =>
                intro u; simp only [List.foldl_cons]
                have hx : xor (!u) (x z) = !(xor u (x z)) := by cases u <;> cases x z <;> rfl
                rw [hx, ihz]
          have hx0 : xor acc (!(x a)) = !(xor acc (x a)) := by cases acc <;> cases x a <;> rfl
          rw [hx0, hflip_acc]
        · have hva : v ≠ a := Ne.symm hav
          simp only [hav, hva, ↓reduceIte, false_or]
          exact ih _ hnc.2
  rw [hgo (List.finRange n) false (List.nodup_finRange n)]
  simp only [List.mem_finRange, ↓reduceIte]

/-- **Håstad's Exponential Depth-`d` `AC⁰` Lower Bound for Parity (`2 ^ Ω(n ^ (1 / (d - 1)))`):**
For every `d ≥ 2`, `s ≥ 1`, and `n` satisfying `32 * (32 * s) ^ (d - 2) * (s + 1) ≤ n`,
EVERY depth-`d` layered-DAG unbounded-fan-in `AC⁰` circuit computing `Parity n` must have at least
**`2 ^ s`** gates! -/
theorem parity_not_in_AC0 {n d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hbudget : 32 * (32 * s) ^ (d - 2) * (s + 1) ≤ n)
    (C : AC0Circuit n d) (hcomp : ∀ x, C.eval x = parityFn n x) :
    2 ^ s ≤ C.size := by
  refine ac0_floor_of_subcube_sensitive hd hs (by omega) hbudget (parityFn n) ?_ C hcomp
  intro ρ F negOut hclean
  -- Pick the canonical all-`false` extension `x₀` of `ρ`.
  let x₀ : Fin n → Bool := fun i => match ρ.1 i with | some b => b | none => false
  have hx₀_ext : Extends x₀ ρ.1 := fun i b hi => by simp [x₀, hi]
  -- If `evalDNF F x` is ALWAYS `false` on `ρ`, pick any star `v` of `ρ` and flip `x₀` at `v`!
  by_cases hsat : ∃ x, Extends x ρ.1 ∧ evalDNF F x = true
  · rcases hsat with ⟨x, hx, hFx⟩
    -- Some term `C_t ∈ F` (of length `≤ s`) is satisfied by `x`!
    have hFx_any := hFx
    rw [evalDNF, List.any_eq_true] at hFx_any
    rcases hFx_any with ⟨Ct, hCtF, hCtx⟩
    have hCt_len : Ct.length ≤ s := (hclean Ct hCtF).1
    -- Since `(stars ρ.1).card = s + 1 > s ≥ Ct.length`, some star `v ∈ stars ρ.1` is NOT read by `Ct`!
    let used : Finset (Fin n) := (Ct.map Literal.var).toFinset
    have hused_le : used.card ≤ s := le_trans (List.toFinset_card_le _) (by simpa using hCt_len)
    have hdiff_ne : (stars ρ.1 \ used).Nonempty := by
      have hcard : (stars ρ.1).card - used.card ≤ (stars ρ.1 \ used).card :=
        Finset.le_card_sdiff used (stars ρ.1)
      rw [ρ.2] at hcard
      exact Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hv
    have hv_star : ρ.1 v = none := by
      have := hv.1; simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
    have hv_notused : ∀ ℓ ∈ Ct, ℓ.var ≠ v := by
      intro ℓ hℓ heq
      exact hv.2 (List.mem_toFinset.mpr (heq ▸ List.mem_map_of_mem hℓ))
    let x' : Fin n → Bool := fun i => if i = v then !(x v) else x i
    have hx'_ext : Extends x' ρ.1 := by
      intro i b hi
      have hne : i ≠ v := fun h => by subst h; rw [hv_star] at hi; simp at hi
      simp only [x', hne, ↓reduceIte]
      exact hx i b hi
    have hFx' : evalDNF F x' = true := by
      rw [evalDNF, List.any_eq_true]
      refine ⟨Ct, hCtF, ?_⟩
      rw [evalTerm, List.all_eq_true] at hCtx ⊢
      intro ℓ hℓ
      have hne := hv_notused ℓ hℓ
      simp only [x', hne, ↓reduceIte]
      exact hCtx ℓ hℓ
    have hpar_flip := parityFn_flip x v
    by_cases h1 : parityFn n x = if negOut then !(evalDNF F x) else evalDNF F x
    · refine ⟨x', hx'_ext, ?_⟩
      rw [hpar_flip, h1, hFx, hFx']
      cases negOut <;> simp
    · exact ⟨x, hx, h1⟩
  · push Not at hsat
    have hF_false : ∀ x, Extends x ρ.1 → evalDNF F x = false := fun x hx =>
      Bool.eq_false_iff.mpr (hsat x hx)
    have hst_ne : (stars ρ.1).Nonempty := Finset.card_pos.mp (by rw [ρ.2]; omega)
    obtain ⟨v, hv⟩ := hst_ne
    have hv_star : ρ.1 v = none := by
      simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv
    let x₁ : Fin n → Bool := fun i => if i = v then !(x₀ v) else x₀ i
    have hx₁_ext : Extends x₁ ρ.1 := by
      intro i b hi
      have hne : i ≠ v := fun h => by subst h; rw [hv_star] at hi; simp at hi
      simp only [x₁, hne, ↓reduceIte]; exact hx₀_ext i b hi
    by_cases h0 : parityFn n x₀ = if negOut then !(evalDNF F x₀) else evalDNF F x₀
    · refine ⟨x₁, hx₁_ext, ?_⟩
      rw [parityFn_flip x₀ v, h0, hF_false x₀ hx₀_ext, hF_false x₁ hx₁_ext]
      cases negOut <;> simp
    · exact ⟨x₀, hx₀_ext, h0⟩

/-! ## 4. Direct Unconditional Compressed `secp256k1` Boolean Edges -/

/-- Bitcoin's SEC1 **257-bit compressed public-key encoding** for scalar `k ∈ {1, ..., n - 1}`:
bits `0..255` are the binary bits of `(ptX k).val`, and bit `256` is the `y`-parity bit
`(ptY k).val % 2 == 1` (`0x02` vs `0x03`). -/
noncomputable def encodeCompressedSecp (k : ℕ) : Fin 257 → Bool :=
  fun i =>
    if i.val < 256 then (ptX k).val.testBit i.val
    else decide ((ptY k).val % 2 = 1)

/-- **Negation Flips ONLY Bit `256` (`y`-Parity):**
For every `k ∈ {1, ..., n - 1}`, the compressed public key of `n - k` has IDENTICAL `x`-bits
`0..255` to `k`, and the EXACT OPPOSITE `y`-parity bit `256`! -/
theorem encodeCompressedSecp_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    encodeCompressedSecp (Secp256k1.n - k) =
      fun i => if i = ⟨256, by decide⟩ then !(encodeCompressedSecp k ⟨256, by decide⟩)
        else encodeCompressedSecp k i := by
  have hneg := pt_neg hk1 hkn
  obtain ⟨_, _, hy_ne, _⟩ := pt_spec hk1 hkn
  have hp_odd : Secp256k1.p % 2 = 1 := by decide
  have hy_pos : 0 < (ptY k).val := by
    by_contra h0
    have hval0 : (ptY k).val = 0 := by omega
    apply hy_ne
    have := (ZMod.natCast_zmod_val (ptY k)).symm
    rw [hval0, Nat.cast_zero] at this
    exact this
  have hy_lt : (ptY k).val < Secp256k1.p := ZMod.val_lt (ptY k)
  have hneg_val : (ptY (Secp256k1.n - k)).val = Secp256k1.p - (ptY k).val := by
    rw [hneg.2]
    have hsum0 : (-ptY k) + ptY k = 0 := neg_add_cancel (ptY k)
    have hval0 : ((-ptY k).val + (ptY k).val) % Secp256k1.p = 0 := by
      rw [← ZMod.val_add, hsum0, ZMod.val_zero]
    have hneg_lt : (-ptY k).val < Secp256k1.p := ZMod.val_lt (-ptY k)
    have hneg_pos : 0 < (-ptY k).val := by
      by_contra h0
      have hv0 : (-ptY k).val = 0 := by omega
      have : -ptY k = 0 := by
        have := (ZMod.natCast_zmod_val (-ptY k)).symm
        rwa [hv0, Nat.cast_zero] at this
      exact hy_ne (neg_eq_zero.mp this)
    have hge : Secp256k1.p ≤ (-ptY k).val + (ptY k).val := by
      by_contra hlt
      push Not at hlt
      rw [Nat.mod_eq_of_lt hlt] at hval0
      omega
    have hmod_eq : ((-ptY k).val + (ptY k).val) % Secp256k1.p =
        (-ptY k).val + (ptY k).val - Secp256k1.p := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega
  funext i
  by_cases hi : i = ⟨256, by decide⟩
  · subst hi
    simp only [encodeCompressedSecp, ↓reduceIte, lt_self_iff_false, hneg_val]
    have hpar : (Secp256k1.p - (ptY k).val) % 2 = 1 ↔ (ptY k).val % 2 ≠ 1 := by omega
    by_cases h1 : (ptY k).val % 2 = 1
    · have h2 : (Secp256k1.p - (ptY k).val) % 2 ≠ 1 := fun h => (hpar.mp h) h1
      simp [h1, h2]
    · have h2 : (Secp256k1.p - (ptY k).val) % 2 = 1 := hpar.mpr h1
      simp [h1, h2]
  · have hilt : i.val < 256 := by
      have := i.isLt
      have hne : i.val ≠ 256 := fun h => hi (Fin.ext h)
      omega
    simp only [hi, ↓reduceIte, encodeCompressedSecp, hilt, hneg.1]

/-- **Injectivity of Bitcoin's 257-Bit Compressed Public Key:**
Distinct private keys `k₁, k₂ ∈ {1, ..., n - 1}` map to distinct 257-bit strings! -/
theorem encodeCompressedSecp_injOn :
    Set.InjOn encodeCompressedSecp (Finset.Icc 1 (Secp256k1.n - 1)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
  have hn1 : 1 < Secp256k1.n := by decide
  have hkn₁ : k₁ < Secp256k1.n := by omega
  have hkn₂ : k₂ < Secp256k1.n := by omega
  -- Step 1: Equal `x`-bits `0..255` imply `(ptX k₁).val = (ptX k₂).val`, hence `ptX k₁ = ptX k₂`.
  have hxval : (ptX k₁).val = (ptX k₂).val := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 256
    · have hbit := congrFun heq ⟨j, by omega⟩
      simpa [encodeCompressedSecp, hj] using hbit
    · have h1 : (ptX k₁).val < 2 ^ 256 := lt_trans (ZMod.val_lt _) (by decide)
      have h2 : (ptX k₂).val < 2 ^ 256 := lt_trans (ZMod.val_lt _) (by decide)
      have hpow : 2 ^ 256 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]
  have hx_eq : ptX k₁ = ptX k₂ := by
    rw [← ZMod.natCast_zmod_val (ptX k₁), ← ZMod.natCast_zmod_val (ptX k₂), hxval]
  -- Step 2: By `X_eq_iff`, either `k₁ = k₂` or `k₂ = n - k₁`; the latter flips bit `256`!
  obtain ⟨hns₁, hP₁, _, _⟩ := pt_spec hk₁.1 hkn₁
  obtain ⟨hns₂, hP₂, _, _⟩ := pt_spec hk₂.1 hkn₂
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns₁) (h₂ := hns₂)).mp hx_eq
  rw [← hP₁, ← hP₂] at hiff
  rcases hiff with hpos | hneg
  · have hsub : (k₁ : ZMod Secp256k1.n) • Secp256k1.gen = (k₂ : ZMod Secp256k1.n) • Secp256k1.gen := by
      ext
      rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hkn₁, Nat.mod_eq_of_lt hkn₂]
      exact hpos
    have hz := congrArg ZMod.val (smul_gen_bijective.1 hsub)
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkn₁, Nat.mod_eq_of_lt hkn₂] at hz
  · exfalso
    have hsum : (k₁ + k₂) • Secp256k1.G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
    have hsub : ((k₁ + k₂ : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen = 0 := by
      ext
      rw [zmod_smul_gen_val, ZMod.val_natCast]
      have hmod : ((k₁ + k₂) % Secp256k1.n) • Secp256k1.G = (k₁ + k₂) • Secp256k1.G := by
        conv_rhs => rw [← Nat.div_add_mod (k₁ + k₂) Secp256k1.n, mul_comm Secp256k1.n ((k₁ + k₂) / Secp256k1.n)]
        rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
      rw [hmod, hsum]; rfl
    have hdvd : Secp256k1.n ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff (k₁ + k₂) Secp256k1.n).mp
      (smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod Secp256k1.n) Secp256k1.gen).symm))
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left Secp256k1.n hq2; omega
        · omega
    subst hq1
    have hk₂_eq : k₂ = Secp256k1.n - k₁ := by omega
    have hbit := congrFun heq ⟨256, by decide⟩
    rw [hk₂_eq, encodeCompressedSecp_neg hk₁.1 hkn₁] at hbit
    simp only [↓reduceIte] at hbit
    cases encodeCompressedSecp k₁ ⟨256, by decide⟩ <;> simp at hbit

/-- **Sign-Bit Flip Always Flips the Private Key's LSB (Bit 0):**
Because Bitcoin's group order `Secp256k1.n` is odd, negating a point (flipping bit `256` of the
compressed public key) ALWAYS flips `decide (k % 2 = 1)`! -/
theorem secp256k1_lsb_negation_flip {k : ℕ} (_hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    decide ((Secp256k1.n - k) % 2 = 1) = !(decide (k % 2 = 1)) := by
  have hn_odd : Secp256k1.n % 2 = 1 := by decide
  by_cases h : k % 2 = 1
  · have h2 : (Secp256k1.n - k) % 2 ≠ 1 := by omega
    simp [h, h2]
  · have h2 : (Secp256k1.n - k) % 2 = 1 := by omega
    simp [h, h2]

/-- **Every Satisfiable Term in Any DNF for `secp256k1` Private-Key LSB Must Read the `y`-Parity Bit:**
If a 257-bit DNF `F` computes bit 0 (`decide (k % 2 = 1)`) of the private key on all valid
compressed `secp256k1` public keys, then EVERY term `C ∈ F` satisfied by at least one valid
compressed key MUST contain a literal on bit `256`! -/
theorem secp256k1_lsb_dnf_reads_sign (F : DNF 257)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalDNF F (encodeCompressedSecp k) = decide (k % 2 = 1))
    (C : Term 257) (hCF : C ∈ F)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 (Secp256k1.n - 1))
    (hsat : evalTerm C (encodeCompressedSecp k) = true) :
    ∃ ℓ ∈ C, ℓ.var = ⟨256, by decide⟩ := by
  by_contra hno
  push Not at hno
  have hk_i := Finset.mem_Icc.mp hk
  have hn1 : 1 < Secp256k1.n := by decide
  have hkn : k < Secp256k1.n := by omega
  have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- Since `C` never reads bit `256`, `C` is ALSO satisfied at `encodeCompressedSecp (n - k)`!
  have hsat_neg : evalTerm C (encodeCompressedSecp (Secp256k1.n - k)) = true := by
    rw [evalTerm, List.all_eq_true] at hsat ⊢
    intro ℓ hℓ
    rw [encodeCompressedSecp_neg hk_i.1 hkn]
    simp only [hno ℓ hℓ, ↓reduceIte]
    exact hsat ℓ hℓ
  have hF_pos : evalDNF F (encodeCompressedSecp k) = true := by
    rw [evalDNF, List.any_eq_true]; exact ⟨C, hCF, hsat⟩
  have hF_neg : evalDNF F (encodeCompressedSecp (Secp256k1.n - k)) = true := by
    rw [evalDNF, List.any_eq_true]; exact ⟨C, hCF, hsat_neg⟩
  rw [hcomp k hk] at hF_pos
  rw [hcomp (Secp256k1.n - k) hnk_mem, secp256k1_lsb_negation_flip hk_i.1 hkn, hF_pos] at hF_neg
  simp at hF_neg

/-- A multi-valued decision tree on `Fin n → Bool` outputting values in `Out`. -/
inductive ValTree (n : ℕ) (Out : Type) : Type where
  | leaf (out : Out) : ValTree n Out
  | branch (var : Fin n) (lo hi : ValTree n Out) : ValTree n Out

def ValTree.depth {n : ℕ} {Out : Type} : ValTree n Out → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => max lo.depth hi.depth + 1

def ValTree.eval {n : ℕ} {Out : Type} : ValTree n Out → (Fin n → Bool) → Out
  | .leaf out, _ => out
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

private def ValTree.leaves {n : ℕ} {Out : Type} : ValTree n Out → List Out
  | .leaf out => [out]
  | .branch _ lo hi => lo.leaves ++ hi.leaves

private theorem ValTree.eval_mem_leaves {n : ℕ} {Out : Type} (t : ValTree n Out) (x : Fin n → Bool) :
    t.eval x ∈ t.leaves := by
  induction t with
  | leaf out => simp [eval, leaves]
  | branch v _ _ ihl ihr =>
      simp only [eval, leaves, List.mem_append]
      split_ifs
      · exact Or.inr ihr
      · exact Or.inl ihl

private theorem ValTree.leaves_length_le_two_pow_depth {n : ℕ} {Out : Type} (t : ValTree n Out) :
    t.leaves.length ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [leaves, depth]
  | branch _ lo hi ihl ihr =>
      simp only [leaves, depth, List.length_append]
      have h1 : lo.leaves.length ≤ 2 ^ max lo.depth hi.depth :=
        le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have h2 : hi.leaves.length ≤ 2 ^ max lo.depth hi.depth :=
        le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      rw [pow_succ']; omega

/-- **Unconditional Exact Decision-Tree Depth Floor on Compressed `secp256k1` (`depth ≥ 256`):**
Every 257-bit decision tree recovering the private key `k` on all `n - 1` compressed `secp256k1`
public keys must have **`depth ≥ 256`**. -/
theorem secp256k1_compressed_tree_depth_ge_256 (t : ValTree 257 ℕ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), t.eval (encodeCompressedSecp k) = k) :
    256 ≤ t.depth := by
  have hsub : Finset.Icc 1 (Secp256k1.n - 1) ⊆ t.leaves.toFinset := by
    intro k hk
    rw [List.mem_toFinset, ← hcomp k hk]
    exact t.eval_mem_leaves _
  have hle : Secp256k1.n - 1 ≤ 2 ^ t.depth := by
    calc Secp256k1.n - 1
        = (Finset.Icc 1 (Secp256k1.n - 1)).card := by rw [Nat.card_Icc]; simp
      _ ≤ t.leaves.toFinset.card := Finset.card_le_card hsub
      _ ≤ t.leaves.length := List.toFinset_card_le _
      _ ≤ 2 ^ t.depth := t.leaves_length_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ t.depth ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig : 2 ^ 255 < Secp256k1.n - 1 := by decide
  omega

/-- **Unconditional `50%`-Accurate Decision-Tree Depth Floor on Compressed `secp256k1` (`depth ≥ 255`):**
Every 257-bit decision tree recovering the private key `k` on at least **half** of all compressed
`secp256k1` public keys (`n - 1 ≤ 2 * |S|`) must have **`depth ≥ 255`**. -/
theorem secp256k1_compressed_half_tree_depth_ge_255 (t : ValTree 257 ℕ)
    (S : Finset ℕ) (_hS : S ⊆ Finset.Icc 1 (Secp256k1.n - 1))
    (hcomp : ∀ k ∈ S, t.eval (encodeCompressedSecp k) = k)
    (hhalf : Secp256k1.n - 1 ≤ 2 * S.card) :
    255 ≤ t.depth := by
  have hsub : S ⊆ t.leaves.toFinset := by
    intro k hk
    rw [List.mem_toFinset, ← hcomp k hk]
    exact t.eval_mem_leaves _
  have hle : S.card ≤ 2 ^ t.depth :=
    le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) t.leaves_length_le_two_pow_depth)
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ t.depth ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig : 2 * 2 ^ 254 < Secp256k1.n - 1 := by decide
  omega

end RhoFloor.AC0Floor
