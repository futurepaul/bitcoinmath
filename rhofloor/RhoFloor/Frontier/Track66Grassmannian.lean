module

public import RhoFloor.Frontier.Track60TiledCosetAvoidAndGBHardness
public import RhoFloor.Frontier.Track66AndXor
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60 Module
variable {N t r d : ℕ}

abbrev Gr (r t : ℕ) := {W : Submodule Bit (Dial t) // finrank Bit W = r}

theorem enlarge (U : Submodule Bit (Dial t)) (hu : finrank Bit U ≤ r) (hr : r ≤ t) :
    ∃ W : Gr r t, U ≤ W.val := by
  induction r, hu using Nat.le_induction with
  | base => exact ⟨⟨U,rfl⟩,le_rfl⟩
  | succ r _ ih =>
    obtain ⟨W,hW⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := W.val.exists_of_finrank_lt (by simpa [W.property, Dial, Word] using hr)
    have hn : x ∉ W.val := by simpa using hx 1 one_ne_zero
    exact ⟨⟨_, (Submodule.finrank_sup_span_singleton hn).trans (congrArg Nat.succ W.property)⟩,
      hW.trans le_sup_left⟩

theorem lowRank_strip_iff_mem_grassmannian_union (hr : r ≤ t) (X : Matrix (Fin t) (Fin N) Bit) :
    X.rank ≤ r ↔ ∃ W : Gr r t, ∀ j, Xᵀ j ∈ W.val := by
  rw [rank_eq_finrank_span_cols]
  constructor
  · intro h
    obtain ⟨W,hW⟩ := enlarge _ h hr
    exact ⟨W,fun j => hW (Submodule.subset_span (Set.mem_range_self j))⟩
  rintro ⟨W,hW⟩
  exact (Submodule.finrank_mono (Submodule.span_le.mpr
    (show Set.range X.col ⊆ W.val from by rintro _ ⟨j,rfl⟩; exact hW j))).trans W.property.le

private theorem prod_lower (n k : ℕ) (hk : 2^k ≤ n) :
    n^k * (n + 1 - 2^k) ≤ n * ∏ i ∈ range k, (n - 2^i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hk
    specialize ih (by omega)
    rw [prod_range_succ, ← mul_assoc, pow_succ, pow_succ, mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have h1 : n + 1 - 2^k + 2^k = n+1 := by omega
    have h2 : n - 2^k + 2^k = n := by omega
    have h3 : n+1-2^k*2 + 2^k*2 = n+1 := by omega
    have hp : 1 ≤ 2^k := Nat.one_le_two_pow
    nlinarith only [congrArg (· * n) h3, congrArg (· * n) h1,
      congrArg (· * (n + 1 - 2^k)) h2, congrArg (· * 2^k) h1, Nat.mul_le_mul_left (2^k) hp]

theorem bases_quarter (r : ℕ) :
    (2^r)^r < 4 * ∏ i : Fin r, (2^r - 2^i.val) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    change (2^(r+1))^(r+1) < 4 * ((∏ i : Fin r, (2^(r+1) - 2^i.val)) * (2^(r+1)-2^r))
    rw [Fin.prod_univ_eq_prod_range (fun i => 2^(r+1) - 2^i)]
    have hh := prod_lower (2^(r+1)) r (by rw [pow_succ]; omega)
    rw [pow_succ 2, show 2^r*2+1-2^r = 2^r+1 by omega] at hh
    rw [pow_succ 2, show 2^r*2-2^r = 2^r by omega, pow_succ]
    linarith only [hh, show 0 < (2^r*2)^r by positivity]

abbrev Frames (W : Gr r t) := {s : Fin r → W.val // LinearIndependent Bit s}

def forgetFrame (p : Σ W : Gr r t, Frames W) : Fin r → Dial t :=
  p.1.val.subtype ∘ p.2.val

theorem recover_space (p : Σ W : Gr r t, Frames W) :
    Submodule.span Bit (Set.range (forgetFrame p)) = p.1.val := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (p.2.val i).property
  have hi : LinearIndependent Bit (forgetFrame p) :=
    p.2.property.map' _ (LinearMap.ker_eq_bot.mpr p.1.val.injective_subtype)
  rw [finrank_span_eq_card hi, Fintype.card_fin, p.1.property]

theorem grassmannian_card_lt (hr : r ≤ t) : Nat.card (Gr r t) < 4 * 2^(r*(t-r)) := by
  classical
  let := Fintype.ofFinite (Gr r t)
  have hi : Function.Injective (forgetFrame (r := r) (t := t)) := by
    intro p q he
    have e : p.1 = q.1 := Subtype.ext ((recover_space p).symm.trans (by rw [he, recover_space]))
    rcases p with ⟨W,u⟩
    rcases q with ⟨V,v⟩
    change W = V at e
    subst V
    exact congrArg (Sigma.mk W) (Subtype.ext (funext fun i => Subtype.ext (congrFun he i)))
  have hc := Nat.card_le_card_of_injective _ hi
  have hf (W : Gr r t) : Nat.card (Frames W) = ∏ i : Fin r, (2^r - 2^i.val) := by
    rw [Frames, card_linearIndependent (K := Bit) W.property.ge, W.property]
    simp [Bit, ZMod.card]
  rw [Nat.card_sigma, Nat.card_fun, Nat.card_fin] at hc
  simp only [hf, sum_const, smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card] at hc
  have ht : Nat.card (Dial t) = 2^t := by simp [Dial, Word, Bit, ZMod.card]
  rw [ht] at hc
  by_contra! hn
  have hb := Nat.mul_lt_mul_of_pos_left (bases_quarter r)
    (show 0 < 2^(r*(t-r)) by positivity)
  have he : 2^(r*(t-r)) * (2^r)^r = (2^t)^r := by
    rw [← pow_mul, ← pow_add, ← pow_mul, ← Nat.left_distrib, Nat.sub_add_cancel hr, mul_comm r t]
  rw [he] at hb
  apply hb.not_ge
  rw [← mul_assoc, mul_comm _ 4]
  exact (Nat.mul_le_mul_right _ hn).trans hc


/-- Track 57 bit fixing applies also to images with varying domain types. -/
theorem union_avoid {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
    {U : I → Type} [∀ i, Finite (U i)] (f : ∀ i, U i → Word J)
    (h : ∑ i, Nat.card (U i) < 2^Fintype.card J) :
    ∃ y, ∀ i x, f i x ≠ y := by
  classical
  let _ : ∀ i, Fintype (U i) := fun i => Fintype.ofFinite _
  let A (i : I) := univ.image (f i)
  have hs (i : I) : slice (A i) ∅ 0 = A i := by ext; simp [mem_slice]
  have hp : potential A ∅ 0 < 2^Fintype.card J := by
    apply lt_of_le_of_lt _ h
    apply sum_le_sum
    intro i _
    rw [hs, Nat.card_eq_fintype_card, ← card_univ]
    exact card_image_le
  exact ⟨unionTarget A, fun i x he => chooseBits_sound A _ ∅ 0 (by simp) hp i
    (mem_image.mpr ⟨x,mem_univ _,he⟩)⟩

theorem strip_avoid (hr : r ≤ t) (K : Submodule Bit (Square N))
    (hd : finrank Bit K ≤ d) (hc : d + r*(t-r) + 2 ≤ (t-r)*N) (ρ : Fin t → Fin N) :
    ∃ X : Matrix (Fin t) (Fin N) Bit, ∀ Z ∈ K, r < (X + Z.submatrix ρ id).rank := by
  classical
  let _ := Fintype.ofFinite (Gr r t)
  let U (W : Gr r t) := K × (Fin N → W.val)
  let f (W : Gr r t) (u : U W) (p : Fin t × Fin N) := (u.2 p.2).val p.1 - u.1.val (ρ p.1) p.2
  have hh (W : Gr r t) : Nat.card (U W) = 2^(finrank Bit K + r*N) := by
    unfold U
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := Bit),
      Module.natCard_eq_pow_finrank (K := Bit) (V := W.val), W.property, pow_add, pow_mul]
    simp [Bit, ZMod.card]
  have hsize : ∑ W, Nat.card (U W) < 2^Fintype.card (Fin t × Fin N) := by
    simp only [hh, sum_const, smul_eq_mul, card_univ, Nat.card_prod, Nat.card_fin,
      ← Nat.card_eq_fintype_card]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (grassmannian_card_lt hr) (by positivity))
    rw [show 4 = 2^2 by rfl, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have he : (t-r)*N + r*N = t*N := by rw [← add_mul, Nat.sub_add_cancel hr]
    omega
  let _ : LinearOrder (Fin t × Fin N) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  obtain ⟨y,hy⟩ := union_avoid (U := U) f hsize
  let X : Matrix (Fin t) (Fin N) Bit := of fun i j => y (i,j)
  refine ⟨X, fun Z hz => ?_⟩
  by_contra! h
  obtain ⟨W,hw⟩ := (lowRank_strip_iff_mem_grassmannian_union hr _).mp h
  apply hy W (⟨Z,hz⟩, fun j => ⟨_,hw j⟩)
  funext p
  simp [f, X]

def extractTopStrip (t : ℕ) (X : Square N) : Matrix (Fin t) (Fin N) Bit :=
  of fun i j => if h : i.val < N then X ⟨i.val,h⟩ j else 0

theorem grassmannian_strip_coset_avoid (_hr : 1 ≤ r) (ht : r+1 ≤ t) (htN : t ≤ N)
    (K : Submodule Bit (Square N)) (hd : finrank Bit K ≤ d)
    (hc : d + r*(t-r) + 2 ≤ (t-r)*N) :
    ∃ Mstar : Square N, ∀ Z ∈ K, r < (extractTopStrip t (Mstar + Z)).rank := by
  classical
  let e := Fin.castLEEmb htN
  obtain ⟨X,hX⟩ := strip_avoid (by omega : r ≤ t) K hd hc e
  let A : Square N := of (Function.extend e (fun i => X i) 0)
  refine ⟨A, fun Z hz => ?_⟩
  have he : extractTopStrip t (A+Z) = X + Z.submatrix e id := by
    ext i j
    rw [extractTopStrip, of_apply, dite_eq_left (i.isLt.trans_le htN)]
    change Function.extend e (fun i => X i) 0 (e i) j + Z (e i) j = X i j + Z (e i) j
    rw [e.injective.extend_apply]
  rw [he]
  exact hX Z hz

open AlmanSuperlogRigidityFloor in
theorem tiled_grassmannian_strip_rigidity_avoid (_hr : 1 ≤ r) (ht : r+1 ≤ t) (htN : t ≤ N)
    (K : Submodule Bit (Square N)) (hd : finrank Bit K ≤ d)
    (hc : d + r*(t-r) + 2 ≤ (t-r)*N) :
    ∃ Mstar : Square N, ∀ Z ∈ K, N/t ≤ matrixRigidity (Mstar + Z) r := by
  classical
  let e : Fin (N/t) × Fin t ↪ Fin N :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self N t))
  let ρ (i : Fin (N/t)) (j : Fin t) := e (i,j)
  choose X hX using fun i => strip_avoid (by omega : r ≤ t) K hd hc (ρ i)
  let rows (p : Fin (N/t) × Fin t) := X p.1 p.2
  let A : Square N := of (Function.extend e rows 0)
  refine ⟨A,fun Z hz => ?_⟩
  have hq := Nat.div_pos htN (by omega)
  suffices h : N/t - 1 < matrixRigidity (A+Z) r by omega
  rw [matrixRigidity_gt_iff]
  intro L hl
  have hh (i : Fin (N/t)) : ∃ j k, (A+Z) (ρ i j) k ≠ L (ρ i j) k := by
    by_contra! he
    have eq : X i + Z.submatrix (ρ i) id = L.submatrix (ρ i) id := by
      ext j k
      have hv := he j k
      simpa only [Matrix.add_apply,A,of_apply,ρ,e.injective.extend_apply,rows,submatrix_apply,id] using hv
    have hb := hX i Z hz
    rw [eq] at hb
    exact hb.not_ge ((rank_submatrix_le _ _ _).trans hl)
  choose j k hk using hh
  let p (i : Fin (N/t)) := (ρ i (j i), k i)
  have hi : Function.Injective p := fun _ _ h =>
    congrArg Prod.fst (e.injective (congrArg Prod.fst h))
  apply lt_of_lt_of_le (show N/t - 1 < #(univ.image p) by
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    omega)
  unfold matHammingDist
  apply card_le_card
  rintro _ hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  simp only [mem_filter, mem_univ, true_and]
  exact hk i
