module

public import RhoFloor.Frontier.Track84Bias

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

open RhoFloor.Track80
variable {n m k s : ℕ} {U W Y D P : Bank n} {F : Cube n → Cube m}

open RhoFloor.Track58 hiding Cube twice
open RhoFloor.Track61
variable {b r d a δ : ℕ}

def weight (x : Fin b → Cube r) := (univ.filter (fun i => x i ≠ 0)).card

def Distance (C : Submodule B (Fin b → Cube r)) (δ : ℕ) :=
  (∀ x ∈ C, x ≠ 0 → δ ≤ weight x) ∧ ∃ x ∈ C, x ≠ 0 ∧ weight x = δ

variable {C : Submodule B (Fin b → Cube r)}

theorem singleton_bound (h : Distance C δ) :
    1 ≤ δ ∧ δ ≤ b ∧ finrank B C ≤ r*(b-δ+1) := by
  obtain ⟨x,_,hn,hx⟩ := h.2
  have hd : 1 ≤ δ := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    rw [← hx,weight]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hb : δ ≤ b := by rw [← hx]; exact (card_le_univ _).trans (Fintype.card_fin _).le
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin b)))
    (n := b-δ+1) (by simp; omega)
  let p : C →ₗ[B] (↥s → Cube r) := LinearMap.pi fun i => (LinearMap.proj i.val).comp C.subtype
  have hi : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    by_contra hn
    have he := h.1 z z.property (fun e => hn (Subtype.ext e))
    have hu : weight z.val ≤ sᶜ.card := by
      apply Finset.card_le_card
      intro i hi
      exact mem_compl.mpr fun hh => (mem_filter.mp hi).2 (congrFun hz ⟨i,hh⟩)
    rw [card_compl,hs,Fintype.card_fin] at hu
    omega
  refine ⟨hd,hb,(LinearMap.finrank_le_finrank_of_injective hi).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  simp [Cube,Word,hs,mul_comm]

theorem code_ceiling (h : Distance C δ) (hd : 2 ≤ d) (ha : a ≤ d*s) :
    finrank B C + d - 3 + (δ*a+d-1)/d ≤ b * max r s + d - 2 + max r s := by
  obtain ⟨_,hb,hk⟩ := singleton_bound h
  have he : (δ*a+d-1)/d ≤ δ*s := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    have := Nat.mul_le_mul_left δ ha
    rw [show δ*(d*s) = δ*s*d by ring] at this
    rw [Nat.succ_mul]; omega
  have h1 := Nat.mul_le_mul_left δ (le_max_right r s)
  have h2 := Nat.mul_le_mul_right (b-δ+1) (le_max_left r s)
  have h3 : max r s * (b-δ+1) + δ * max r s = b * max r s + max r s := by
    rw [mul_comm (max r s),← add_mul,show b-δ+1+δ = b+1 by omega,add_mul,one_mul]
  omega

theorem exterior_ceiling (h : Distance C δ) (hr : 2 ≤ r) {e : ℕ} (he : e ≤ δ) :
    finrank B C + e ≤ b*r+1 ∧ finrank B C + d + e - 1 ≤ b*r+d := by
  obtain ⟨hl,hb,hk⟩ := singleton_bound h
  have hu : r*(b-δ+1) + (δ-1)*r = b*r := by
    rw [mul_comm r,← add_mul,show b-δ+1+(δ-1) = b by omega]
  have := Nat.mul_le_mul_left (δ-1) hr
  omega

theorem forced_code_ceiling (h : Computes F s) (hs : Function.Surjective F)
    (hc : Distance C δ) (hd : 2 ≤ d) {f : Signal m} (hf : f ∈ RM _ d)
    (ha : f ∘ F ∈ A n) (hb : bias d f ≤ (1/2 : ℚ)^a) :
    finrank B C + d - 3 + (δ*a+d-1)/d ≤ b * max r s + d - 2 + max r s :=
  code_ceiling hc hd (analytic_rank h hs hd hf ha hb).1

def polar (f : Signal m) (hf : f ∈ RM _ 2) : Cube m →ₗ[B] Cube m →ₗ[B] B :=
  let p (u v : Cube m) := diff v (diff u f) 0
  have hu (v u w) : p (u+w) v = p u v + p w v := last_add hf (fun _ => v) u w
  have hv (u v w) : p u (v+w) = p u v+p u w :=
    last_add (rm_succ.mp hf u) Fin.elim0 v w
  let L (u) : Cube m →ₗ[B] B :=
    { toFun := p u
      map_add' := hv u
      map_smul' := by
        intro c v
        rcases bit c with rfl|rfl <;> simp [p] }
  { toFun := L
    map_add' := fun u w => LinearMap.ext (fun v => hu v u w)
    map_smul' := by
      intro c u
      ext v
      rcases bit c with rfl|rfl <;> simp [L,p] }

theorem polar_bias (f : Signal m) (hf : f ∈ RM _ 2) :
    bias 2 f = (1/2 : ℚ)^finrank B (polar f hf).range := by
  classical
  let L := polar f hf
  have he (u : Cube m) : bias 1 (diff u f) = if u ∈ L.ker then 1 else 0 := by
    have e : bias 1 (diff u f) = avg (fun v => phase (L u v)) := by
      rw [bias_succ]; simp [bias,Phi_d,cube,avg_const,L,polar]
    rw [e,char_avg (L u).map_add]
    simp [LinearMap.ext_iff]
  rw [bias_succ,avg]
  simp_rw [he]
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_zero (R := ℚ)]
  simp only [← Nat.cast_ite,← Nat.cast_sum,← card_filter,← Fintype.card_subtype]
  change (Fintype.card L.ker : ℚ) / Fintype.card (Cube m) = (1/2 : ℚ)^finrank B L.range
  have hd := L.finrank_range_add_finrank_ker
  rw [Module.card_eq_pow_finrank (K := B),Module.card_eq_pow_finrank (K := B) (V := Cube m),
    show Fintype.card B = 2 from ZMod.card _,← hd,pow_add]
  push_cast
  rw [div_pow,one_pow,div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]

theorem symplectic_ceiling (h : Computes F s) (hs : Function.Surjective F)
    {f : Signal m} (hf : f ∈ RM _ 2) (ha : f ∘ F ∈ A n) :
    finrank B (polar f hf).range ≤ 2*s :=
  (analytic_rank h hs le_rfl hf ha (polar_bias f hf).le).1

end RhoFloor.Track84
