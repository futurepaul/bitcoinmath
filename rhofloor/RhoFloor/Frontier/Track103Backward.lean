module
public import RhoFloor.Frontier.Track103Game
public import RhoFloor.Frontier.Track103Girth

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

theorem partition_count {D V Z : Type} [Fintype D] [Fintype V] [DecidableEq V]
    [Fintype Z] [DecidableEq Z] {σ : D → Equiv.Perm V} {K : ℕ}
    (thin : Thin σ K) (layout : V → Z) (cap : ∀ z, #{x | layout x = z} ≤ K) :
    (∑ a : D × V, if layout (σ a.1 a.2) = layout a.2 then (1:ℝ) else 0) ≤ Fintype.card V := by
  have h := sum_le_sum (s := univ) fun z _ => forest_count thin _ (cap z)
  have rhs : (∑ z, (#{x | layout x = z} : ℝ)) = Fintype.card V := by
    simpa using sum_fiberwise univ layout (fun _ => (1:ℝ))
  rw [rhs,sum_comm] at h
  rw [Fintype.sum_prod_type]
  apply le_trans _ h
  refine sum_le_sum fun i _ => ?_
  simp only [sum_filter,mem_filter,mem_univ,true_and]
  rw [sum_comm]
  simp

def separation {H V Z : Type} [Fintype H] [DecidableEq Z]
    (p : H → ℝ) (layout : H → V → Z) (x y : V) : ℝ :=
  ∑ h, p h * (if layout h x = layout h y then 0 else 1)

theorem mean_separation {D V H Z : Type} [Fintype D] [Fintype V] [DecidableEq V]
    [Fintype H] [Fintype Z] [DecidableEq Z] {σ : D → Equiv.Perm V} {K : ℕ}
    (thin : Thin σ K) {p : H → ℝ} (hp : p ∈ laws H) (layout : H → V → Z)
    (cap : ∀ h z, #{x | layout h x = z} ≤ K) :
    (Fintype.card (D × V) : ℝ) - Fintype.card V ≤
      ∑ a : D × V, separation p layout (σ a.1 a.2) a.2 := by
  unfold separation
  rw [sum_comm]
  have h (i : H) :
      (Fintype.card (D × V) : ℝ) - Fintype.card V ≤
        ∑ a : D × V, if layout i (σ a.1 a.2) = layout i a.2 then (0:ℝ) else 1 := by
    have e := partition_count thin (layout i) (cap i)
    have t (b : Prop) [Decidable b] : (if b then (0:ℝ) else 1) = 1-(if b then 1 else 0) := by
      split <;> norm_num
    simp_rw [t,sum_sub_distrib]
    simpa using sub_le_sub_left e (Fintype.card (D × V) : ℝ)
  have b := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
  rw [← sum_mul,hp.2,one_mul] at b
  simpa only [mul_sum] using b

def vectorGap {V : Type} [Fintype V] (f g : V → ℝ) := ∑ v, (f v - g v)^2

def column {V Z : Type} [DecidableEq Z] (layout : V → Z) (z : Z) (v : V) : ℝ :=
  if layout v = z then 1 else 0

theorem column_bound {V Z : Type} [Fintype V] [DecidableEq Z] {K : ℕ}
    (layout : V → Z) (cap : ∀ z, #{x | layout x = z} ≤ K) (s t : Z) :
    vectorGap (column layout s) (column layout t) ≤ 2*K := by
  have aux (z : Z) : (∑ v, column layout z v) ≤ (K:ℝ) := by
    simpa [column,sum_ite] using (show (#{x | layout x = z} : ℝ) ≤ K by exact_mod_cast cap z)
  apply le_trans _ (show (∑ v, column layout s v) + (∑ v, column layout t v) ≤ 2*K by
    linarith [aux s,aux t])
  rw [← sum_add_distrib]
  exact sum_le_sum fun v _ => by unfold column; split_ifs <;> norm_num

def pull {H V Z : Type} [Fintype H] (p : H → ℝ) (layout : H → V → Z)
    (f : H → Z → V → ℝ) (v w : V) := ∑ h, p h * f h (layout h v) w

theorem two_coordinates {H V Z : Type} [Fintype H] [Fintype V] [DecidableEq V] [DecidableEq Z]
    (p : H → ℝ) (layout : H → V → Z) (x y : V) :
    let F := pull p layout (fun h => column (layout h))
    2 * separation p layout x y ^ 2 ≤ vectorGap (F x) (F y) := by
  intro F
  by_cases e : x = y
  · simp [e,separation,vectorGap]
  have a : F x x - F y x = separation p layout x y := by
    unfold F pull separation
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : layout i x = layout i y <;> simp [column,h]
  have b : F y y - F x y = separation p layout x y := by
    unfold F pull separation
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : layout i x = layout i y <;> simp [column,h,Ne.symm]
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({x,y} : Finset V))
    (f := fun v => (F x v - F y v)^2) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair e,a,sub_sq_comm (F x y),b] at h
  unfold vectorGap
  linarith

-- Equation (7) evaluated against a common upper bound for every final
-- edge. This consequence needs no regularity of the child graphs.
def Back {D V H Z : Type} [Fintype D] [Fintype V] [Fintype H]
    (σ : D → Equiv.Perm V) (p : H → ℝ) (layout : H → V → Z) (factor : ℝ) : Prop :=
  ∀ f : H → Z → V → ℝ, ∀ M : ℝ, (∀ h x y, vectorGap (f h x) (f h y) ≤ M) →
    (∑ a : D × V, vectorGap (pull p layout f (σ a.1 a.2)) (pull p layout f a.2)) ≤
      Fintype.card (D × V) * factor * M

theorem obstruction {D V H Z : Type} [Fintype D] [Nonempty D] [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype H] [Fintype Z] [DecidableEq Z] {σ : D → Equiv.Perm V}
    {K : ℕ} (thin : Thin σ K) {p : H → ℝ} (hp : p ∈ laws H) (layout : H → V → Z)
    (cap : ∀ h z, #{x | layout h x = z} ≤ K) {θ : ℝ} (back : Back σ p layout θ) :
    (1-1/(Fintype.card D : ℝ))^2 ≤ θ*K := by
  let s := fun a : D × V => separation p layout (σ a.1 a.2) a.2
  have a := sum_le_sum (s := univ) fun e : D × V => fun _ =>
    two_coordinates p layout (σ e.1 e.2) e.2
  rw [← mul_sum] at a
  have b := back (fun h => column (layout h)) (2*K) (fun h => column_bound _ (cap h))
  have c : 2 * (∑ e, s e ^ 2) ≤ Fintype.card (D × V) * θ * (2*K) := a.trans b
  have j := sum_mul_sq_le_sq_mul_sq univ (fun _ : D × V => (1:ℝ)) s
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at j
  have d := mean_separation thin hp layout cap
  have hd : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  have hv : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have n : 0 ≤ (Fintype.card (D × V) : ℝ) - Fintype.card V := by
    rw [Fintype.card_prod,Nat.cast_mul]; nlinarith
  have h := (pow_le_pow_left₀ n d 2).trans j
  have r := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (Fintype.card (D × V)) : (0:ℝ) ≤ _)
  have u : ((Fintype.card (D × V) : ℝ) - Fintype.card V)^2 ≤
      (Fintype.card (D × V) : ℝ)^2 * (θ*K) := by linarith only [r,h]
  rw [Fintype.card_prod,Nat.cast_mul] at u
  have hd' : 0 < (Fintype.card D : ℝ) := by linarith
  field_simp
  apply le_of_mul_le_mul_right _ (pow_pos hv 2)
  linarith only [u]

-- At each depth the chosen input may already contain the free lanes.
theorem repeat_barrier {D : Type} [Fintype D] [Nonempty D] (degree : 2 ≤ Fintype.card D)
    {κ : ℕ} {θ : ℝ} (hk : 0 < κ) (ht : 0 ≤ θ)
    (repeatable : ∀ l : ℕ, ∃ V : Type, ∃ (_ : Fintype V) (_ : Nonempty V) (_ : DecidableEq V),
      ∃ σ : D → Equiv.Perm V, Thin σ (κ^l) ∧
        ∃ H Z : Type, ∃ (_ : Fintype H) (_ : Fintype Z) (_ : DecidableEq Z),
          ∃ p ∈ laws H, ∃ layout : H → V → Z,
            (∀ h z, #{x | layout h x = z} ≤ κ^l) ∧ Back σ p layout (θ^l)) :
    1/(κ:ℝ) ≤ θ := by
  rw [div_le_iff₀ (by positivity)]
  by_contra! h
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg ht (Nat.cast_nonneg κ)) h
  obtain ⟨l,hl⟩ := (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).exists
  obtain ⟨V,fv,ne,dv,σ,thin,H,Z,fh,fz,dz,p,hp,layout,cap,b⟩ := repeatable l
  have r := obstruction thin hp layout cap b
  rw [Nat.cast_pow,← mul_pow] at r
  have d : 2 ≤ (Fintype.card D : ℝ) := by exact_mod_cast degree
  have half : 1/(Fintype.card D : ℝ) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show 1/2 ≤ 1-1/(Fintype.card D : ℝ) by linarith) 2
  linarith

theorem exponent_barrier {k ν : ℝ} (hn : 0 < ν)
    (h : 1/(2:ℝ)^k ≤ (2:ℝ)^(-2*ν)) : 1 ≤ k/(2*ν) := by
  rw [one_div,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

-- The child arc law may have arbitrary dependence on the history.
theorem from_quadratic {D V H Z A : Type} [Fintype D] [Fintype V] [Fintype H] [Fintype A]
    (σ : D → Equiv.Perm V) (p : H → ℝ) (map : H → V → Z) (hp : p ∈ laws H)
    (w : H → A → ℝ) (hw : ∀ h, w h ∈ laws A) (x y : H → A → Z) {θ : ℝ} (ht : 0 ≤ θ)
    (comparison : ∀ f : H → Z → V → ℝ,
      (∑ a : D × V, vectorGap (pull p map f (σ a.1 a.2)) (pull p map f a.2)) ≤
        Fintype.card (D × V) * θ * ∑ h, p h *
          ∑ i, w h i * vectorGap (f h (x h i)) (f h (y h i))) :
    Back σ p map θ := by
  intro f M bound
  apply (comparison f).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have avg {I : Type} [Fintype I] {a g : I → ℝ} (ha : a ∈ laws I) (hg : ∀ i, g i ≤ M) :
      (∑ i, a i*g i) ≤ M := by
    simpa only [← sum_mul,ha.2,one_mul] using
      sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hg i) (ha.1 i)
  exact avg hp fun h => avg (hw h) fun i => bound h _ _

theorem compose_energy {H : Type} [Fintype H] (p x y : H → ℝ) {a b z : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : 0 ≤ a) (first : z ≤ a * ∑ i, p i*x i)
    (next : ∀ i, x i ≤ b*y i) : z ≤ a*b * ∑ i, p i*y i := by
  rw [mul_assoc,mul_sum _ _ b]
  exact first.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (next i) (hp i)).trans_eq
      (mul_left_comm _ _ _)) ha)

theorem identity_history {D V : Type} [Fintype D] [Fintype V] (σ : D → Equiv.Perm V) :
    Back σ (fun _ : Unit => 1) (fun _ => id) 1 := by
  intro f M h
  simpa [pull,vectorGap] using sum_le_sum (s := univ) fun a : D × V => fun _ =>
    h () (σ a.1 a.2) a.2

end RhoFloor.Track103
