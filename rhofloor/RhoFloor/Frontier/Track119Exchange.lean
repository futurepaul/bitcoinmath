module
public import RhoFloor.Frontier.Track119Rates

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

open Submodule

theorem exchange {I V : Type} [AddCommGroup V] [Module Bit V]
    (cols : I → V) (first second : Set I) (ind : LinearIndepOn Bit cols second)
    (inside : cols '' second ⊆ span Bit (cols '' first)) (apart : Disjoint first second) :
    ∃ common ⊆ first, Disjoint common second ∧ LinearIndepOn Bit cols (common ∪ second) ∧
      span Bit (cols '' (common ∪ second)) = span Bit (cols '' first) := by
  obtain ⟨u,h,p,q,r⟩ := exists_linearIndepOn_extension ind (Set.subset_union_right (s := first))
  have e : (u ∩ first) ∪ second = u := by grind
  refine ⟨u ∩ first,Set.inter_subset_right,apart.mono_left Set.inter_subset_right,?_,?_⟩
  · rwa [e]
  rw [e]
  apply le_antisymm
  · apply span_le.mpr
    have s := Set.image_mono (f := cols) h
    rw [Set.image_union] at s
    exact s.trans (Set.union_subset subset_span inside)
  exact span_le.mpr ((Set.image_mono Set.subset_union_left).trans q)

theorem common_completion {V : Type} [AddCommGroup V] [Module Bit V]
    {X Y : Set V} (e : span Bit X = span Bit Y) (more : Set V) :
    span Bit (X ∪ more) = span Bit (Y ∪ more) := by rw [span_union,span_union,e]

def zeros {n : ℕ} (x : Cube n) := #{i | x i = 0}

theorem independent_zeros (n : ℕ) (y : ℝ) :
    ∑ x : Cube n, y^zeros x = (1+y)^n := by
  let w (x : Bit) := if x = 0 then y else 1
  have e (x : Cube n) : y^zeros x = ∏ i, w (x i) := by
    rw [zeros,← prod_const,prod_filter]
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => w x)]
  simp [sum_bits,w,add_comm]

theorem basis_weight {X K : Type} [Fintype X] [Fintype K] {n r : ℕ}
    (e : X ≃ (Cube n × Cube r) × K) (y : ℝ) :
    ∑ x, y^(zeros (e x).1.1+2*zeros (e x).1.2) =
      (Fintype.card K:ℝ)*(1+y)^n*(1+y^2)^r := by
  rw [Equiv.sum_comp e (fun p => y^(zeros p.1.1+2*zeros p.1.2)),Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [pow_add,pow_mul,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul,
    independent_zeros]
  ring

theorem coupled_weight {X K : Type} [Fintype X] [Fintype K] {n r : ℕ}
    (e g : X ≃ (Cube n × Cube r) × K) (z : X → ℕ)
    (cover : ∀ x, zeros (e x).1.1+2*zeros (e x).1.2+
      (zeros (g x).1.1+2*zeros (g x).1.2) ≤ 2*z x)
    (y : ℝ) (pos : 0 ≤ y) (le : y ≤ 1) :
    ∑ x, y^z x ≤ (Fintype.card K:ℝ)*(1+y)^n*(1+y^2)^r := by
  let a (x) := zeros (e x).1.1+2*zeros (e x).1.2
  let b (x) := zeros (g x).1.1+2*zeros (g x).1.2
  have h (x) : 2*y^z x ≤ y^a x+y^b x := by
    have p : (y^z x)^2 ≤ y^a x*y^b x := by
      rw [← pow_add,← pow_mul,mul_comm (z x)]
      exact pow_le_pow_of_le_one pos le (cover x)
    nlinarith [sq_nonneg (y^a x-y^b x),pow_nonneg pos (a x),pow_nonneg pos (b x)]
  have t := sum_le_sum (s := univ) (fun i _ => h i)
  unfold a b at t
  rw [← mul_sum,sum_add_distrib,basis_weight,basis_weight] at t
  linarith

theorem exchange_moment {K : Type} [Fintype K] {s n r : ℕ}
    (e g : Cube s ≃ (Cube n × Cube r) × K) (z : Cube s → ℕ)
    (cover : ∀ x, zeros (e x).1.1+2*zeros (e x).1.2+
      (zeros (g x).1.1+2*zeros (g x).1.2) ≤ 2*z x) :
    ∑ x, (2:ℝ)^(-A₀*sigma*z x) ≤
      (2:ℝ)^((s:ℝ)-(n+r)+(n*L₁+r*L₂)) := by
  let y := (2:ℝ)^(-A₀*sigma)
  have hy : 0 < y := by unfold y; positivity
  have y1 : y ≤ 1 := by linarith [show y < 507543/1000000 from exchange_powers.1]
  have h := coupled_weight e g z cover y hy.le y1
  have size : (2:ℝ)^s = 2^(n+r)*(Fintype.card K:ℝ) := by
    have a := Fintype.card_congr e
    simp only [Cube,Bit,Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin,← pow_add] at a
    exact_mod_cast a
  have eq : (Fintype.card K:ℝ) = (2:ℝ)^((s:ℝ)-(n+r)) := by
    rw [Real.rpow_sub (by norm_num),Real.rpow_natCast,← Nat.cast_add,Real.rpow_natCast,
      eq_div_iff (by positivity),mul_comm,size]
  simp_rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (-A₀*sigma)]
  apply h.trans
  rw [Real.rpow_add (by norm_num),← eq,Real.rpow_add (by norm_num),mul_comm _ L₁,mul_comm _ L₂,
    Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num),← mul_assoc]
  have a : 1+y ≤ (2:ℝ)^L₁ := exchange_powers.2.1.le
  have b : 1+y^2 ≤ (2:ℝ)^L₂ := exchange_powers.2.2.le
  gcongr

theorem rare_split (z c i j M : ℕ) (h : c+i+j ≤ z) (small : z < M) :
    (c+2*i < M) ∨ (M ≤ c+2*i ∧ c+2*j < M) := by omega

theorem rare_count {X : Type} [Fintype X] (z : X → ℕ) (M : ℕ)
    (y : ℝ) (pos : 0 < y) (le : y ≤ 1) :
    (#{x | z x < M}:ℝ)*y^M ≤ ∑ x, y^z x := by
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  exact sum_le_sum fun i _ => by
    split
    · rename_i h
      exact pow_le_pow_of_le_one pos.le le h.le
    positivity

theorem prefix_moment {X : Type} [DecidableEq X] (z f u size : X → ℕ)
    (l g a : ℕ) (P : Cube a → Finset X)
    (tree : ∀ i, MaskTree z f u size l (2^(l+g)) 0 0 0 (P i))
    (free : ∀ i, ∀ x ∈ P i, 2^u x ≤ size x) :
    ∑ i, ∑ x ∈ P i, (2:ℝ)^(sigma*z x) ≤ 2^((l:ℝ)+a+2777*g/4000) := by
  apply (sum_le_sum (s := univ) (fun i _ =>
    (common_fibers z f u size l g _ (tree i) (free i)).2.2)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Cube a) = 2^a by simp [Cube,Bit,ZMod.card],
    Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
  apply le_of_eq
  congr 1
  ring

def envelope (l f g q j r : ℝ) :=
  let G := (q-r)*L₁+r*L₂
  (A₀*(l+f+2777/4000*g)+min (q+j+G) (l+f-q+G))/(1+A₀)

theorem sharp_envelope (l f g q j r b : ℝ) (_hl : 0 ≤ l) (hf : 0 ≤ f)
    (hq : 0 ≤ q) (loss : j ≤ b) :
    envelope l f g q j r ≤ (1-ε₀)*(l+b)+ν₀*f-save₀*b-
      (A₀*(2777/4000)*(f-g)+(L₁-L₂)*r)/(1+A₀) := by
  unfold envelope A₀ L₁ L₂ save₀ ε₀ ν₀
  dsimp only
  rcases le_total (q+j) (l+f-q) with h|h
  · rw [min_eq_left (add_le_add_left h _)]
    ring_nf
    linarith
  rw [min_eq_right (add_le_add_left h _)]
  ring_nf
  linarith

theorem rounding_cost (x y : ℝ) (ord : y ≤ x) :
    let M := ⌈(x-y)/((1+A₀)*sigma)⌉₊
    max (x-sigma*M) (y+A₀*sigma*M) < (A₀*x+y)/(1+A₀)+1 := by
  let z := (x-y)/((1+A₀)*sigma)
  have p := Nat.le_ceil z
  have q := Nat.ceil_lt_add_one (show 0 ≤ z by unfold z A₀ sigma; exact div_nonneg (sub_nonneg.mpr ord) (by norm_num))
  change max (x-sigma*⌈z⌉₊) (y+A₀*sigma*⌈z⌉₊) < _
  unfold z A₀ sigma at *
  rw [max_lt_iff]
  ring_nf at *
  constructor <;> linarith

end
end RhoFloor.Track119
