module

public import RhoFloor.Frontier.Track94Charts

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

variable {m b : ℕ}

def labelGraph (f : Cube m → Cube b) : Equiv.Perm (Cube m × Cube b) where
  toFun x := (x.1,x.2+f x.1)
  invFun x := (x.1,x.2+f x.1)
  left_inv x := by simp [add_assoc]
  right_inv x := by simp [add_assoc]

theorem graph_recovery (f : Cube m → Cube b) (x : Cube m × Cube b) :
    x.2 = (labelGraph f x).2 + f x.1 := by
  change x.2 = x.2 + f x.1 + f x.1
  simp [add_assoc]

theorem graph_rank {J : Type} [Fintype J] (f : Cube m → Cube b)
    (A : Cube b → Equiv.Perm (Cube m)) (labels : J ↪ Cube b) (ball : Finset (Cube m)) :
    (univ.image (fun t : J × ball => (labelGraph f).symm
      ((A (labels t.1)).symm t.2,labels t.1))).card = Fintype.card J * ball.card := by
  rw [card_image_of_injective,card_univ,Fintype.card_prod,Fintype.card_coe]
  rintro ⟨j,u⟩ ⟨k,v⟩ h
  have eq := (labelGraph f).symm.injective h
  have e : j = k := labels.injective (congrArg Prod.snd eq)
  subst k
  exact Prod.ext rfl (Subtype.ext ((A _).symm.injective (congrArg Prod.fst eq)))

theorem chart_population {q t H S M w N r d : ℕ} (hs : S = 2*q*t) (hh : H = q*t)
    (width : N = M+b) (grade : r = w+b*d) :
    S = 2*H ∧ 2^(r+1)*2^(N-w) ≥ 2*2^b*2^M*2^(b*d) := by
  constructor
  · rw [hs,hh,mul_assoc]
  rw [← pow_add,show (2:ℕ)*2^b = 2^(b+1) by rw [pow_succ,mul_comm],← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {I Ω : Type} [Fintype I] [Fintype Ω]

/-- Pairwise uncorrelated chart hits suffice, even with unequal fiber sizes. -/
theorem chart_miss (law : Ω → ℚ) (pos : ∀ x, 0 ≤ law x) (X : Ω → I → ℚ)
    (p : I → ℚ) (miss : Finset Ω) (zero : ∀ x ∈ miss, ∀ i, X x i = 0)
    (pair : ∀ i j, (∑ x, law x * ((X x i-p i)*(X x j-p j))) ≤
      if i = j then p i else 0) (mean : 0 < ∑ i, p i) :
    ∑ x ∈ miss, law x ≤ 1 / (∑ i, p i) := by
  let μ := ∑ i, p i
  let Z (x) := ∑ i, (X x i-p i)
  have var : ∑ x, law x*(Z x)^2 ≤ μ := by
    simp only [Z,sq,sum_mul,mul_sum]
    rw [sum_comm]
    unfold μ
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun j _ => pair j i)
  have le := (sum_le_sum_of_subset_of_nonneg (subset_univ miss)
    (f := fun x => law x*(Z x)^2) (fun x _ _ => mul_nonneg (pos x) (sq_nonneg _))).trans var
  have eq (x) (hx : x ∈ miss) : law x * (Z x)^2 = law x * μ^2 := by simp [Z,zero x hx,μ]
  rw [sum_congr rfl eq,← sum_mul,sq,← mul_assoc] at le
  exact (le_div_iff₀ mean).mpr (le_of_mul_le_mul_right (by rw [one_mul]; exact le) mean)

theorem independent_charts {q N : ℕ} {miss good bad : ℚ}
    (inv : 1/4 ≤ good) (fail : miss ≤ 1/20) (hq : 16*N^2 ≤ q)
    (joint : bad ≤ (1-(good-miss))^q) (prob : good-miss ≤ 1) :
    bad ≤ (1/2)^ (5*N^2) := by
  apply joint.trans
  apply (pow_le_pow_left₀ (by linarith) (show 1-(good-miss) ≤ (4/5:ℚ) by linarith) _).trans
  apply (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq).trans
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem global_rate {N r w b d k T e c ρ : ℚ}
    (degree : r = w+b*d) (price : k = N-r-2) (clean : 2*N+k-r-2 ≤ T)
    (ball : w ≤ ρ*N+e) (label : b*d ≤ c) :
    3*N-2*r-4 ≤ T ∧ (3-2*ρ)*N-2*(e+c)-4 ≤ T := by
  constructor <;> linarith

private theorem balanced_sum {D E : Type} [AddCommGroup D] [AddCommGroup E]
    [Fintype D] [Fintype E] (F : D → E) (add : ∀ a b, F (a+b) = F a+F b)
    (onto : Function.Surjective F) (g : E → ℚ) :
    (∑ d, g (F d)) / Fintype.card D = (∑ e, g e) / Fintype.card E := by
  have shift (e : E) : ∑ d, g (e + F d) = ∑ d, g (F d) := by
    obtain ⟨c,rfl⟩ := onto e
    simpa only [Equiv.coe_addLeft,add] using Equiv.sum_comp (Equiv.addLeft c) (fun d => g (F d))
  have h := sum_congr (s₁ := univ) rfl (fun e _ => shift e)
  rw [sum_comm] at h
  simp_rw [show ∀ d, ∑ e, g (e+F d) = ∑ e, g e from
    fun d => Equiv.sum_comp (Equiv.addRight (F d)) g] at h
  rw [div_eq_div_iff (by positivity) (by positivity)]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using h.symm

/-- The two outputs have the product law before the invertibility check. -/
theorem affine_pairs [Fintype (Cube m →ₗ[B] Cube m)] (x y : Cube m) (diff : x ≠ y)
    (f g : Cube m → ℚ) :
    (∑ z : (Cube m →ₗ[B] Cube m) × Cube m, f (z.1 x+z.2) * g (z.1 y+z.2)) /
      Fintype.card ((Cube m →ₗ[B] Cube m) × Cube m) =
    ((∑ v, f v) / Fintype.card (Cube m)) * ((∑ v, g v) / Fintype.card (Cube m)) := by
  let F (z : (Cube m →ₗ[B] Cube m) × Cube m) := (z.1 x+z.2,z.1 y+z.2)
  have add (a b) : F (a+b) = F a + F b := by
    apply Prod.ext <;> simp [F,add_assoc,add_left_comm,add_comm]
  have onto : Function.Surjective F := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp diff
    rintro ⟨v,w⟩
    let L : Cube m →ₗ[B] Cube m := (LinearMap.proj i).smulRight (w-v)
    refine ⟨(L,v-L x),Prod.ext (by simp [F]) ?_⟩
    have e : L y - L x = w-v := by
      change y i • (w-v) - x i • (w-v) = w-v
      rw [← sub_smul]
      have u : y i - x i = 1 := (bit _).resolve_left (sub_ne_zero.mpr h.symm)
      rw [u,one_smul]
    change L y + (v - L x) = w
    rw [← sub_add_cancel (L y) (L x),e]
    abel
  have eq := balanced_sum F add onto (fun z => f z.1 * g z.2)
  rw [Fintype.card_prod (Cube m) (Cube m),Nat.cast_mul,Fintype.sum_prod_type'
    (fun a b => f a * g b)] at eq
  simp_rw [← mul_sum,← sum_mul] at eq
  rw [div_mul_div_comm]
  exact eq

theorem affine_hit [Fintype (Cube m →ₗ[B] Cube m)]
    (u : I → Cube m) (inj : Function.Injective u) (ball : Finset (Cube m))
    (size : 0 < Fintype.card I) (nonempty : ball.Nonempty) :
    let D := (Cube m →ₗ[B] Cube m) × Cube m
    let miss := univ.filter fun z : D => ∀ i, z.1 (u i) + z.2 ∉ ball
    (miss.card:ℚ) / Fintype.card D ≤
      1 / (Fintype.card I * ((ball.card:ℚ) / Fintype.card (Cube m))) := by
  intro D miss
  let N := (Fintype.card (Cube m) : ℚ)
  let p := (ball.card:ℚ) / N
  let hit (v : Cube m) : ℚ := if v ∈ ball then 1 else 0
  let g v := hit v - p
  have hn : 0 < N := by unfold N; positivity
  have total : ∑ v, hit v = (ball.card:ℚ) := by simp [hit]
  have zero : ∑ v, g v = 0 := by
    rw [show g = fun v => hit v-p from rfl,sum_sub_distrib,total,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hn.ne').symm
  have variance : (∑ v, g v * g v) / N ≤ p := by
    have sq (v) : g v * g v = hit v - 2*p*g v - p^2 := by
      unfold g hit
      split <;> ring
    simp only [sq,sum_sub_distrib,total,← mul_sum,zero,mul_zero,sub_zero,sum_const,card_univ,
      nsmul_eq_mul]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hn.le
  let X (z : D) (i : I) := hit (z.1 (u i)+z.2)
  have pair (i j : I) : (∑ z : D, (1:ℚ)/Fintype.card D * ((X z i-p)*(X z j-p))) ≤
      if i = j then p else 0 := by
    rw [← mul_sum,one_div,inv_mul_eq_div]
    split
    · next h =>
      subst j
      let F (z : D) := z.1 (u i)+z.2
      have add (a b) : F (a+b) = F a+F b := by
        change a.1 (u i)+b.1 (u i)+(a.2+b.2) = a.1 (u i)+a.2+(b.1 (u i)+b.2)
        abel
      have onto : Function.Surjective F := fun v => ⟨(0,v),by simp [F]⟩
      exact (balanced_sum F add onto (fun v => g v*g v)).le.trans variance
    next h =>
      exact (affine_pairs _ _ (inj.ne h) g g).le.trans (by rw [zero,zero_div,zero_mul])
  have hb := Finset.card_pos.mpr nonempty
  have valid : 0 < ∑ _i : I, p := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold p; positivity
  have bound := chart_miss (fun _ : D => (1:ℚ)/Fintype.card D) (fun _ => by positivity)
    X (fun _ => p) miss (fun z hz i => by simp [X,hit,(mem_filter.mp hz).2 i]) pair valid
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one_div,p,N] using bound

end RhoFloor.Track94
