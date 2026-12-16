module
public import RhoFloor.Frontier.Track112Wires

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

variable {X Y : Type} {m t : ℕ}

-- Lift the quotient by freeing all product outputs. Zero translates the
-- resulting affine image to a linear one, and the units generate every word.
theorem joint_readout [AddCommGroup X] [Module Bit X] [Fintype X]
    (L : X →ₗ[Bit] Cube m) (G : Cube t →ₗ[Bit] Cube m) (b : Cube m) (g : X → Cube t)
    (U : X → Cube m) (out : ∀ x, U x = b+L x+G (g x))
    (zero : ∃ x, U x = 0) (units : ∀ i, ∃ x, U x = Pi.single i 1) :
    2^m ≤ #(univ.image U)*2^t := by
  obtain ⟨x₀,h₀⟩ := zero
  choose x hx using units
  let F := L.coprod G
  have unit (i) : F (x i-x₀,g (x i)-g x₀) = Pi.single i 1 := by
    rw [← hx]
    change L (x i-x₀)+G (g (x i)-g x₀) = _
    rw [map_sub,map_sub,out]
    rw [out] at h₀
    calc
      _ = b+L (x i)+G (g (x i)) - (b+L x₀+G (g x₀)) := by abel
      _ = _ := by rw [h₀,sub_zero]
  have onto : Function.Surjective F := by
    intro y
    refine ⟨∑ i, y i • (x i-x₀,g (x i)-g x₀),?_⟩
    rw [map_sum]
    simp_rw [map_smul,unit]
    ext j
    simp [Pi.single_apply]
  let read := fun p : Cube m × Cube t => p.1 + G p.2
  have cover : (univ : Finset (Cube m)) ⊆ (univ.image U ×ˢ univ).image read := by
    intro y _
    obtain ⟨⟨u,v⟩,e⟩ := onto (y-b)
    change L u + G v = y-b at e
    refine mem_image.mpr ⟨(U u,v-g u),mem_product.mpr ⟨mem_image_of_mem _ (mem_univ u),mem_univ _⟩,?_⟩
    change U u + G (v-g u) = y
    rw [out,map_sub]
    calc
      _ = b+(L u+G v) := by abel
      _ = _ := by rw [e]; abel
  simpa [Cube,Bit] using (card_le_card cover).trans card_image_le

theorem fiber_average [Fintype X] [Fintype Y] (U : X → Y) (η : ℝ)
    (pos : 0 < η) (pop : 0 < Fintype.card X) :
    let K := #(univ.image U)
    (#{y ∈ univ.image U | (Fintype.card X : ℝ) < η*K*#{x | U x = y}} : ℝ) ≤ η*K := by
  intro K
  let bad := (univ.image U).filter fun y => (Fintype.card X : ℝ) < η*K*#{x | U x = y}
  have total : ∑ y, (#{x | U x = y} : ℝ) = Fintype.card X := by
    exact_mod_cast (show ∑ y, #{x | U x = y} = Fintype.card X from by
      simpa using sum_fiberwise univ U (fun _ : X => (1:ℕ)))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card X by positivity)
  change (#bad:ℝ)*_ ≤ _
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (sum_le_sum (fun y hy => (mem_filter.mp hy).2.le))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ bad)
    (fun _ _ _ => by positivity)).trans total.le) (by positivity)

theorem degree_density [AddCommGroup X] [Fintype X] (e : ℕ)
    (f : X → Bit) (deg : Degree e f) (positive : ∃ x, f x ≠ 0) :
    Fintype.card X ≤ 2^e * #{x | f x ≠ 0} := by
  induction e generalizing f with
  | zero =>
    obtain ⟨x,h⟩ := positive
    have all (y) : f y ≠ 0 := ((degree_base _).mp deg y x).symm ▸ h
    simp [all]
  | succ e ih =>
    by_cases full : ∀ x, f x ≠ 0
    · rw [filter_true_of_mem (fun x _ => full x),card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    push Not at full
    obtain ⟨y,hy⟩ := full
    obtain ⟨x,hx⟩ := positive
    let v := x-y
    have dh : derivBit f v y ≠ 0 := by simp [derivBit,v,hy,hx]
    have low := ih _ ((degree_step _ _).mp deg v) ⟨y,dh⟩
    let S := univ.filter fun z => f z ≠ 0
    have sub : (univ.filter fun z => derivBit f v z ≠ 0) ⊆ S ∪ S.image (fun z => z-v) := by
      intro z hz
      by_cases h : f z = 0
      · have hd : f (z+v) ≠ 0 := by simpa [derivBit,h] using (mem_filter.mp hz).2
        exact mem_union_right _ (mem_image.mpr ⟨z+v,mem_filter.mpr ⟨mem_univ _,hd⟩,by simp⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [pow_succ,mul_assoc,two_mul]
    exact low.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _))))

theorem fiber_degree [AddCommGroup X] [Fintype X] [Nonempty X] (e : ℕ) (f : X → Bit)
    (deg : Degree e f) (positive : ∃ x, f x ≠ 0)
    (K η F count total : ℝ) (size : 0 < total) (slack : 0 ≤ F)
    (weight : 0 ≤ η*K) (few : η*K*count ≤ total)
    (density : (#{x | f x ≠ 0} : ℝ)*total ≤ F*count*Fintype.card X) :
    K*η ≤ F*2^e := by
  have lo : (Fintype.card X : ℝ) ≤ 2^e * (#{x | f x ≠ 0} : ℝ) := by
    exact_mod_cast degree_density e f deg positive
  apply le_of_mul_le_mul_right _ (show 0 < total * (Fintype.card X : ℝ) by positivity)
  calc
    _ ≤ K*η*(total*(2^e * (#{x | f x ≠ 0} : ℝ))) := by rw [mul_comm K]; gcongr
    _ = η*K*2^e*((#{x | f x ≠ 0} : ℝ)*total) := by ring
    _ ≤ η*K*2^e*(F*count*Fintype.card X) := by gcongr
    _ = F*2^e*(η*K*count*Fintype.card X) := by ring
    _ ≤ _ := by gcongr

theorem cyclic_density [AddCommGroup X] [Module Bit X] [Fintype X]
    [AddCommGroup Y] [Module Bit Y]
    (π : X →ₗ[Bit] Y) (A B Z : X →ₗ[Bit] Cube t) (a b : Cube t) :
    let good := univ.filter fun x => ∀ i, Z x i + a i*b i = (A x i+a i)*(B x i+b i)
    #(univ.image π) ≤ #(good.image π)*2^(2*t) := by
  intro good
  let key := fun x : X => (A x,fun i => Z x i - a i*B x i)
  let rep := fun z : Cube t × Cube t => if h : ∃ x, key x = z then h.choose else 0
  have same (x : X) : key (rep (key x)) = key x := by
    have h : ∃ y, key y = key x := ⟨x,rfl⟩
    simp only [rep,dite_eq_left h,h.choose_spec]
  let shift := fun p : Y × (Cube t × Cube t) => p.1 + π (rep p.2)
  have sub : univ.image π ⊆ (good.image π ×ˢ univ).image shift := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    let y := rep (key x)
    have h : x-y ∈ good := by
      refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
      have e : A y = A x := congrArg Prod.fst (same x)
      have h : Z y i - a i*B y i = Z x i - a i*B x i :=
        congrFun (congrArg Prod.snd (same x)) i
      simp only [map_sub,Pi.sub_apply,e,sub_self,zero_add]
      linear_combination -h
    exact mem_image.mpr ⟨(π (x-y),key x),mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩,
      by simp [shift,y]⟩
  have h := (card_le_card sub).trans card_image_le
  simpa [Cube,Bit,two_mul,pow_add] using h

theorem cost_branches (u t e : ℕ) (rank : u ≤ 2*t) (raw : e ≤ u)
    (products : e ≤ t+1) :
    755*(e-1) ≤ min (2000*u) (2287*t-766*u) ∧
    755*t ≤ 2287*t-766*u ∧ (755*t ≤ min (2000*u) (2287*t-766*u) ↔ 755*t ≤ 2000*u) := by
  omega

theorem cost_counterexample : min (2000*0) (2287*1-766*0 : ℕ) < 755*1 := by decide

theorem walk_boundary (degrees l q N D : ℕ) (step : q ≤ D*N)
    (low : (2:ℕ)^(51*l) ≤ 2^(100*degrees)*2^(49*q)) :
    51*l ≤ 100*degrees+49*(D*N) := by
  rw [← pow_add] at low
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp low
  omega

theorem shrink_step {I : Type} [Fintype I] (cnt est : I → ℝ)
    (i : I) (least : ∀ j, est i ≤ est j) (F : ℝ)
    (bounds : ∀ j, cnt j ≤ est j ∧ est j ≤ F*cnt j) :
    Fintype.card I * cnt i ≤ F*∑ j, cnt j := by
  rw [← nsmul_eq_mul,← card_univ,← sum_const, mul_sum]
  exact sum_le_sum fun j _ => (bounds i).1.trans ((least j).trans (bounds j).2)

end RhoFloor.Track112
