module

public import RhoFloor.Frontier.Track58GrassmannianBorderDC

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The first index of a coordinate is the column. This agrees with the
permutation convention of the matrix permanent. -/
abbrev Entries (I : Type) := I × I → ℝ

def literal (x : Entries I) := (Matrix.of fun i j => x (j,i)).permanent

def corner (a : I) : Entries I := fun p =>
  if p.1 = a ∧ p.2 = a then 1 - (Fintype.card I : ℝ) else 1

def fiber (S : Finset (Perm I)) (i j : I) := S.filter fun σ => σ i = j

theorem factorial_step {n : ℕ} (h : 0 < n) : n.factorial = n * (n - 1).factorial := by
  cases n with
  | zero => omega
  | succ n => exact Nat.factorial_succ n

omit [Fintype I] in
/-- Count one more prescribed image by symmetry of the unused columns. -/
theorem extend_count (S : Finset (Perm I)) (T : Finset I) (i j : I)
    (hj : j ∈ T) (hs : ∀ σ ∈ S, σ i ∈ T)
    (hswap : ∀ x ∈ T, ∀ σ ∈ S, Equiv.swap x j * σ ∈ S)
    (hc : S.card = T.card.factorial) :
    (fiber S i j).card = (T.card - 1).factorial := by
  have h (x) (hx : x ∈ T) : (fiber S i x).card = (fiber S i j).card := by
    apply card_bij (fun σ _ => Equiv.swap x j * σ)
    · intro σ hσ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨hswap x hx σ h₁, by simp [Perm.mul_apply, h₂]⟩
    · exact fun _ _ _ _ he => mul_left_cancel he
    · intro τ hτ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hτ
      exact ⟨_,mem_filter.mpr ⟨hswap x hx τ h₁, by simp [Perm.mul_apply, h₂]⟩,
        by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
  have he : T.card * (fiber S i j).card = S.card := by
    calc
      _ = ∑ x ∈ T, (fiber S i x).card := by rw [sum_congr rfl h]; simp
      _ = _ := by simpa [fiber] using sum_fiberwise_of_maps_to hs (fun _ => (1 : ℕ))
  have ht := card_pos.mpr ⟨j,hj⟩
  rw [hc, factorial_step ht] at he
  exact Nat.eq_of_mul_eq_mul_left ht he

theorem count_one (i j : I) : (fiber univ i j).card = (Fintype.card I - 1).factorial := by
  simpa using extend_count univ univ i j (mem_univ _) (by simp) (by simp)
    (by simp [Fintype.card_perm])

theorem count_two {i j k l : I} (hi : k ≠ i) (hj : l ≠ j) :
    (fiber (fiber univ i j) k l).card = (Fintype.card I - 2).factorial := by
  have h := extend_count (fiber univ i j) (univ.erase j) k l (by simp [hj])
    (by
      intro σ hσ
      rw [← (mem_filter.mp hσ).2]
      simp [hi])
    (by
      intro x hx σ hσ
      simp only [fiber,mem_filter,mem_univ,true_and,Perm.mul_apply] at hσ ⊢
      rw [hσ,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hx).1.symm hj.symm])
    (by simp [count_one])
  simpa [Nat.sub_sub] using h

theorem count_three {i j k l a : I} (hi : k ≠ i) (hj : l ≠ j)
    (ha : a ≠ i) (hb : a ≠ j) (hc : a ≠ k) (hd : a ≠ l) :
    (fiber (fiber (fiber univ i j) k l) a a).card = (Fintype.card I - 3).factorial := by
  have ht : ((univ.erase j).erase l).card = Fintype.card I - 2 := by
    rw [card_erase_of_mem (by simp [hj])]; simp [Nat.sub_sub]
  have h := extend_count (fiber (fiber univ i j) k l) ((univ.erase j).erase l) a a
    (by simp [hb,hd])
    (by
      intro σ hσ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hσ
      rw [← (mem_filter.mp h₁).2, ← h₂]
      simp [ha,hc])
    (by
      intro x hx σ hσ
      simp only [mem_erase, mem_univ, and_true] at hx
      simp only [fiber,mem_filter,mem_univ,true_and,Perm.mul_apply] at hσ ⊢
      rw [hσ.1,hσ.2,Equiv.swap_apply_of_ne_of_ne hx.2.symm hb.symm,
        Equiv.swap_apply_of_ne_of_ne hx.1.symm hd.symm]
      exact ⟨rfl,rfl⟩)
    (by rw [ht,count_two hi hj])
  simpa only [ht,Nat.sub_sub] using h

theorem minor_sum (a : I) (S : Finset (Perm I)) (T : Finset I) :
    (∑ σ ∈ S, ∏ i ∈ T, corner a (i,σ i)) =
    (S.card : ℝ) - if a ∈ T then (Fintype.card I : ℝ) * (fiber S a a).card else 0 := by
  by_cases ha : a ∈ T
  · have he (σ : Perm I) : (∏ i ∈ T, corner a (i,σ i)) =
        1 - (Fintype.card I : ℝ) * (if σ a = a then 1 else 0) := by
      rw [prod_eq_single_of_mem a ha (by intros; simp_all [corner])]
      simp [corner]; split <;> simp
    simp only [he,ha,ite_true,sum_sub_distrib,← Finset.mul_sum,← sum_filter]
    simp [fiber]
  · have he (σ : Perm I) : (∏ i ∈ T, corner a (i,σ i)) = 1 :=
      prod_eq_one fun i hi => by simp [corner,show i ≠ a by rintro rfl; contradiction]
    simp [he,ha]

theorem literal_zero (a : I) : literal (corner a) = 0 := by
  have hp := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨a⟩)
  unfold literal Matrix.permanent
  simp only [Matrix.of_apply,minor_sum,mem_univ,ite_true,count_one,card_univ,Fintype.card_perm]
  rw [factorial_step hp,Nat.cast_mul,sub_self]

def gradA (a : I) (p : I × I) : ℝ :=
  if p.1 = a ∨ p.2 = a then (Fintype.card I - 1).factorial
  else -((Fintype.card I - 2).factorial : ℝ)

def hessA (a : I) (p q : I × I) : ℝ :=
  if q.1 = p.1 ∨ q.2 = p.2 then 0
  else if p.1 = a ∨ p.2 = a ∨ q.1 = a ∨ q.2 = a then (Fintype.card I - 2).factorial
  else -2 * ((Fintype.card I - 3).factorial : ℝ)

theorem grad_minor (a i j : I) (hn : 2 ≤ Fintype.card I) :
    (∑ σ ∈ fiber univ i j, ∏ k ∈ univ.erase i, corner a (k,σ k)) = gradA a (i,j) := by
  rw [minor_sum,count_one]
  simp only [gradA,mem_erase,mem_univ,and_true]
  by_cases h : a = i
  · simp [h]
  by_cases h' : a = j
  · have e : fiber (fiber univ i j) a a = ∅ := by
      ext σ
      simp only [fiber,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun ⟨u,v⟩ => h (σ.injective (v.trans (h'.trans u.symm)))
    rw [e]; simp [h']
  rw [ite_eq_left h,count_two h h',ite_eq_right (not_or.mpr ⟨Ne.symm h,Ne.symm h'⟩),
    factorial_step (by omega : 0 < Fintype.card I - 1), Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card I),Nat.cast_one,Nat.sub_sub]
  ring

theorem hess_minor (a i j k l : I) (hi : k ≠ i) :
    (∑ σ ∈ fiber (fiber univ i j) k l,
      ∏ u ∈ (univ.erase i).erase k, corner a (u,σ u)) = hessA a (i,j) (k,l) := by
  by_cases hj : l = j
  · have e : fiber (fiber univ i j) k l = ∅ := by
      ext σ
      simp only [fiber,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun ⟨u,v⟩ => hi (σ.injective (v.trans (hj.trans u.symm)))
    rw [e]; simp [hessA,hj]
  rw [minor_sum,count_two hi hj]
  simp only [hessA,hi,hj,or_self,ite_false,mem_erase,mem_univ,and_true]
  by_cases ha : a ≠ k ∧ a ≠ i
  · rw [ite_eq_left ha]
    by_cases hb : a ≠ j ∧ a ≠ l
    · have hn : 3 ≤ Fintype.card I := by
        have h := card_le_univ ({a,k,i} : Finset I)
        simpa [ha.1,ha.2,hi] using h
      rw [count_three hi hj ha.2 hb.1 ha.1 hb.2,
        ite_eq_right (by simp [ha.1.symm,ha.2.symm,hb.1.symm,hb.2.symm]),
        factorial_step (by omega : 0 < Fintype.card I - 2),Nat.cast_mul,
        Nat.cast_sub (by omega : 2 ≤ Fintype.card I),Nat.cast_ofNat,Nat.sub_sub]
      ring
    have e : fiber (fiber (fiber univ i j) k l) a a = ∅ := by
      ext σ
      simp only [fiber,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨⟨u,v⟩,w⟩
      exact hb ⟨fun h => ha.2 (σ.injective (w.trans (h.trans u.symm))),
        fun h => ha.1 (σ.injective (w.trans (h.trans v.symm)))⟩
    rw [e,card_empty,Nat.cast_zero,mul_zero,sub_zero,ite_eq_left (by tauto)]
  rw [ite_eq_right ha,sub_zero,ite_eq_left (by tauto)]

def permMinor (S : Finset (Perm I)) (T : Finset I) (x : Entries I) : ℝ :=
  ∑ σ ∈ S, ∏ i ∈ T, x (i,σ i)

theorem minor_deriv (S : Finset (Perm I)) (T : Finset I) (x v : Entries I) :
    HasDerivAt (fun t : ℝ => permMinor S T (x + t • v))
      (∑ i ∈ T, ∑ j, permMinor (fiber S i j) (T.erase i) x * v (i,j)) 0 := by
  have h (σ : Perm I) (i : I) : HasDerivAt
      (fun t : ℝ => (x + t • v) (i,σ i)) (v (i,σ i)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v (i,σ i))).const_add (x (i,σ i)))
  have hh := HasDerivAt.fun_sum (u := S) (fun σ _ =>
    HasDerivAt.fun_finsetProd (u := T) (fun i _ => h σ i))
  simp only [zero_smul,add_zero,smul_eq_mul] at hh
  convert hh using 1
  · rfl
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  rw [← sum_fiberwise S (fun σ => σ i)]
  apply sum_congr rfl
  intro j _
  rw [permMinor,Finset.sum_mul]
  exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]

def differential (a : I) : Entries I →ₗ[ℝ] ℝ where
  toFun v := ∑ p, gradA a p * v p
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

def second (a : I) (u v : Entries I) := ∑ p, (∑ q, hessA a p q * v q) * u p

theorem literal_deriv (a : I) (hn : 2 ≤ Fintype.card I) (v : Entries I) :
    HasDerivAt (fun t : ℝ => literal (corner a + t • v)) (differential a v) 0 := by
  have h := minor_deriv univ univ (corner a) v
  have he (i j : I) : permMinor (fiber univ i j) (univ.erase i) (corner a) =
      gradA a (i,j) := grad_minor a i j hn
  simp only [he] at h
  simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type]
  exact h

theorem literal_second (a : I) (u v : Entries I) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => literal (corner a + t • v + s • u)) 0)
      (second a u v) 0 := by
  have h (p : I × I) : HasDerivAt (fun t : ℝ =>
      permMinor (fiber univ p.1 p.2) (univ.erase p.1) (corner a + t • v) * u p)
      ((∑ q, hessA a p q * v q) * u p) 0 := by
    apply HasDerivAt.mul_const
    convert minor_deriv (fiber univ p.1 p.2) (univ.erase p.1) (corner a) v using 1
    rw [Fintype.sum_prod_type,← sum_erase_add _ _ (mem_univ p.1)]
    simp only [show ∀ l, hessA a p (p.1,l) = 0 from fun _ => by simp [hessA],
      zero_mul,sum_const_zero,add_zero]
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro l _
    rw [permMinor,hess_minor a _ _ _ _ (mem_erase.mp hk).1]
  have he (t : ℝ) : deriv (fun s : ℝ => literal (corner a + t • v + s • u)) 0 =
      ∑ p : I × I, permMinor (fiber univ p.1 p.2) (univ.erase p.1) (corner a + t • v) * u p := by
    rw [Fintype.sum_prod_type]
    exact (minor_deriv univ univ (corner a + t • v) u).deriv
  simp_rw [he]
  exact HasDerivAt.fun_sum (u := univ) fun p _ => h p

theorem differential_corner (a : I) :
    differential a (Pi.single (a,a) 1) = ((Fintype.card I - 1).factorial : ℝ) := by
  simp only [differential,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_eq_single (a,a) (by intro p hp; simp [hp])]
  simp [gradA]

theorem literal_smooth (a : I) (hn : 2 ≤ Fintype.card I) : SmoothZero literal (corner a) := by
  refine ⟨literal_zero a,Pi.single (a,a) 1,_,?_,literal_deriv a hn _⟩
  rw [differential_corner]
  positivity

end
end RhoFloor.Track61
