module
public import RhoFloor.Frontier.Track112Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

def maskBits (d m : ℕ) := m^2+2*m*(d+1)+d+1

theorem affine_masks (d m : ℕ) :
    2*(∑ i ∈ range m, (d+1+i))+d+1+m = maskBits d m := by
  induction m with
  | zero => simp [maskBits]
  | succ m ih =>
    rw [sum_range_succ]
    unfold maskBits at *
    nlinarith

theorem truth_expansion (f : Bit → Bit → Bit) :
    ∃ a b c e, ∀ x y, f x y = a + b*x + c*y + e*x*y := by
  refine ⟨f 0 0,f 1 0-f 0 0,f 0 1-f 0 0,f 1 1-f 1 0-f 0 1+f 0 0,?_⟩
  have binary : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  intro x y
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;> ring

theorem exceptional_blocks {J : Type} [Fintype J] (t : J → ℕ) (c β q : ℝ)
    (b : 0 < β) (pos : 0 < q) (total : (∑ j, (t j:ℝ)) ≤ c*Fintype.card J*q) :
    (#{j | β*q < (t j:ℝ)} : ℝ) ≤ c/β*Fintype.card J := by
  apply le_of_mul_le_mul_right _ (mul_pos b pos)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (sum_le_sum (fun i hi => (mem_filter.mp hi).2.le))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => (t j:ℝ))
    (subset_univ (univ.filter fun j => β*q < (t j:ℝ))) (fun _ _ _ => by positivity)
  exact h.trans (total.trans (by field_simp; exact le_rfl))

theorem mask_mass (orders P Q B E : ℕ) (c β : ℝ) (gap : c < β) (pos : 0 < β)
    (light : (E:ℝ) ≤ c/β*P) (cheap : B ≤ Q) (few : E ≤ P)
    (room : (orders:ℝ)+P < (1-c/β)*P*(Q-B : ℝ)) :
    orders+P+(P-E)*B+E*Q < P*Q := by
  have h := mul_le_mul_of_nonneg_right light (sub_nonneg.mpr (show (B:ℝ) ≤ Q by exact_mod_cast cheap))
  have strict : 0 < 1-c/β := sub_pos.mpr ((div_lt_one pos).mpr gap)
  have h' : (orders:ℝ)+P+((P:ℝ)-E)*B+E*(Q:ℝ) < P*(Q:ℝ) := by linarith
  exact_mod_cast (by simpa only [Nat.cast_sub few] using h' :
    (orders:ℝ)+P+((P-E:ℕ):ℝ)*B+E*(Q:ℝ) < P*(Q:ℝ))

theorem approximation_mass (orders P Q E R L : ℕ)
    (bad : 2*E ≤ P) (degree : 16*R ≤ Q) (ball : 2*L ≤ Q)
    (room : 32*(orders+P) < 7*(P*Q)) :
    32*((P-E)*(R+L)+E*Q) ≤ 25*(P*Q) ∧ orders+P+(P-E)*(R+L)+E*Q < P*Q := by
  have h := Nat.mul_le_mul_right (P-E) (by omega : 16*(R+L) ≤ 9*Q)
  have e : P-E+E = P := by omega
  have small : 32*((P-E)*(R+L)+E*Q) ≤ 25*(P*Q) := by
    nlinarith [congrArg (· * Q) e,Nat.mul_le_mul_right Q bad]
  exact ⟨small,by omega⟩

theorem global_errors {J : Type} [Fintype J] (Q : ℕ) (err : J → ℕ) (big : 0 < Q)
    (good : 32*∑ j, err j ≤ Fintype.card J*Q) :
    2*#{j | Q < 16*err j} ≤ Fintype.card J := by
  let S := univ.filter fun j => Q < 16*err j
  have h : #S*Q ≤ 16*∑ j, err j := by
    rw [mul_sum]
    calc
      _ = ∑ _ ∈ S, Q := by simp
      _ ≤ ∑ j ∈ S, 16*err j := sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  apply Nat.le_of_mul_le_mul_right _ big
  change 2*#S*Q ≤ _
  nlinarith

theorem multiplicity {A E : Type} [Fintype A] [Fintype E] (ok : A → E → Prop) :
    (∑ e, #{a | ok a e}) = ∑ a, #{e | ok a e} := by
  simp only [card_filter]; rw [sum_comm]

theorem local_counts {A E X : Type} [Fintype A] [Fintype E] (rows : Finset X)
    (target : X → Bit) (eval : A → X → Bit) (error : E → X → Bit) :
    (∑ e, #{a | ∀ x ∈ rows, eval a x = target x - error e x}) =
    ∑ a, #{e | ∀ x ∈ rows, eval a x + error e x = target x} := by
  simp only [eq_sub_iff_add_eq]
  simp only [card_filter]; rw [sum_comm]

theorem free_errors {X : Type} (S : Finset X) (e u : ℕ) (ok : u ≤ e) :
    #{s ∈ S.powerset | #s + u ≤ e} = ∑ j ∈ range (e-u+1), (#S).choose j := by
  have h : S.powerset.filter (fun s => #s+u ≤ e) =
      (range (e-u+1)).biUnion (fun j => S.powersetCard j) := by
    ext s
    simp only [mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
    exact ⟨fun ⟨s,h⟩ => ⟨_,Nat.lt_succ_of_le (Nat.le_sub_of_add_le h),s,rfl⟩,
      fun ⟨j,h,sub,e⟩ => ⟨sub,by omega⟩⟩
  rw [h,card_biUnion]
  · simp
  intro i _ j _ ne
  exact disjoint_left.mpr fun s hi hj => ne ((mem_powersetCard.mp hi).2.symm.trans
    (mem_powersetCard.mp hj).2)

def smaller (μ : List Bool → ℕ) (x : List Bool) := decide (μ (x++[true]) < μ (x++[false]))

def descend (μ : List Bool → ℕ) : ℕ → List Bool
  | 0 => []
  | m+1 => let x := descend μ m; x ++ [smaller μ x]

theorem prefix_walk (μ : List Bool → ℕ) (M : ℕ)
    (split : ∀ x : List Bool, x.length < M → μ (x++[false])+μ (x++[true]) = μ x)
    (small : μ [] < 2^M) :
    (descend μ M).length = M ∧ μ (descend μ M) = 0 := by
  have h (i : ℕ) (le : i ≤ M) : (descend μ i).length = i ∧ μ (descend μ i)*2^i ≤ μ [] := by
    induction i with
    | zero => simp [descend]
    | succ i ih =>
      obtain ⟨len,b⟩ := ih (by omega)
      have e := split (descend μ i) (by omega)
      have down : 2*μ (descend μ i ++ [smaller μ (descend μ i)]) ≤ μ (descend μ i) := by
        unfold smaller
        by_cases e₁ : μ (descend μ i ++ [true]) < μ (descend μ i ++ [false]) <;> simp [e₁] <;> omega
      refine ⟨by simp [descend,len],?_⟩
      rw [descend,pow_succ]
      exact le_trans (by ring_nf; exact le_rfl : _ ≤ (2*μ (descend μ i ++
        [smaller μ (descend μ i)]))*2^i) ((Nat.mul_le_mul_right _ down).trans b)
  obtain ⟨len,le⟩ := h M le_rfl
  refine ⟨len,?_⟩
  by_contra! ne
  have := Nat.mul_le_mul_right (2^M) (show 1 ≤ μ (descend μ M) by omega)
  omega

theorem singleton {A : Type} [Fintype A] (M : ℕ) (generate : A → List Bool)
    (small : Fintype.card A < 2^M) (len : ∀ a, (generate a).length = M) :
    ∃ x : List Bool, x.length = M ∧ ∀ a, generate a ≠ x := by
  let μ := fun x : List Bool => #{a | (generate a).take x.length = x}
  have split (x : List Bool) (lt : x.length < M) : μ (x++[false])+μ (x++[true]) = μ x := by
    simp only [μ,card_filter,← sum_add_distrib,List.length_append,List.length_singleton]
    apply sum_congr rfl
    intro a _
    rw [List.take_add_one,List.getElem?_eq_getElem (by rw [len]; exact lt)]
    cases (generate a)[x.length]'(by rw [len]; exact lt) <;> by_cases e : (generate a).take x.length = x <;> simp [e]
  obtain ⟨l,h⟩ := prefix_walk μ M split (by simpa [μ] using small)
  refine ⟨_,l,fun a e => ?_⟩
  have he : 0 < μ (descend μ M) := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simp [e]⟩⟩
  omega

end RhoFloor.Track112
