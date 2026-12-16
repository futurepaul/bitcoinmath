module
public import RhoFloor.Frontier.Track119Rank

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

variable {n : ℕ}

def coord (i : Fin n) : Dual Bit (Cube n) where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_eval (i : Fin n) (x : Cube n) : coord i x = x i := rfl

def mask : Sym2 (Fin n) → Dual Bit (Cube n) := Sym2.lift
  ⟨fun i j => if i = j then coord i else coord i + coord j,
    fun i j => by by_cases h : i = j <;> simp [h,add_comm,eq_comm]⟩

def light (n : ℕ) := (univ : Finset (Sym2 (Fin n))).image mask

theorem hits (u v : Cube n) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ f ∈ light n, f u = 1 ∧ f v = 1 := by
  have pick (x : Cube n) (h : x ≠ 0) : ∃ i, x i = 1 := by
    by_contra! e
    exact h (funext fun i => (show ∀ b : Bit, b ≠ 1 → b = 0 by unfold Bit; decide) _ (e i))
  obtain ⟨i,hi⟩ := pick u hu
  obtain ⟨j,hj⟩ := pick v hv
  by_cases a : v i = 1
  · exact ⟨_,mem_image_of_mem mask (mem_univ s(i,i)),by simp [coord_eval,mask,hi,a]⟩
  by_cases b : u j = 1
  · exact ⟨_,mem_image_of_mem mask (mem_univ s(j,j)),by simp [coord_eval,mask,hj,b]⟩
  have ne : i ≠ j := by rintro rfl; contradiction
  have z : ∀ x : Bit, x ≠ 1 → x = 0 := by unfold Bit; decide
  exact ⟨_,mem_image_of_mem mask (mem_univ s(i,j)),by simp [coord_eval,mask,ne,z _ b,z _ a,hi,hj]⟩

theorem many_masks (n : ℕ) (h : 7 ≤ n) : (n+1).choose 2 < 2^(n-2) := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,show n+1-2 = n-2+1 by omega,pow_succ]
    have x := Nat.choose_two_right (n+1)
    have p : n+1 ≤ (n+1).choose 2 := by
      rw [x, Nat.add_sub_cancel]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      exact Nat.mul_le_mul_left _ (by omega)
    change n+1+(n+1).choose 2 < _
    omega

theorem outside_mask (u v : Cube n) (hu : u ≠ 0) (hv : v ≠ 0) (hn : 7 ≤ n) :
    ∃ f ∉ light n, f u = 1 ∧ f v = 1 := by
  let L : Dual Bit (Cube n) →ₗ[Bit] Bit × Bit :=
    (LinearMap.applyₗ (R := Bit) u).prod (LinearMap.applyₗ (R := Bit) v)
  have dim := L.finrank_range_add_finrank_ker
  have r : finrank Bit L.range ≤ 2 := L.range.finrank_le.trans (by simp [finrank_prod])
  rw [Subspace.dual_finrank_eq,show finrank Bit (Cube n) = n by simp [Cube]] at dim
  let _ := Fintype.ofInjective (fun f : Dual Bit (Cube n) => ⇑f) DFunLike.coe_injective
  have count : (light n).card < Fintype.card L.ker := by
    apply lt_of_le_of_lt card_image_le
    rw [card_univ,Sym2.card,Fintype.card_fin,Module.card_eq_pow_finrank (K := Bit) (V := L.ker),
      show Fintype.card Bit = 2 by simp [Bit,ZMod.card]]
    exact (many_masks n hn).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨w,_,a,b⟩ := hits u v hu hv
  have fits (k : L.ker) : (w+k.val) u = 1 ∧ (w+k.val) v = 1 := by
    have h : (k.val u,k.val v) = ((0:Bit),0) := k.property
    simp [a,b,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  by_contra! fail
  have into (k : L.ker) : w+k.val ∈ light n := by
    by_contra bad
    exact fail _ bad (fits k).1 (fits k).2
  apply count.not_ge
  rw [← card_univ]
  exact card_le_card_of_injOn (fun k : L.ker => w+k.val) (fun k _ => into k)
    (fun _ _ _ _ e => Subtype.ext (add_left_cancel e))

def character (f : Dual Bit (Cube n)) (x : Cube n) : ℚ := signBit (f x)
def coefficient (f : Dual Bit (Cube n)) (v : Cube n → ℚ) :=
  inner (character f) v / Fintype.card (Cube n)
def energy (v : Cube n → ℚ) := ∑ f ∈ light n, coefficient f v^2

theorem orthonormal (f g : Dual Bit (Cube n)) :
    coefficient f (character g) = if f = g then 1 else 0 := by
  have eq : f+g = 0 ↔ f = g := by
    have z : g+g = 0 := LinearMap.ext fun x => bit_cancel (g x)
    exact ⟨fun h => add_right_cancel (h.trans z.symm),by rintro rfl; exact z⟩
  have h := orthogonal (f+g)
  simp only [LinearMap.add_apply,sign_sum,eq] at h
  unfold coefficient inner character
  simp_rw [← Int.cast_mul,← Int.cast_sum,h]
  split <;> simp

theorem vanishing_lines (w : Dual Bit (Cube n)) (u : Cube n) (h : w u = 1)
    (s : Finset (Cube n)) (closed : ∀ x ∈ s, x+u ∈ s) :
    ∑ x ∈ s, character w x = 0 := by
  have e := sum_nbij' (s := s) (t := s) (fun x => x+u) (fun x => x+u)
    closed closed (fun x _ => by ext; simp [add_assoc,bit_cancel])
    (fun x _ => by ext; simp [add_assoc,bit_cancel])
    (f := fun x => -character w x) (g := character w)
    (fun x _ => by simp [character,map_add,h,sign_sum,show signBit 1 = -1 by decide])
  rw [sum_neg_distrib] at e
  linarith

theorem independent_square (f : Dual Bit (Cube n)) (v : Cube n → ℚ) :
    coefficient f v ^ 2 =
      (∑ x, ∑ y, (character f x*v x)*(character f y*v y))/(Fintype.card (Cube n):ℚ)^2 := by
  rw [coefficient,div_pow]
  simp only [inner,sq,← mul_sum,← sum_mul]

theorem rank_zero_escape (u v : Cube n) (hu : u ≠ 0) (hv : v ≠ 0) (hn : 7 ≤ n) :
    ∃ f g : Dual Bit (Cube n), f u = 1 ∧ f v = 1 ∧ g u = 1 ∧ g v = 1 ∧
      energy (character f) = 1 ∧ energy (character g) = 0 := by
  obtain ⟨f,p,a,b⟩ := hits u v hu hv
  obtain ⟨g,q,c,d⟩ := outside_mask u v hu hv hn
  exact ⟨f,g,a,b,c,d,by simp [energy,orthonormal,p],by simp [energy,orthonormal,q]⟩

def linearScore (v : Cube n → ℚ) := ∑ f ∈ light n, coefficient f v

theorem unary_escape (u v : Cube n) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ f : Dual Bit (Cube n), f u = 1 ∧ f v = 1 ∧
      linearScore (character f) = 1 ∧ linearScore (-character f) = -1 := by
  obtain ⟨f,p,a,b⟩ := hits u v hu hv
  have e : linearScore (character f) = 1 := by simp [linearScore,orthonormal,p]
  refine ⟨f,a,b,e,?_⟩
  rw [← e]
  simp [linearScore,coefficient,inner,sum_neg_distrib,neg_div]

theorem threshold_unaries {X C : Type} [Fintype X] (fail : C → Finset X) (K : ℕ) :
    K ≤ #{x | ∀ i, x ∉ fail i} ↔
    ∃ word : Finset X, K ≤ word.card ∧ ∀ i, Disjoint word (fail i) := by
  constructor
  · intro fit
    exact ⟨_,fit,fun i => disjoint_left.mpr fun _ hx => (mem_filter.mp hx).2 i⟩
  rintro ⟨w,p,h⟩
  exact p.trans (card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_univ _,fun i => disjoint_left.mp (h i) hx⟩)

theorem explicit_sizes :
    (8:ℕ).choose 2 = 28 ∧ 2^(7-2:ℕ) = (32:ℕ) ∧
    (9:ℕ).choose 2 = 36 ∧ 2^(8-2:ℕ) = (64:ℕ) := by decide

theorem error_threshold (q : ℚ) :
    (1/2 ≤ max |q| |q-1|) ∧ (1 ≤ max |q-1| |q+1|) := by
  simp only [abs_eq_max_neg]
  constructor <;> grind

end
end RhoFloor.Track119
