module
public import RhoFloor.Frontier.Track108Pair

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

theorem many_clock (s g : ℝ) (many : s/2048 ≤ g) :
    s-(3*g/16)/48 = s-g/256 ∧ s-g/256 ≤ 524287*s/524288 := by
  constructor <;> linarith

theorem conditional_clock (s h j i : ℝ) (pos : 0 ≤ s) (few : h < s/1024)
    (high : s/512 ≤ j) :
    s-(j/4)/48 ≤ 524287*s/524288 ∧
    (3*s/2048 ≤ s-i → h+i ≤ s-s/2048) ∧
    (s-i < 3*s/2048 → s/2048 ≤ j-(s-i)) ∧
    s-s/16384 ≤ 524287*s/524288 := by
  refine ⟨by linarith,by intro; linarith,by intro; linarith,by linarith⟩

theorem class_charge (h q s : ℕ) (j : ℕ) (rows : q = h+j)
    (few : 1024*h < s) (low : 512*j < s) :
    (2:ℕ)^h*2^(2*q-h)*2^(2*q) = 2^(4*q) ∧ 1024*(4*q) ≤ 12*s := by
  rw [← pow_add,← pow_add,show h+(2*q-h)+2*q = 4*q by omega]
  exact ⟨rfl,by omega⟩

theorem low_clock (s : ℝ) (pos : 0 ≤ s) :
    79*s/80 + 12*s/1024 = (1-1/1280)*s ∧ (1-1/1280)*s ≤ 524287*s/524288 := by
  constructor <;> linarith

theorem pair_dispatch (s g h j : ℝ) (pos : 0 ≤ s) (rows : h = 2*g) :
    (if s/2048 ≤ g then s-g/256 else if s/512 ≤ j then s-j/192
      else 79*s/80 + 4*(h+j)) ≤ 524287*s/524288 := by
  split_ifs <;> linarith

theorem consistent_class {h q : ℕ} (H : Cube q →ₗ[Bit] Cube h)
    (onto : Function.Surjective H) (b : Cube h) :
    Nat.card {p : Cube q × Cube q // H (p.1+p.2) = b} = 2^(2*q-h) := by
  let F : (Cube q × Cube q) →ₗ[Bit] Cube h := H.coprod H
  have sur : Function.Surjective F := by
    intro u
    obtain ⟨x,hx⟩ := onto u
    exact ⟨(x,0),by simp [F,hx]⟩
  obtain ⟨x,hx⟩ := sur b
  obtain ⟨e⟩ := nonempty_fiber F x
  have r := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod] at r
  have dim (m : ℕ) : finrank Bit (Cube m) = m := by simp [Cube]
  rw [dim,dim] at r
  have eq : (fun p : Cube q × Cube q => H (p.1+p.2)) = F := by ext; simp [F]
  change Nat.card {p // (fun p : Cube q × Cube q => H (p.1+p.2)) p = b} = _
  rw [eq,← hx,← Nat.card_congr e,Module.natCard_eq_pow_finrank (K := Bit),
    show finrank Bit F.ker = 2*q-h by omega,Nat.card_eq_fintype_card]
  rfl

theorem layer_one {X : Type} [AddCommGroup X] (A B : X → Bit) (α β : Bit)
    (a : Degree 1 A) (b : Degree 1 B) :
    Degree 2 (fun x => A x*B x) ∧ Degree 1 (fun x => A x*B x+(A x+α)*(B x+β)) := by
  refine ⟨degree_product 1 1 A B a b,?_⟩
  simp_rw [delta_gate]
  exact degree_sum _ _ _ (degree_sum _ _ _ (degree_scale _ _ _ a)
    (degree_scale _ _ _ b)) (by rw [degree_step]; intro; rw [degree_base]; intros; rfl)

theorem layer_two (p q : ℝ) : min p (2*q) ≤ 2*(p+q)/3 := by
  rw [min_le_iff]
  by_cases h : p ≤ 2*q
  · left; linarith
  right; linarith

theorem layer_three (p q : ℝ) : min (p+2*q/3) (4*q) ≤ 12*(p+q)/13 := by
  rw [min_le_iff]
  by_cases h : 3*p ≤ 10*q
  · left; linarith
  right; linarith

def gamma : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) (2/3) (fun _ prev => 4/(5-prev))

theorem gamma_next (n : ℕ) : gamma (n+1) = 4/(5-gamma n) := rfl

theorem depth_step (n : ℕ) (p q : ℝ) :
    0 ≤ gamma n ∧ gamma n < 1 ∧ min (p+gamma n*q) (4*q) ≤ gamma (n+1)*(p+q) := by
  have bounds (k : ℕ) : 0 ≤ gamma k ∧ gamma k < 1 := by
    induction k with
    | zero => norm_num [gamma]
    | succ k ih =>
      rw [gamma_next]
      exact ⟨div_nonneg (by norm_num) (by linarith [ih.2]),
        (div_lt_iff₀ (by linarith [ih.2])).mpr (by linarith [ih.2])⟩
  obtain ⟨a,b⟩ := bounds n
  refine ⟨a,b,?_⟩
  rw [gamma_next,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 5-gamma n)]
  rcases le_total (p+gamma n*q) (4*q) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr b.le)]
  rw [min_eq_right h]
  nlinarith

end
end RhoFloor.Track108
