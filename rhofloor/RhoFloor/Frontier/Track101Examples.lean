module
public import RhoFloor.Frontier.Track101Certificate
public import RhoFloor.Frontier.Track101Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Finset

-- Use the actual implications on finite inputs. In the tree example the two upper
-- nodes are heavy and the threshold-level nodes are light.
theorem irregular_tail :
    let f := fun (i : ℕ) (_ : Fin 2) => if i = 0 then (8:ℝ) else 9
    let X := ∑ i ∈ range 2, ∑ v with 8 < f i v, f i v
    X = 18 ∧ X*8 ≤ 8*8*2^2*8^1/2^2 ∧ X ≤ 8*8*2/2 := by
  intro f X
  have h := tree_exposure f (P := 8) (B := 2) (q := 2) (G := 8)
    (κ := 8) (r := 1/4) (C := 4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro i hi
      have hv : i = 0 ∨ i = 1 := by omega
      rcases hv with rfl|rfl <;> norm_num [f])
  have e : (4:ℝ)*(8*(1/4)/(8*(1/4)-1)) = 8 := by norm_num
  dsimp only at h
  rw [e] at h
  exact ⟨by norm_num [X,f,sum_range_succ],h⟩

theorem root_example :
    let f := fun (i : ℕ) (_ : Fin 2) => (1/2:ℝ)^i
    √(∑ x, (∑ i ∈ range 4, f i x)^2) ≤ √2/(1-1/2) ∧
    (∑ _x : Fin 2 with (8:ℝ) < 9, (9:ℝ)) ≤ 4*8*2/2 := by
  intro f
  constructor
  · apply ordinary_root f (by norm_num) (by norm_num) (by norm_num)
    intro i _
    simp only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm 2 i,pow_mul]
    norm_num
  · exact ordinary_exposure (fun _ : Fin 2 => 9) (K := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem endpoint_budget_example :
    (4:ℝ)*8 ≤ 16*2 ∧
    (∑ i : Fin 4, 2^((if i = 0 then 1 else 0)+1+2)) ≤ 2*(16:ℕ)^2 ∧
    (240:ℝ) ≤ (2^2+2)*160 ∧ (2+1)*(8:ℕ) ≤ 8+2*15 := by
  refine ⟨boundary_budget (p := 3) (u := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),?_,?_,?_⟩
  · exact (table_budget (n := 16) (w := 4) (r := 4) (by decide) (by decide)
      (fun i => if i = 0 then 1 else 0) (fun _ => 1) (fun _ => 2) (by decide)).2.2.1
  · exact lifted_sort (base := 8) (w := 8) (n := 64) (l := 12) (calls := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact bins_paid (fun i : Fin 2 => if i = 0 then 7 else 8) (fun _ => 2)
      (by decide) (by decide) (by norm_num [Fin.sum_univ_two])

theorem protected_example :
    (2:ℕ)^2 ≤ 1*2^2 ∧ 2 ≤ Nat.log 2 1+2 := by
  obtain ⟨U,V,h,_⟩ := rank_model
  exact protected_cut U V h

theorem actual_geometry :
    (2:ℝ)^2/3+2^2 ≤ ell (2/5)*(1-2/5)*((7/5)^2+(7/5)^2)+
      ell (2/5)*(2/5)*((2/5)^2+(2/5)^2)+(1-ell (2/5)*(2/5)*(1-2/5))*(1^2+1^2)+1^2+1^2 := by
  apply six_party (AU := 1) (BV := 1) (MN := 0) <;> norm_num

theorem layer_example :
    (∑ _i : Fin 2, (3:ℝ)^2) ≤ 1*(1+1)*8*2^2*(8*(1/4))^1 ∧
    (∑ i ∈ range 4, (8:ℝ)*(1/2)^i) ≤ 2*(8*(1/2)^0) := by
  constructor
  · exact node_load (L := 64) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1 (by norm_num) (fun _ : Fin 2 => 3) (by norm_num)
  · exact (descriptor_count (fun i => 8*(1/2)^i)
      (by intro i; rw [pow_succ]; linarith) (by intro i; positivity)
      4 1 4 (by norm_num) (by norm_num)).1

theorem ceiling_example :
    (18:ℝ)*√(logb 2 9)/2 ≤ 1*1*36*√(1*logb 2 36) ∧
    2*(16*(9:ℝ)+16*9) ≤ 16*(1+1)*2*36*(logb 2 36)^((1:ℝ)/2+1/4) := by
  constructor
  · exact entropy_ceiling (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · apply fourier_upper (t := 2) (C := 1) (L := 9) (M := 9) (n := 36) (τ := 1/4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h : 1 ≤ logb 2 9 := by
      rw [logb,le_div_iff₀ (log_pos (by norm_num)),one_mul]
      exact log_le_log (by norm_num) (by norm_num)
    exact le_trans (by norm_num : (9:ℝ) ≤ 1*9)
      (le_mul_of_one_le_right (by norm_num) (one_le_rpow h (by norm_num)))

theorem checked_example :
    ∃ decode : Unit → Record, Function.Injective decode ∧
      (∀ c, Valid 8 [4,4,1,3] [[true],[],[false]] [2,1,1] c → c ∈ Set.range decode) ∧
      (∑ x : Bool × (Fin 2 → Bool), (if x.1 then 1 else (0 : ZMod 2)) *
        ∏ i, if x.1 = x.2 i then 1 else 0) = 1 := by
  classical
  obtain ⟨dec,inj,h⟩ := certificate_model
  let t (b : Bool) : ZMod 2 := if b then 1 else 0
  let p (_ : Fin 2) (b x : Bool) : ZMod 2 := if b = x then 1 else 0
  have e := checked_contraction (I := Fin 2) (H := Bool) (P := fun _ => Bool)
    (Equiv.refl _) t p 8 (fun _ => [4,4,1,3]) (fun _ => [2,1,1])
    (fun _ => [[true],[],[false]]) dec inj (fun _ => h)
  obtain ⟨c,hc,_⟩ := unique_certificate 8 [4,4,1,3] [[true],[],[false]] [2,1,1]
  obtain ⟨a,rfl⟩ := h c hc
  cases a
  refine ⟨dec,inj,h,?_⟩
  exact e.symm.trans (by simp [hc,t,p])

end RhoFloor.Track101
