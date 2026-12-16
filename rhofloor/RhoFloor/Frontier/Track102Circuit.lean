module
public import RhoFloor.Frontier.Track102Price

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Finset Filter

variable {V : Type} [AddCommGroup V] [Module Bit V]

def operand (L : ℕ → Dual Bit V) (b : ℕ → Bit) (w : ℕ → ℕ → Bit) (g : ℕ → V → Bit)
    (row i : ℕ) (x : V) := L row x + b row + ∑ j ∈ range i, w row j * g j x

def Circuit (s : ℕ) (f : V → Bit) :=
  ∃ L b w g,
    let h := operand L b w g
    (∀ i < s, ∀ x, g i x = h (2*i) i x * h (2*i+1) i x) ∧ f = h (2*s) s

theorem affine_operands (L : ℕ → Dual Bit V) (b : ℕ → Bit) (w : ℕ → ℕ → Bit)
    (g : ℕ → V → Bit) (row i : ℕ) (x : V) (U : Submodule Bit V)
    (prev : ∀ j < i, OnFlat x U (g j)) : OnFlat x U (operand L b w g row i) := by
  have general (j : ℕ) : ∃ (M : Dual Bit V) (c : Bit),
      j < i → ∀ u ∈ U, g j (x+u) = M u+c := by
    by_cases e : j < i
    · obtain ⟨M,c,h⟩ := prev j e
      exact ⟨M,c,fun _ => h⟩
    exact ⟨0,0,fun lt => (e lt).elim⟩
  choose M c h using general
  refine ⟨L row + ∑ j ∈ range i, w row j • M j,
    L row x + b row + ∑ j ∈ range i, w row j*c j,?_⟩
  intro u hu
  have sum : ∑ j ∈ range i, w row j * g j (x+u) =
      ∑ j ∈ range i, w row j * (M j u + c j) :=
    sum_congr rfl (fun j hj => by rw [h j (mem_range.mp hj) u hu])
  simp only [operand,sum,map_add,mul_add,sum_add_distrib,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem circuit_cuts {s : ℕ} (f : V → Bit) (realized : Circuit s f) : Costed s f := by
  obtain ⟨L,b,w,g,gate,out⟩ := realized
  intro m hm
  let h := operand L b w g
  let T := fun x : V => fun j : Fin (2*(s-m)) => h (2*m+j.val) m x
  let tail := fun row i (z : V) => ∑ j ∈ Ico m i, w row j * g j z
  have split (row i : ℕ) (hi : m ≤ i) (z : V) : h row i z = h row m z + tail row i z := by
    unfold h operand tail
    rw [add_assoc _ (∑ j ∈ range m, _),sum_range_add_sum_Ico _ hi]
  have factor : (tail (2*s) s).FactorsThrough T := by
    intro x y eq
    have same (i : ℕ) (lo : m ≤ i) (hi : i < s) : g i x = g i y := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        have row (j : ℕ) (jm : 2*m ≤ j) (js : j < 2*s) : h j i x = h j i y := by
          have e := congrFun eq (⟨j-2*m,by omega⟩ : Fin (2*(s-m)))
          change h (2*m+(j-2*m)) m x = h (2*m+(j-2*m)) m y at e
          rw [Nat.add_sub_of_le jm] at e
          rw [split j i lo,split j i lo,e]
          congr 1
          apply sum_congr rfl
          intro k hk
          obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
          rw [ih k h₂ h₁ (h₂.trans hi)]
        rw [gate i hi,gate i hi]
        exact congrArg₂ (· * ·) (row (2*i) (by omega) (by omega)) (row (2*i+1) (by omega) (by omega))
    apply sum_congr rfl
    intro i hi
    obtain ⟨a,c⟩ := mem_Ico.mp hi
    rw [same i a c]
  refine ⟨g,T,h (2*s) m,Function.extend T (tail (2*s) s) 0,?_,?_,?_⟩
  · intro i hi x U prev
    exact ⟨h (2*i) i,h (2*i+1) i,affine_operands _ _ _ _ _ _ _ _ prev,
      affine_operands _ _ _ _ _ _ _ _ prev,gate i (hi.trans_le hm)⟩
  · exact fun x U prev => ⟨affine_operands _ _ _ _ _ _ _ _ prev,fun _ => affine_operands _ _ _ _ _ _ _ _ prev⟩
  intro z
  rw [factor.extend_apply 0,out]
  exact split _ _ hm _

theorem circuit_lower (n r s : ℕ) (hr : r ≤ n) (hn : 0 < n)
    (f : Cube n → Bit) (build : Circuit s f) (star : Star r f) :
    n-r+(n+1)/2 ≤ s :=
  sharp_lower n r s hr hn f (circuit_cuts f build) star

def starRates (r : ℕ → ℕ) : Set ℝ :=
  {c | ∀ᶠ n in atTop, ∃ s : ℕ, ∃ f : Cube n → Bit, (s:ℝ) ≤ c*n ∧ Circuit s f ∧ Star (r n) f}

theorem sharp_infimum (r : ℕ → ℕ)
    (short : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (r n : ℝ) ≤ ε*n)
    (sampler : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∃ (s : ℕ) (pool bad : Finset ℕ) (f : ℕ → Cube n → Bit),
        (s:ℝ) ≤ (3/2+η)*n ∧ bad.card < pool.card ∧
        (∀ i ∈ pool, Circuit s (f i)) ∧ ∀ i ∈ pool, i ∉ bad → Star (r n) (f i)) :
    IsGLB (starRates r) (3/2) := by
  constructor
  · intro c hc
    by_contra! lt
    let ε := min (1/2) ((3/2-c)/2)
    have pos : 0 < ε := lt_min (by norm_num) (by linarith)
    obtain ⟨n,⟨s,f,bill,cost,star⟩,sub,hn⟩ :=
      (Filter.Eventually.and hc ((short ε pos).and (eventually_gt_atTop 0))).exists
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    have e := mul_le_mul_of_nonneg_right (min_le_left ((1:ℝ)/2) ((3/2-c)/2)) nn.le
    have d : r n ≤ n := by exact_mod_cast (show (r n:ℝ) ≤ n by unfold ε at sub; linarith)
    have lo := circuit_lower n (r n) s d hn f cost star
    have l : 3*(n:ℝ) ≤ 2*s + 2*r n := by exact_mod_cast (show 3*n ≤ 2*s+2*r n by omega)
    have lt' := mul_lt_mul_of_pos_right lt nn
    have upper := mul_le_mul_of_nonneg_right (min_le_right ((1:ℝ)/2) ((3/2-c)/2)) nn.le
    unfold ε at sub
    linarith
  intro c hc
  by_contra! gt
  let η := (c-3/2)/2
  have member : 3/2+η ∈ starRates r := by
    filter_upwards [sampler η (by unfold η; linarith)] with n h
    obtain ⟨s,pool,bad,f,bill,room,cost,star⟩ := h
    obtain ⟨i,hi,ok⟩ := Finset.exists_mem_notMem_of_card_lt_card room
    exact ⟨s,f i,bill,cost i hi,star i hi ok⟩
  have := hc member
  unfold η at this
  linarith

end RhoFloor.Track102
