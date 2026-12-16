module
public import RhoFloor.Frontier.Track117Cone
public import RhoFloor.Frontier.Track113Boxes
public import RhoFloor.Frontier.Track113Paths

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset Filter Topology
open scoped Classical

variable {I J Y X : Type} [Fintype I] [Fintype J] [Fintype Y]

def inSpan (b : I → ℝ) (x : ℝ) := ∃ t, value b t = x

theorem positive_transition (b : I → ℝ) (x : J → ℝ) (pos : ∀ j, 0 < x j)
    (span : ∀ j, inSpan b (x j)) :
    ∃ d : Option I → ℝ, ∃ t : J → Option I → ℚ, (∀ i, 0 < d i) ∧
      (∀ i, inSpan b (d i)) ∧ (∀ j i, 0 < t j i) ∧
      ∀ j, ∑ i, (t j i : ℝ)*d i = x j := by
  choose v hv using span
  obtain ⟨r,q,h,a,c⟩ := positive_basis b v (by intro j; rw [hv]; exact pos j)
  let u := fun i => b i - (q i:ℝ)
  let d : Option I → ℝ := fun i => i.elim (1-r*∑ j, u j) u
  let t := fun j (i : Option I) => i.elim (shear r q (v j)).1 (shear r q (v j)).2
  refine ⟨d,t,?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact h
    exact a i
  · rintro (_|i)
    · refine ⟨(1+r*∑ i, q i,fun _ => -r),?_⟩
      simp only [value,d,Option.elim,u]
      push_cast
      rw [← mul_sum,sum_sub_distrib]; ring
    refine ⟨(-q i,fun j => if j = i then 1 else 0),?_⟩
    simp [value,d,u,apply_ite Rat.cast,ite_mul,sub_eq_neg_add]
  · rintro j (_|i)
    · exact (c j).1
    exact (c j).2.1 i
  intro j
  rw [Fintype.sum_option]
  exact (c j).2.2.trans (hv j)

def projectRat (q : I → ℚ) (t : ℚ × (I → ℚ)) := t.1 + ∑ i, t.2 i * q i

theorem simultaneous_projection (b : I → ℝ) (t : J → ℚ × (I → ℚ))
    (pos : ∀ j, 0 < value b (t j)) : ∃ q : I → ℚ, ∀ j, 0 < projectRat q (t j) := by
  choose f _ tend using fun i => below_rational (b i)
  have h : ∀ᶠ n in atTop, ∀ j, 0 < projectRat (fun i => f i n) (t j) := by
    rw [eventually_all]
    intro j
    have a : Tendsto (fun n => (projectRat (fun i => f i n) (t j) : ℝ)) atTop
        (𝓝 (value b (t j))) := by
      simp only [projectRat,value]; push_cast
      exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (tend i))
    filter_upwards [a.eventually (lt_mem_nhds (pos j))] with n hn
    exact_mod_cast hn
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨_,hn⟩

theorem terminal_exact (b : I → ℝ) (indep : Function.Injective (value b))
    (d : J → ℝ) (pos : ∀ j, 0 < d j) (span : ∀ j, inSpan b (d j)) :
    ∃ t : J → ℚ, (∀ j, 0 < t j) ∧ ∀ w : J → ℚ, ∀ z : ℚ,
      (∑ j, (w j:ℝ)*d j) = z → ∑ j, w j*t j = z := by
  choose v hv using span
  obtain ⟨q,h⟩ := simultaneous_projection b v (by intro j; rw [hv]; exact pos j)
  refine ⟨fun j => projectRat q (v j),h,fun w z eq => ?_⟩
  let c := (∑ j, w j*(v j).1, fun i => ∑ j, w j*(v j).2 i)
  have e : c = (z,fun _ => 0) := by
    apply indep
    simp only [value,c]; push_cast
    simp only [zero_mul,sum_const_zero,add_zero,sum_mul,mul_assoc]
    rw [sum_comm (s := (univ : Finset I)),← sum_add_distrib,← eq]
    exact sum_congr rfl fun j _ => by rw [← hv]; simp [value,mul_add,mul_sum]
  have a : ∑ j, w j * projectRat q (v j) = projectRat q c := by
    simp only [projectRat,c,mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [a,e]; simp [projectRat]

-- Each cons adds one rational transition matrix for each value of the selector.
inductive Chain (S Y : Type) [Fintype S] : List (Y → Bool) → (Y → S → ℚ) → Prop where
  | stop (t : S → ℚ) (pos : ∀ i, 0 < t i) : Chain S Y [] (fun _ => t)
  | step {tail : List (Y → Bool)} {cost : Y → S → ℚ} (sel : Y → Bool)
      (T : Bool → S → S → ℚ) (pos : ∀ c i j, 0 < T c i j) (next : Chain S Y tail cost) :
      Chain S Y (sel :: tail) (fun y i => ∑ j, T (sel y) i j * cost y j)

def suffixCost (l : List (ℝ × (Y → Bool))) (y : Y) : ℝ :=
  (l.map (fun p => p.1 ^ (p.2 y).toNat)).prod

theorem rational_chain (b : I → ℝ) (indep : Function.Injective (value b))
    (l : List (ℝ × (Y → Bool))) (pos : ∀ p ∈ l, 0 < p.1)
    (closed : ∀ p ∈ l, ∀ x, inSpan b x → inSpan b (x*p.1))
    (d : Option I → ℝ) (dp : ∀ i, 0 < d i) (span : ∀ i, inSpan b (d i)) :
    ∃ cost, Chain (Option I) Y (l.map Prod.snd) cost ∧
      ∀ w : Y → Option I → ℚ, ∀ z : ℚ,
      (∑ y, ∑ i, (w y i:ℝ)*d i*suffixCost l y) = z → ∑ y, ∑ i, w y i*cost y i = z := by
  induction l generalizing d with
  | nil =>
    obtain ⟨t,h,ok⟩ := terminal_exact b indep d dp span
    refine ⟨_,.stop t h,fun w z eq => ?_⟩
    simp only [suffixCost,List.map_nil,List.prod_nil,mul_one] at eq
    rw [sum_comm] at eq ⊢
    simp only [← sum_mul,← Rat.cast_sum] at eq ⊢
    exact ok (fun i => ∑ y, w y i) z eq
  | cons p l ih =>
    let val := fun u : Bool × Option I => d u.2 * p.1^u.1.toNat
    have pv := pos p (by simp)
    have cp := closed p (by simp)
    obtain ⟨a,T,ap,as',tp,te⟩ := positive_transition b val
      (fun u => mul_pos (dp _) (pow_pos pv _)) (by
        rintro ⟨_|_,i⟩
        · simpa [val] using span i
        simpa [val] using cp _ (span i))
    obtain ⟨cost,h,ok⟩ := ih (fun q e => pos q (by simp [e])) (fun q e => closed q (by simp [e])) a ap as'
    refine ⟨_,.step p.2 (fun c i => T (c,i)) (fun c i => tp (c,i)) h,fun w z eq => ?_⟩
    let w' := fun y j => ∑ i, w y i*T (p.2 y,i) j
    have lift : ∑ y, ∑ j, (w' y j:ℝ)*a j*suffixCost l y = z := by
      rw [← eq]
      apply sum_congr rfl
      intro y _
      simp only [w',Rat.cast_sum,Rat.cast_mul,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul]
      simp only [mul_assoc,← mul_sum,te,val,suffixCost,List.map_cons,List.prod_cons]
    rw [← ok w' z lift]
    apply sum_congr rfl
    intro y _
    simp only [w',sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]

theorem rational_simulation (b : I → ℝ) (indep : Function.Injective (value b))
    (l : List (ℝ × (Y → Bool))) (pos : ∀ p ∈ l, 0 < p.1)
    (closed : ∀ p ∈ l, ∀ x, inSpan b x → inSpan b (x*p.1))
    (enable : X → Y → Bool) (target : X → Bool)
    (realizes : ∀ x, ∑ y, (if enable x y then suffixCost l y else 0) = ((target x).toNat:ℝ)) :
    ∃ cost, Chain (Option I) Y (l.map Prod.snd) cost ∧
      ∀ x, ∑ y, (if enable x y then cost y none else 0) = ((target x).toNat:ℚ) := by
  have one : inSpan b 1 := ⟨(1,fun _ => 0),by simp [value]⟩
  obtain ⟨cost,h,ok⟩ := rational_chain b indep l pos closed (fun _ => 1) (fun _ => zero_lt_one) (fun _ => one)
  refine ⟨cost,h,fun x => ?_⟩
  specialize ok (fun y i => if i = none then (enable x y).toNat else 0) (target x).toNat
  simpa [ite_mul, Bool.toNat, apply_ite] using ok (by simpa [ite_mul,Bool.toNat,apply_ite] using realizes x)

theorem tower_coordinates (u a b c d : ℝ) :
    (a+b*u)*(c+d*u) = (a*c+b*d*u^2)+(a*d+b*c)*u ∧
    (1-u)*(a+b*u) = (a-b*u^2)+(b-a)*u := by constructor <;> ring

theorem forget_step {K L : Type} [Field K] [Field L] [Algebra K L]
    (P : L →ₗ[K] K) (unit : P 1 = 1) (front : Y → L) (suffix : Y → K) (bit : Bool)
    (ok : ∑ y, suffix y • front y = (bit.toNat:L)) :
    ∑ y, suffix y * P (front y) = (bit.toNat:K) := by
  have h := congrArg P ok
  cases bit <;> simpa [map_sum,map_smul,unit] using h

end RhoFloor.Track117
