module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

theorem cubic_lift (j : ℕ) :
    ∃ a : ℕ, 4^(3^j) = 1 + 3^(j+1)*a ∧ a%3 = 1 := by
  induction j with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨a,e,rem⟩ := ih
    refine ⟨a + 3^(j+1)*a^2 + 3^(2*j+1)*a^3,?_,?_⟩
    · rw [pow_succ 3 j,pow_mul,e]
      rw [mul_comm 2 j,pow_succ 3 (j*2),pow_mul]
      ring
    simp [pow_succ,Nat.add_mod,Nat.mul_mod,rem]

theorem cyclotomic_identity {K : Type} [Field K] (x : K) (a : ℕ) :
    (x^a-1)*(x^(2*a)+x^a+1) = x^(3*a)-1 := by
  rw [mul_comm 2,mul_comm 3,pow_mul,pow_mul]; ring

variable {K : Type} [Field K]

def plane (z : K) (y : K × K × K) : Prop := y.2.1 = z*y.1

theorem planes_sum (z w : K) (ne : z ≠ w) (y : K × K × K) :
    ∃ a b, plane z a ∧ plane w b ∧ a+b = y := by
  let c := (y.2.1-w*y.1)/(z-w)
  refine ⟨(c,z*c,y.2.2),(y.1-c,w*(y.1-c),0),rfl,rfl,?_⟩
  ext <;> simp [c]
  field_simp [sub_ne_zero.mpr ne]
  ring

theorem character_exception (χ : K × K × K →+ ZMod 2) (ne : χ ≠ 0)
    (z w : K) (a : ∀ x, plane z x → χ x = 0) (b : ∀ x, plane w x → χ x = 0) :
    z = w := by
  by_contra h
  apply ne
  ext y
  obtain ⟨u,v,p,q,rfl⟩ := planes_sum z w h y
  rw [map_add,a _ p,b _ q,add_zero]; rfl

/-- Coordinates for multiplication by θ+u in K[θ] with θ³=X. -/
def thetaMul (X u : K) (y : K × K × K) : K × K × K :=
  (u*y.1+X*y.2.2,y.1+u*y.2.1,y.2.1+u*y.2.2)

theorem plane_translate (X u z : K) (nz : X ≠ 0) (y : K × K × K) :
    ∃ a b, plane z a ∧ plane z b ∧ a + thetaMul X u b = y := by
  by_cases h : z = 0
  · subst z
    refine ⟨(y.1-u*y.2.1,0,y.2.2),(y.2.1,0,0),by simp [plane],by simp [plane],?_⟩
    ext <;> simp [thetaMul]
  let c := (y.1-y.2.1/z)/X
  refine ⟨(y.2.1/z,y.2.1,y.2.2-u*c),(0,0,c),by simp [plane,mul_div_cancel₀ _ h],by simp [plane],?_⟩
  ext <;> simp [thetaMul,c,mul_div_cancel₀ _ nz]

theorem point_onto (X u z : K) (nz : X ≠ 0)
    (unit : Function.Surjective (thetaMul X u)) (y : K × K × K) :
    ∃ a b, plane z a ∧ plane z b ∧ thetaMul X u (a + thetaMul X u b) = y := by
  obtain ⟨w,rfl⟩ := unit y
  obtain ⟨a,b,p,q,e⟩ := plane_translate X u z nz w
  exact ⟨a,b,p,q,congrArg _ e⟩

theorem common_syndrome (z u : K) (a b y : K × K × K) (p : plane z a) (q : plane z b) :
    let t := y + u • a + u^2 • b
    t.2.1-z*t.1 = y.2.1-z*y.1 := by
  unfold plane at p q
  simp [p,q]; ring

theorem nonoverflow (h s i j : ℕ) (left : h ≤ 4*s) (right : 2*s < h)
    (even : h%2 = 0) (small : 8*i < h) (index : j < h) (wrap : h ≤ i+j) :
    i+j-h < s ∧ s < h/2 + (i+j-h) ∧ i < s := by omega

/-- Charge a deleted row to its selected row and either a difference
of two exponents or the identity slot. The six accounts for rounding h/4 up. -/
theorem greedy_checks {rows picks : Type} [Fintype rows] [Fintype picks]
    (k M : ℕ) (window : M ≤ 12*Fintype.card rows + 6)
    (charge : rows ↪ picks × Option (Fin k × Fin k)) :
    M ≤ 12*Fintype.card picks*(1+k*k) + 6 := by
  have h := Fintype.card_le_of_injective charge charge.injective
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at h
  nlinarith

theorem light_union (J τ entropy points total bad light hit : ℝ)
    (hJ : 0 ≤ J) (e : 0 < entropy) (p : 0 ≤ points) (tot : 0 < total)
    (uniform : bad ≤ Real.exp (-(J*τ^2)/8))
    (bernoulli : light/entropy ≤ Real.exp (-(J*τ^2)/8))
    (marginals : hit ≤ bad + points*(light/total)) :
    hit ≤ (1+points*entropy/total)*Real.exp (-(J*τ^2)/8) ∧ Real.exp (-(J*τ^2)/8) ≤ 1 := by
  constructor
  · have ub := (div_le_iff₀ e).mp bernoulli
    apply marginals.trans
    calc
      _ ≤ Real.exp (-(J*τ^2)/8) + points*(Real.exp (-(J*τ^2)/8)*entropy/total) := by gcongr
      _ = _ := by ring
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

theorem stretched_tail (growth J τ overhead : ℝ)
    (gain : 16*growth ≤ J*τ^2) (bill : overhead ≤ Real.exp growth) :
    overhead*Real.exp (-(J*τ^2)/8) ≤ Real.exp (-growth) := by
  apply (mul_le_mul_of_nonneg_right bill (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]; linarith

/-- Take the j-th root only after comparing the tensor powers. -/
theorem empirical_bias (Q ε D R : ℝ) (j : ℕ) (hj : 0 < j)
    (hq : 0 < Q) (hd : 0 < D)
    (gram : D ≤ R*(1+D*(ε^2)^j)) (gap : 2*R ≤ D)
    (symmetric : 2*R ≤ (8*Q/j)^j) : (j:ℝ)/(8*Q) ≤ ε^2 := by
  by_contra! h
  have jp : 0 < (j:ℝ) := by positivity
  have a : 8*Q/j * ε^2 < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ jp,one_mul,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h
  have b := pow_lt_one₀ (by positivity) a hj.ne'
  rw [mul_pow] at b
  have low := mul_le_mul_of_nonneg_right symmetric (by positivity : 0 ≤ (ε^2)^j)
  nlinarith [mul_lt_mul_of_pos_left (low.trans_lt b) hd]

theorem tower_witness :
    (∀ z : ZMod 2, Function.Surjective (thetaMul (1 : ZMod 2) 0) ∧
      ∃ a b, plane z a ∧ plane z b ∧ a+thetaMul 1 0 b = (1,1,1)) ∧
    (18 ≤ 4*5 ∧ 2*5 < 18 ∧ 8*2 < 18 ∧ 16 < (18:ℕ) ∧ 18 ≤ 2+16) ∧
    (∀ h : ℕ, h%4 = 2 → 3*h = 12*(h/4)+6) ∧
    (54 ≤ 12*Fintype.card (Fin 4)+6 ∧ 54 ≤ 12*Fintype.card (Fin 4)*(1+1*1)+6) ∧
    (16 : ℝ) ≤ 4*(1+16*(1^2)^1) ∧ (2 : ℝ)*4 ≤ (8*1/1)^1 := by
  have win : 54 ≤ 12*Fintype.card (Fin 4)+6 := by norm_num
  let charge : Fin 4 ↪ Fin 4 × Option (Fin 1 × Fin 1) := ⟨fun i => (i,none),fun _ _ e => congrArg Prod.fst e⟩
  refine ⟨fun z => ⟨?_,plane_translate _ _ _ one_ne_zero _⟩,by norm_num,?_,
    ⟨win,greedy_checks 1 54 win charge⟩,by norm_num⟩
  · intro y
    exact ⟨(y.2.1,y.2.2,y.1),by simp [thetaMul]⟩
  intro h rem
  have e := Nat.mod_add_div h 4
  rw [rem] at e
  nlinarith


theorem cubic_onto (X u z : K) (rootless : ∀ x : K, x^3 ≠ X) (y : K × K × K) :
    ∃ a b, plane z a ∧ plane z b ∧ thetaMul X u (a + thetaMul X u b) = y := by
  have nz : X ≠ 0 := by simpa [eq_comm] using rootless 0
  apply point_onto _ _ _ nz _ _
  intro w
  have pos : X + u^3 ≠ 0 := by
    intro e
    exact rootless (-u) (by linear_combination -e)
  let c := (w.1-u*w.2.1+u^2*w.2.2)/(X+u^3)
  refine ⟨(w.2.1-u*(w.2.2-u*c),w.2.2-u*c,c),?_⟩
  ext <;> simp [thetaMul]
  unfold c
  field_simp
  ring

/-- Select a maximal set of disjoint supports. A translate can meet
another translate only at one of the differences of offsets. -/
theorem disjoint_rows (S I : Finset ℤ) :
    ∃ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ∀ i ∈ I, ∀ j ∈ I, a-i = b-j → a = b) ∧
      S.card ≤ J.card*(1+I.card*I.card) := by
  classical
  let separated := fun J : Finset ℤ =>
    ∀ a ∈ J, ∀ b ∈ J, ∀ i ∈ I, ∀ j ∈ I, a-i = b-j → a = b
  let good := S.powerset.filter separated
  have empty : ∅ ∈ good := by simp [good,separated]
  obtain ⟨J,mem,top⟩ := exists_max_image good Finset.card ⟨_,empty⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp mem
  have inc := mem_powerset.mp sub
  let D := insert (0:ℤ) ((I ×ˢ I).image (fun z => z.1-z.2))
  let U := (J ×ˢ D).image (fun z => z.1+z.2)
  have adj (x a i j) (ha : a ∈ J) (hi : i ∈ I) (hj : j ∈ I) (eq : x-i = a-j) : x ∈ U := by
    refine mem_image.mpr ⟨(a,i-j),mem_product.mpr ⟨ha,mem_insert_of_mem ?_⟩,by dsimp; omega⟩
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  have cover : S ⊆ U := by
    intro x hx
    by_contra hn
    have fresh : x ∉ J := fun h => hn (mem_image.mpr
      ⟨(x,0),mem_product.mpr ⟨h,mem_insert_self ..⟩,add_zero _⟩)
    have valid : insert x J ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx inc),?_⟩
      intro a ha b hb i hi j hj eq
      rcases mem_insert.mp ha with rfl|aa <;> rcases mem_insert.mp hb with rfl|bb
      · rfl
      · exact (hn (adj _ _ _ _ bb hi hj eq)).elim
      · exact (hn (adj _ _ _ _ aa hj hi eq.symm)).elim
      exact sep _ aa _ bb _ hi _ hj eq
    have := top _ valid
    rw [card_insert_of_notMem fresh] at this
    omega
  refine ⟨J,inc,sep,(card_le_card cover).trans (card_image_le.trans ?_)⟩
  rw [card_product]
  apply Nat.mul_le_mul_left
  exact (card_insert_le ..).trans (by rw [add_comm]; gcongr; exact card_image_le.trans_eq (card_product ..))

end RhoFloor.Track100
