module

public import RhoFloor.Frontier.Track73Decode
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix Classical
noncomputable section

variable {ι J : Type} [Fintype ι]

def mass (ι : Type) [Fintype ι] : ℚ := Fintype.card (Cube ι)

def weight (f : Cube ι → Bool) : ℕ := ∑ x, (f x).toNat

def bias (G : Cube ι → Cube J) (S : Finset J) :=
  |∑ x, ∏ j ∈ S, sign (G x j)| / mass ι

theorem mass_pos (ι : Type) [Fintype ι] : 0 < mass ι := by
  unfold mass
  positivity

def Cylinder (k : ℕ) (f : Cube ι → Bool) : Prop :=
  ∃ S : Finset ι, S.card = k ∧ ∃ v : Cube ι, ∀ x, f x = true ↔ ∀ j ∈ S, x j = v j

private theorem indicator_count (f : Cube ι → Bool) :
    weight f = (univ.filter fun x => f x = true).card := by
  rw [weight,← Nat.cast_id (univ.filter fun x => f x = true).card,← sum_boole]
  apply sum_congr rfl
  intro x _
  cases f x <;> simp

theorem cylinder_mass {k : ℕ} {f : Cube ι → Bool} (h : Cylinder k f) :
    2^k*(weight f:ℚ) = mass ι := by
  classical
  obtain ⟨S,rfl,v,h⟩ := h
  let p (i : ι) := if i ∈ S then ({v i} : Finset Bool) else univ
  have e : univ.filter (fun x => f x = true) = Fintype.piFinset p := by
    ext x
    simp only [mem_filter,mem_univ,true_and,h,Fintype.mem_piFinset]
    constructor
    · intro hx i; unfold p; split <;> simp_all
    intro hx i hi; simpa [p,hi] using hx i
  have hp : ∏ i, (p i).card = 2^Sᶜ.card := by
    rw [← prod_mul_prod_compl S (fun i => (p i).card)]
    have a : ∏ i ∈ S, (p i).card = 1 := prod_eq_one (fun i hi => by simp [p,hi])
    rw [a,one_mul]
    exact (prod_congr rfl (g := fun _ => 2) fun i hi =>
      by simp [p,mem_compl.mp hi]).trans (prod_const _)
  rw [indicator_count,e,Fintype.card_piFinset,hp,mass]
  simp only [Nat.cast_pow,Nat.cast_ofNat,← pow_add,card_add_card_compl,
    Cube,Fintype.card_fun,Fintype.card_bool]

theorem overlap {f g : Cube ι → Bool} (hf : Cylinder 2 f) (hg : Cylinder 2 g)
    {x : Cube ι} (ha : f x = true) (hb : g x = true) :
    mass ι ≤ 16*(weight (fun y => f y && g y):ℚ) := by
  classical
  obtain ⟨S,hs,v,hv⟩ := hf
  obtain ⟨T,ht,w,hw⟩ := hg
  have h : Cylinder (S ∪ T).card (fun y => f y && g y) := by
    refine ⟨S ∪ T,rfl,x,fun y => ?_⟩
    rw [Bool.and_eq_true,hv,hw]
    have h₁ := (hv x).mp ha
    have h₂ := (hw x).mp hb
    simp only [mem_union]
    grind
  have hn := card_union_le S T
  have hh : (2:ℚ)^(S ∪ T).card ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show (S ∪ T).card ≤ 4 by omega)).trans
      (by norm_num)
  exact (cylinder_mass h).symm.le.trans (mul_le_mul_of_nonneg_right hh (by positivity))

theorem pair_expectation (f g : Cube ι → Bool) :
    ∑ x, sign (f x) * sign (g x) =
    mass ι - 2*weight f - 2*weight g + 4*weight (fun x => f x && g x) := by
  rw [show mass ι = ∑ _x : Cube ι, (1:ℚ) by simp [mass]]
  simp only [weight,Nat.cast_sum,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases f x <;> cases g x <;> norm_num [sign]

theorem bias_lower {G : Cube ι → Cube J} {S : Finset J} {z r : ℚ}
    {f : Cube ι → ℚ} (hz : |z| = 1)
    (he : ∀ x, ∏ i ∈ S, sign (G x i) = z*f x)
    (h : r*mass ι ≤ ∑ x, f x) : r ≤ bias G S := by
  rw [bias,le_div_iff₀ (mass_pos _)]
  simp_rw [he,← Finset.mul_sum,abs_mul,hz,one_mul]
  exact h.trans (le_abs_self _)

theorem abs_spin (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem collision {G : Cube ι → Cube J} {i j : J} [DecidableEq J] (hne : i ≠ j)
    {f g : Cube ι → Bool} {a b : Bool} {p : ι}
    (hi : ∀ x, G x i = (x p ^^ a ^^ f x))
    (hj : ∀ x, G x j = (x p ^^ b ^^ g x)) {r : ℚ}
    (h : r*mass ι ≤ mass ι - 2*weight f - 2*weight g + 4*weight (fun x => f x && g x)) :
    r ≤ bias G {i,j} := by
  refine bias_lower (z := sign a * sign b) (f := fun x => sign (f x)*sign (g x))
    (by rw [abs_mul,abs_spin,abs_spin,one_mul]) (fun x => ?_) ((pair_expectation f g).symm ▸ h)
  rw [prod_pair hne,hi,hj]
  simp only [Atlas.signed_xor]
  linear_combination sign a * sign b * sign (f x) * sign (g x) * sign_square (x p)
