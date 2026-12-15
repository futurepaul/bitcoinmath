module

public import RhoFloor.Frontier.Track83Forest
public import RhoFloor.Frontier.Track83Pins

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

open scoped Classical
variable {ι J : Type} [Fintype ι]

def Tag (v : Cube ι) (f : Cube ι → Bool) :=
  8*(weight f:ℚ) ≤ mass ι ∨ Cylinder 2 f ∧ f v = true

theorem tag_bias {v : Cube ι} {f g : Cube ι → Bool} (hf : Tag v f) (hg : Tag v g) :
    1/4 * mass ι ≤ ∑ x, sign (f x) * sign (g x) := by
  rw [pair_expectation]
  have hn := Nat.cast_nonneg (α := ℚ) (weight (fun x => f x && g x))
  rcases hf with h|⟨h,h₁⟩ <;> rcases hg with k|⟨k,h₂⟩
  · linarith [mass_pos ι]
  · linarith [cylinder_mass k]
  · linarith [cylinder_mass h]
  linarith only [cylinder_mass h,cylinder_mass k,overlap h k h₁ h₂]

def Tagged (v : Cube ι) (g : Cube ι → Bool) : Prop :=
  ∃ (p : ι) (e : Option ι) (b : Bool) (f : Cube ι → Bool), Tag v f ∧
    ∀ x, sign (g x) = sign b * linearSpin p e x * (if e = none then sign (f x) else 1)

theorem forest_tag [Fintype J] (G : Cube ι → Cube J)
    (v : Cube ι) (h : ∀ i, Tagged v (fun x => G x i))
    (hn : Fintype.card ι < Fintype.card J) :
    ∃ S : Finset J, S.Nonempty ∧ 1/4 ≤ bias G S := by
  choose p e b f hf hg using h
  obtain ⟨S,_,hs,hl,ht⟩ := forest_collision univ univ p e
    (fun _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _) (by simpa)
  refine ⟨S,hs,?_⟩
  let z := ∏ i ∈ S, sign (b i)
  have hz : |z| = 1 := by
    have hw : z^2 = 1 := by unfold z; rw [← prod_pow]; simp [sign_square]
    rcases sq_eq_one_iff.mp hw with h|h <;> simp [h]
  apply bias_lower (f := fun x => ∏ i ∈ S.filter (fun j => e j = none), sign (f i x)) hz
  · intro x
    simp only [hg,prod_mul_distrib,hl,mul_one,prod_filter,z]
  rcases ht with he|⟨i,j,hij,he⟩
  · simp only [he,prod_empty,sum_const,card_univ,nsmul_eq_mul,mul_one]
    change 1/4*mass ι ≤ mass ι
    linarith [mass_pos ι]
  simp only [he,prod_pair hij]
  exact tag_bias (hf i) (hf j)

def term (l : List (ι × Bool)) (x : Cube ι) := l.all (fun i => x i.1 ^^ i.2)

def wires [DecidableEq ι] (l : List (ι × Bool)) := (l.map Prod.fst).toFinset

omit [Fintype ι] in
theorem literals [DecidableEq ι] (l : List (ι × Bool)) {x : Cube ι} (hx : term l x = true)
    (y : Cube ι) : term l y = true ↔ ∀ i ∈ wires l, y i = x i := by
  simp only [term,List.all_eq_true] at hx ⊢
  constructor
  · intro hy i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have h₁ := hx _ ha
    have h₂ := hy _ ha
    cases t : a.2 <;> simp [t] at h₁ h₂ <;> simp_all
  intro h a ha
  rw [h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))]
  exact hx _ ha

theorem normalize [DecidableEq ι] (v : Cube ι) (p : ι) (b : Bool) (l : List (ι × Bool))
    (hl : l ≠ []) (hv : (wires l).card = 2 → (∃ x, term l x = true) → term l v = true) :
    Tagged v (fun x => x p ^^ b ^^ term l x) := by
  have main (h : Tag v (term l)) : Tagged v (fun x => x p ^^ b ^^ term l x) := by
    refine ⟨p,none,b,term l,h,fun x => ?_⟩
    simp only [Atlas.signed_xor,linearSpin,Option.elim_none,show sign false = 1 from rfl,
      ite_true,mul_one]
    ring
  by_cases h : ∃ x, term l x = true
  · obtain ⟨x,hx⟩ := h
    have ht : Cylinder (wires l).card (term l) :=
      ⟨wires l,rfl,x,literals l hx⟩
    have hn : (wires l).Nonempty := by
      obtain ⟨i,t,rfl⟩ := List.exists_cons_of_ne_nil hl
      exact ⟨i.1,by simp [wires]⟩
    have hp := card_pos.mpr hn
    by_cases h₁ : (wires l).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp h₁
      refine ⟨p,some i,b ^^ (!x i),fun _ => false,.inl ?_,fun y => ?_⟩
      · simpa [weight] using (mass_pos ι).le
      have he := literals l hx y
      rw [hi] at he
      simp only [mem_singleton,forall_eq] at he
      have e : term l y = (y i ^^ (!x i)) := by
        cases a : y i <;> cases c : x i <;> simp [a,c] at he ⊢ <;> simp_all
      simp only [linearSpin,Option.elim_some,Option.some_ne_none,ite_false,e,
        Atlas.signed_xor]
      ring
    by_cases h₂ : (wires l).card = 2
    · exact main (.inr ⟨h₂ ▸ ht,hv h₂ ⟨x,hx⟩⟩)
    apply main
    left
    have hh : (8:ℚ) ≤ 2^(wires l).card := by
      exact (show (8:ℚ) ≤ 2^3 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (cylinder_mass ht)
  apply main
  left
  push Not at h
  have he : term l = fun _ => false := funext fun x => Bool.eq_false_iff.mpr (h x)
  rw [he]
  simpa [weight] using (mass_pos ι).le
