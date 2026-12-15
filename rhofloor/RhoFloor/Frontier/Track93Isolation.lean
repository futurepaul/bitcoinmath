module

public import RhoFloor.Frontier.Track93Rows
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n d : ℕ} {x : Cube n} {T : Finset (Cube n)}

theorem mask_half (hx : x ∉ T) :
    ∃ a ∈ Masks n, 2 * (T.filter fun y => a y = a x).card ≤ T.card := by
  classical
  let c (a : Masks n) (y : Cube n) : ℕ := if a.val y = a.val x then 1 else 0
  have h (y) (hy : y ∈ T) : 2 * ∑ a, c a y = Fintype.card (Masks n) := by
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! e
      exact hx ((funext e : y = x) ▸ hy)
    let b : Masks n := ⟨coords id i,aff_mem _ i⟩
    have tot (a : Masks n) : c a y + c (a+b) y = 1 := by
      change (if a.val y = a.val x then 1 else 0) +
        (if a.val y + y i = a.val x + x i then 1 else 0) = (1:ℕ)
      revert hi
      generalize a.val y = u
      generalize a.val x = v
      generalize y i = s
      generalize x i = t
      revert u v s t
      decide
    calc
      _ = ∑ a, (c a y + c (a+b) y) := by
        rw [sum_add_distrib,two_mul]
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun a => by
          change _ = c (a+b+b) y
          have eq : a+b+b = a := by
            ext i; simp [add_assoc]
          rw [eq])
      _ = _ := by simp [tot]
  by_contra! fail
  have large (a : Masks n) (_ : a ∈ (univ : Finset (Masks n))) :
      T.card < 2 * ∑ y ∈ T, c a y := by simpa [c] using fail a a.property
  have hlt := sum_lt_sum_of_nonempty univ_nonempty large
  rw [← mul_sum,sum_comm,mul_sum] at hlt
  simp only [sum_congr rfl h,sum_const,card_univ,smul_eq_mul] at hlt
  exact (lt_irrefl _ (hlt.trans_eq (Nat.mul_comm _ _)))

theorem isolate (hx : x ∉ T) (ht : T.card < 2^d) :
    ∃ f ∈ Poly n d, f x = 1 ∧ ∀ y ∈ T, f y = 0 := by
  induction d generalizing T with
  | zero =>
    have e : T = ∅ := by simpa using ht
    exact ⟨1,by simp [Poly],rfl,by simp [e]⟩
  | succ d ih =>
    obtain ⟨a,ha,halve⟩ := mask_half hx
    rw [pow_succ] at ht
    obtain ⟨f,hf,fx,fy⟩ := ih (T := T.filter fun y => a y = a x)
      (by simp [hx]) (by omega)
    let b := a + (1+a x) • (1 : Word (Cube n))
    have hb : b ∈ Masks n := add_mem ha (smul_mem _ _ (one_le.mp (aff_one _)))
    refine ⟨f*b,by rw [Poly,pow_succ]; exact mul_mem_mul hf hb,?_,?_⟩
    · simp [b,fx,← add_assoc,add_right_comm (a x)]
    intro y hy
    rw [Pi.mul_apply]
    by_cases h : a y = a x
    · rw [fy y (mem_filter.mpr ⟨hy,h⟩),zero_mul]
    have by' : b y = 0 := by
      simp only [b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
      rcases bit (a y) with u|u <;> rcases bit (a x) with v|v <;> simp_all
    rw [by',mul_zero]

theorem evaluation_onto (L : ℕ) (ht : T.card ≤ 2*L^2) (u : Cube n → B) :
    ∃ f ∈ Poly n (Nat.clog 2 (2*L^2)), ∀ y ∈ T, f y = u y := by
  have one (x) (hx : x ∈ T) := isolate (x := x) (T := T.erase x)
    (notMem_erase _ _) ((card_erase_lt_of_mem hx).trans_le
      (ht.trans (Nat.le_pow_clog (by decide : 1 < 2) _)))
  choose! g hg gx gy using one
  refine ⟨∑ i ∈ T, u i • g i,sum_mem fun i hi => smul_mem _ _ (hg i hi),?_⟩
  intro y hy
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem y hy]
  · simp [gx _ hy]
  intro i hi he
  simp [gy i hi y (mem_erase.mpr ⟨he.symm,hy⟩)]

end RhoFloor.Track93
