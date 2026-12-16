module
public import RhoFloor.Frontier.Track105Degree
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
namespace RhoFloor.Track105
open Finset Module

def combined (g m p t u : Bit) := g + t*u*m + u*p

theorem toggles : ∀ g m p : Bit,
    combined g m p 0 1 + combined g m p 1 1 = m ∧
    combined g m p 0 0 + combined g m p 0 1 = p ∧
    (∑ t : Bit, ∑ u : Bit, combined g m p t u) = m := by
  unfold combined Bit
  decide +kernel

theorem parity_recovery {K : Type} [Field K] (a b : Bool) :
    (1:K) - 2*((a.toNat:K) + (b.toNat:K) - 2*a.toNat*b.toNat) =
      (-1:K)^((a ^^ b).toNat) := by
  cases a <;> cases b <;> norm_num

theorem carry : ∀ a b c : Bool,
    ((a ^^ b ^^ c).toNat + (!(c ^^ ((a ^^ c) && (b ^^ c)))).toNat)%3 =
      (a.toNat+b.toNat+c.toNat+1)%3 := by decide

def residueBit (r : ZMod 3) : Bit := if r = 0 then 1 else 0

def markerRead (g₀ g₁ p₀ p₁ : Bit) (r : ZMod 3) : ZMod 3 :=
  let read := fun g p w => combined g (residueBit w) p 0 1 + combined g (residueBit w) p 1 1
  if read g₀ p₀ r = 1 then 0 else if read g₁ p₁ (r+1) = 1 then 2 else 1

theorem trit_recovery (g h p q : Bit) (r : ZMod 3) :
    markerRead g h p q r = r := by
  simp only [markerRead,(toggles _ _ _).1]
  revert r
  unfold residueBit Bit
  decide

/-- Field interpolation of the two binary indicators, valid in particular in
characteristic two with a primitive cube root in the extension. -/
theorem trit_phase {K : Type} [Field K] (z : K) (r : ZMod 3) :
    (if r = 0 then (1:K) else 0) + (if r+1 = 0 then z^2 else 0) +
      z * (1 - (if r = 0 then 1 else 0) - (if r+1 = 0 then 1 else 0)) = z^r.val := by
  have h : ∀ s : ZMod 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  rcases h r with rfl|rfl|rfl <;> simp [show (1:ZMod 3).val = 1 by decide,show (2:ZMod 3) ≠ 0 by decide,show (1:ZMod 3)+1 ≠ 0 by decide,
    show (2:ZMod 3)+1 = 0 by decide,show (2:ZMod 3).val = 2 by decide]

theorem eight_reads (g h p q g' h' p' q' : Bit) (y extra width : ZMod 3) :
    2 * (markerRead g h p q (y+extra) +
         markerRead g' h' p' q' (y+(width-extra)) - width) = y := by
  rw [trit_recovery,trit_recovery]
  revert y extra width
  decide

theorem phase_square {K : Type} [Field K] (z : K) (root : z^3 = 1) (a b c d : ZMod 3)
    (h : 2*(a+b-c) = d) :
    (z^a.val * z^b.val * z^(2*c.val))^2 = z^d.val := by
  rw [← pow_add,← pow_add,← pow_mul]
  have eq : (a.val+b.val+2*c.val)*2 % 3 = d.val := by
    subst d; revert a b c; decide +kernel
  rw [← Nat.mod_add_div ((a.val+b.val+2*c.val)*2) 3,pow_add,eq,pow_mul,root,one_pow,mul_one]

theorem direction_loss {V W : Type} [AddCommGroup V] [Module Bit V]
    [AddCommGroup W] [Module Bit W] [FiniteDimensional Bit V] [FiniteDimensional Bit W]
    (L : V →ₗ[Bit] W) (three : finrank Bit W ≤ 3) (h : 4 ≤ finrank Bit V) :
    ∃ d : ℕ, Odd d ∧ d ≤ finrank Bit L.ker ∧ finrank Bit V ≤ d+4 := by
  have := L.finrank_range_add_finrank_ker
  have := L.range.finrank_le
  exact ⟨2*((finrank Bit L.ker-1)/2)+1,⟨_,rfl⟩,by omega,by omega⟩

theorem odd_word {X : Type} [Fintype X] (g m p : X → Bit) (odd : ∑ x, m x = 1) :
    ∑ x, ∑ t, ∑ u, combined (g x) (m x) (p x) t u = 1 := by
  simpa only [(toggles _ _ _).2.2] using
    (show (∑ x, m x) = 1 from odd)

theorem permutation_obstruction {X I : Type} [Fintype X] [Fintype I] (n d : ℕ) (lt : d < n)
    (f : X → Bit) (odd : ∑ x, f x ≠ 0) (slices : I × Cube n ≃ X)
    (perm : I → Equiv.Perm (Cube n)) :
    ¬ ∀ i, Degree d (fun y => f (slices (i,perm i y))) := by
  intro low
  apply odd
  rw [← Equiv.sum_comp slices f,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  rw [← Equiv.sum_comp (perm i) (fun y => f (slices (i,y)))]
  exact cube_parity n d id (fun _ _ => rfl) _ (low i) lt

theorem combined_cost (m : ℕ) (g : ℕ) (η : ℝ) (pos : 0 ≤ η)
    (hg : (g:ℝ) ≤ (1+η)*m) :
    (g:ℝ)+m+3 ≤ (2+η)*((m:ℝ)+2) := by linarith

theorem combined_witness :
    let M := fun x : Bit × Bit => if x = (0,0) then (1:Bit) else 0
    (∑ x, M x) = 1 ∧
    (∑ x : Bit × Bit, ∑ t, ∑ u, combined (x.1*x.2) (M x) (x.1+x.2) t u) = 1 := by
  intro M
  have h : (∑ x, M x) = 1 := by simp [M]
  exact ⟨h,odd_word _ _ _ h⟩

def tritWeight {m : ℕ} (x : Cube m) : ZMod 3 := ∑ i, (x i).val

theorem trit_split (m : ℕ) (b : ZMod 3) :
    (∑ x : Cube (m+1), residueBit (tritWeight x - b)) =
    (∑ x : Cube m, residueBit (tritWeight x - b)) +
      (∑ x : Cube m, residueBit (tritWeight x - (b-1))) := by
  let C := Fin.consEquiv (n := m) (fun _ => Bit)
  have step (v : Bit) (x : Cube m) : tritWeight (C (v,x)) = (v.val:ZMod 3) + tritWeight x := by
    simp [tritWeight,Fin.sum_univ_succ,C,Fin.consEquiv]
  rw [← Equiv.sum_comp C (fun x => residueBit (tritWeight x - b)),Fintype.sum_prod_type]
  have bits : (univ : Finset Bit) = {0,1} := by decide
  simp only [bits,sum_insert (by decide : (0:Bit) ∉ ({1} : Finset Bit)),sum_singleton,
    step,ZMod.val_zero,Nat.cast_zero,zero_add,show (1:Bit).val = 1 by decide,Nat.cast_one,
    show ∀ w : ZMod 3, 1+w-b = w-(b-1) by intro; ring]

theorem trit_odd (m : ℕ) (pos : 0 < m) (b : ZMod 3) :
    (∑ x : Cube m, residueBit (tritWeight x-b)) =
      if b+(m : ZMod 3) = 0 then 0 else 1 := by
  induction m generalizing b with
  | zero => omega
  | succ m ih =>
    rw [trit_split]
    by_cases h : m = 0
    · subst m
      have small (a : ZMod 3) :
          (∑ x : Cube 0, residueBit (tritWeight x - a)) = residueBit (-a) := by
        simp [tritWeight,Cube]
      rw [small,small]
      revert b; unfold residueBit Bit; decide
    have recStep : ∀ v a : ZMod 3,
        (if a+v = 0 then (0:Bit) else 1) + (if a-1+v = 0 then 0 else 1) =
        (if a+(v+1) = 0 then 0 else 1) := by unfold Bit; decide
    rw [ih (by omega),ih (by omega),Nat.cast_add,Nat.cast_one,recStep]

theorem full_adversary (m : ℕ) (pos : 0 < m) (b : ZMod 3) (target : b+m ≠ 0)
    (G P : Cube m → Bit) :
    ∑ x, ∑ t, ∑ u, combined (G x) (residueBit (tritWeight x-b)) (P x) t u = 1 :=
  odd_word G (fun x => residueBit (tritWeight x-b)) P (by rw [trit_odd m pos,ite_eq_right target])

end RhoFloor.Track105
