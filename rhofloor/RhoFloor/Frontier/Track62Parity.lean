module

public import RhoFloor.Frontier.Track62Gold
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.GroupTheory.Perm.Sign

/-! Zolotarev's argument for the multipliers −1, 3 and −3. Each pair of
opposite nonzero exponents moves as a block of size two. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Equiv Equiv.Perm Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {h N : ℕ}

private abbrev Pairs (h : ℕ) := Bool ⊕ Fin h × Bool
private def exponent (i : Fin h) (s : Bool) :=
  if s then 2*h-i.val else i.val + 1

private def points (g : Kˣ) : Pairs h → K
  | .inl s => if s then 1 else 0
  | .inr (i,s) => ↑(g ^ exponent i s)

private theorem pairs_equiv (hc : Fintype.card K = 2*h+2) :
    ∃ (g : Kˣ) (e : Pairs h ≃ K), orderOf g = 2*h+1 ∧ ∀ x, e x = points g x := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hc] at hg
  have ht (i : Fin h) (s) : exponent i s < orderOf g := by
    rw [hg]; unfold exponent; split <;> omega
  have hn (i : Fin h) (s) : points g (.inr (i,s)) ≠ 1 := by
    intro h1
    have h0 : g ^ exponent i s = g ^ 0 := by rw [pow_zero]; exact Units.ext h1
    have h2 : exponent i s = 0 := pow_injOn_Iio_orderOf (x := g) (ht i s)
      (show 0 < orderOf g by omega) h0
    unfold exponent at h2; split at h2 <;> omega
  have hi : Function.Injective (points (h := h) g) := by
    rintro (s|⟨i,s⟩) (t|⟨j,t⟩) he
    · cases s <;> cases t <;> simp_all only [points, Bool.false_eq_true, ↓reduceIte,
        one_ne_zero,zero_ne_one]
    · cases s
      · exact False.elim ((g ^ exponent j t).ne_zero he.symm)
      · exact False.elim (hn j t he.symm)
    · cases t
      · exact False.elim ((g ^ exponent i s).ne_zero he)
      · exact False.elim (hn i s he)
    · have hh : exponent i s = exponent j t :=
        pow_injOn_Iio_orderOf (x := g) (ht i s) (ht j t) (Units.ext he)
      cases s <;> cases t <;> simp [exponent] at hh ⊢ <;> omega
  exact ⟨g,Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by simp [Pairs,hc]; omega⟩),hg,fun _ => rfl⟩

private def paired (f : Perm (Fin h)) (q : Fin h → Perm Bool) : Perm (Pairs h) :=
  Equiv.sumCongr (1 : Perm Bool)
    ((prodCongrLeft (fun _ : Bool => f) : Perm (Fin h × Bool)) * prodCongrRight q)

private theorem paired_sign (f : Perm (Fin h)) (q : Fin h → Perm Bool) :
    sign (paired f q) = ∏ i, sign (q i) := by
  rw [paired, sign_sumCongr, Perm.sign_mul, sign_prodCongrLeft, sign_prodCongrRight]
  simp [Int.units_sq]

omit [Fintype K] [DecidableEq K] in
private theorem powers (g : Kˣ) (hg : orderOf g = 2*h+1) (i : Fin h) (s : Bool) :
    points g (.inr (i,!s)) = (points g (.inr (i,s)))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have he : exponent i (!s) + exponent i s = orderOf g := by
    cases s <;> simp [exponent,hg] <;> omega
  change ↑(g ^ exponent i (!s)) * (↑(g ^ exponent i s) : K) = 1
  rw [← Units.val_mul, ← pow_add, he, pow_orderOf_eq_one, Units.val_one]

private theorem inversion (hc : Fintype.card K = 2*h+2) (ho : Odd h) :
    ∃ p : Perm K, (∀ x, p x = x⁻¹) ∧ p.sign = -1 := by
  obtain ⟨g,e,hg,he⟩ := pairs_equiv hc
  refine ⟨e.permCongr (paired 1 (fun _ => swap true false)),?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [permCongr_apply, symm_apply_apply, he, he]
    rcases x with s|⟨i,s⟩
    · change (if s then (1:K) else 0) = (if s then (1:K) else 0)⁻¹
      cases s <;> simp
    · change points g (.inr (i,swap true false s)) = _
      rw [show swap true false s = !s by cases s <;> decide]
      exact powers g hg i s
  · rw [sign_permCongr, paired_sign]
    simp [ho.neg_one_pow]

private def triple (i : Fin h) : ℕ :=
  if 3*(i.val+1) ≤ h then 3*(i.val+1)
  else if 3*(i.val+1) ≤ 2*h then 2*h+1-3*(i.val+1)
  else 3*(i.val+1)-(2*h+1)

private def triplePerm (hm : h % 6 = 3) : Perm (Fin h) := by
  let f := fun i : Fin h => (⟨triple i - 1, by unfold triple; split_ifs <;> omega⟩ : Fin h)
  apply Equiv.ofBijective f
  apply Finite.injective_iff_bijective.mp
  intro i j he
  have h1 : triple i - 1 = triple j - 1 := congrArg Fin.val he
  apply Fin.ext
  unfold triple at h1
  split_ifs at h1 <;> omega

private def turn (i : Fin h) : Perm Bool :=
  if h < 3*(i.val+1) ∧ 3*(i.val+1) ≤ 2*h then swap true false else 1

private theorem turns_odd (hm : h % 6 = 3) : ∏ i : Fin h, sign (turn i) = -1 := by
  let s := univ.filter fun i : Fin h => h < 3*(i.val+1) ∧ 3*(i.val+1) ≤ 2*h
  have hs : s.card = h/3 := by
    symm
    rw [← card_range (h/3)]
    refine Finset.card_bij (fun i hi => (⟨i+h/3, by simp at hi; omega⟩ : Fin h)) ?_ ?_ ?_
    · intro i hi; simp [s] at hi ⊢; omega
    · intro i _ j _ he; simpa using congrArg Fin.val he
    · intro i hi
      simp [s] at hi
      exact ⟨i.val-h/3,mem_range.mpr (by omega),Fin.ext (by simp; omega)⟩
  simp only [turn, apply_ite sign, sign_swap (by decide : true ≠ false), map_one, prod_ite,
    prod_const_one, mul_one, prod_const]
  exact (show Odd s.card from Nat.odd_iff.mpr (by rw [hs]; omega)).neg_one_pow

omit [Fintype K] [DecidableEq K] in
private theorem triple_image (hm : h % 6 = 3) (g : Kˣ) (hg : orderOf g = 2*h+1)
    (i : Fin h) (s : Bool) :
    points g (.inr (triplePerm hm i,turn i s)) = (points g (.inr (i,s)))^3 := by
  have base : points g (.inr (triplePerm hm i,turn i false)) =
      (points g (.inr (i,false)))^3 := by
    let j := triplePerm hm i
    have hj : j.val = triple i - 1 := rfl
    have turneq : turn i false = decide (h < 3*(i.val+1) ∧ 3*(i.val+1) ≤ 2*h) := by
      unfold turn; split <;> simp_all
    change ↑(g ^ exponent j (turn i false)) = (↑(g ^ (i.val+1)) : K)^3
    rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    by_cases he : 3*(i.val+1) ≤ 2*h
    · have ht : exponent j (turn i false) = (i.val+1)*3 := by
        rw [turneq,exponent,hj]; unfold triple; simp only [decide_eq_true_eq]; split_ifs <;> omega
      rw [ht]
    · have ht : (i.val+1)*3 = exponent j (turn i false) + orderOf g := by
        rw [turneq,exponent,hj,hg]; unfold triple; simp only [decide_eq_true_eq]; split_ifs <;> omega
      rw [ht,pow_add,pow_orderOf_eq_one,mul_one]
  cases s
  · exact base
  · rw [show turn i true = !(turn i false) by unfold turn; split <;> decide,
      powers g hg,base,show points g (.inr (i,true)) =
        (points g (.inr (i,false)))⁻¹ from powers g hg i false, inv_pow]

private theorem cubing (hc : Fintype.card K = 2*h+2) (hm : h % 6 = 3) :
    ∃ p : Perm K, (∀ x, p x = x^3) ∧ p.sign = -1 := by
  obtain ⟨g,e,hg,he⟩ := pairs_equiv hc
  refine ⟨e.permCongr (paired (triplePerm hm) turn),?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [permCongr_apply, symm_apply_apply, he, he]
    rcases x with s|⟨i,s⟩
    · change (if s then (1:K) else 0) = (if s then (1:K) else 0)^3
      cases s <;> simp
    · exact triple_image hm g hg i s
  · rw [sign_permCongr, paired_sign,turns_odd hm]

def PowerSign (K : Type*) [Field K] [Fintype K] [DecidableEq K] (e : ℕ) (s : ℤ) :=
  ∃ p : Perm K, (∀ x, p x = x^e) ∧ (p.sign : ℤ) = s

private theorem mersenne_four (hn : 2 ≤ N) : (2^N-1) % 4 = 3 ∧ 4 ≤ 2^N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add]
  have h : 0 < (2:ℕ)^k := by positivity
  norm_num; omega

omit [DecidableEq K] in
private theorem neg_pow (hc : Fintype.card K = 2^N) (d : ℕ) (hd : 0 < d)
    (hle : d+1 < 2^N) (x : K) : (x^d)⁻¹ = x^(2^N-(d+1)) := by
  by_cases hx : x = 0
  · rw [hx,zero_pow hd.ne',inv_zero,zero_pow (by omega : 2^N-(d+1) ≠ 0)]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,show 2^N-(d+1)+d = 2^N-1 by omega,← hc]
  exact FiniteField.pow_card_sub_one_eq_one x hx

theorem gf2n_inversion_sign (hn : 2 ≤ N) (hc : Fintype.card K = 2^N) :
    PowerSign K (2^N-2) (-1) ∧ jacobiSym (-1) (2^N-1) = -1 := by
  obtain ⟨h4,hp⟩ := mersenne_four hn
  obtain ⟨p,h,s⟩ := inversion (h := (2^N-2)/2) (show Fintype.card K = _ by omega)
    (Nat.odd_iff.mpr (by omega))
  refine ⟨⟨p,fun x => ?_,by simp [s]⟩,?_⟩
  · simpa only [h,pow_one] using neg_pow hc 1 (by decide) (by omega) x
  · rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega)),show 4*Int.natAbs (-1)=4 by decide,h4]
    norm_num

/-- Actual permutation witnesses, including the sign of the composition
of inversion with cubing. The Jacobi evaluations use reciprocity mod 12. -/
theorem gf2n_powerPerm_sign_jacobi (hn : 3 ≤ N) (ho : Odd N) (hc : Fintype.card K = 2^N) :
    (PowerSign K (2^N-2) (-1) ∧ jacobiSym (-1) (2^N-1) = -1) ∧
    (PowerSign K 3 (-1) ∧ jacobiSym 3 (2^N-1) = -1) ∧
    (PowerSign K (2^N-4) 1 ∧ jacobiSym (-3) (2^N-1) = 1) := by
  obtain ⟨h4,hp⟩ := mersenne_four (by omega : 2 ≤ N)
  have h3 := mersenne_mod_three ho
  have hm : (2^N-1)%12 = 7 := by omega
  have hod : Odd (2^N-1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨p,h,s⟩ := inversion (h := (2^N-2)/2) (show Fintype.card K = _ by omega)
    (Nat.odd_iff.mpr (by omega))
  obtain ⟨q,hq,sq⟩ := cubing (h := (2^N-2)/2) (show Fintype.card K = _ by omega) (by omega)
  refine ⟨gf2n_inversion_sign (by omega) hc,⟨⟨q,hq,by simp [sq]⟩,?_⟩,
    ⟨⟨p*q,fun x => ?_,by simp [s,sq]⟩,?_⟩⟩
  · rw [jacobiSym.mod_right _ hod,show 4*Int.natAbs 3=12 by decide,hm]; norm_num
  · rw [Perm.mul_apply,h,hq]
    exact neg_pow hc 3 (by decide) (by omega) x
  · rw [jacobiSym.mod_right _ hod,show 4*Int.natAbs (-3)=12 by decide,hm]; norm_num

end RhoFloor.Track62
