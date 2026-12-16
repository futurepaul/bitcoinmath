module
public import RhoFloor.Frontier.Track105Spanning
public import RhoFloor.Frontier.Track105Tail

@[expose] public section
namespace RhoFloor.Track105
open Finset Real
open scoped Classical
variable {I X : Type} [Fintype I] [Nonempty I] [Fintype X]

theorem fixed_coins [DecidableEq X] (good : I → Finset X) (p : ℝ)
    (point : ∀ x, (#{i | x ∉ good i} : ℝ) ≤ p * Fintype.card I) :
    ∃ i, (Fintype.card X : ℝ) - (good i).card ≤ p * Fintype.card X := by
  have bound := sum_le_card_nsmul univ _ _ (fun x _ => point x)
  have flip : (∑ x, (#{i | x ∉ good i} : ℝ)) =
      ∑ i, ((Fintype.card X : ℝ) - (good i).card) := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have h := card_filter_add_card_filter_not (s := univ) (fun x => x ∈ good i)
    rw [show univ.filter (fun x => x ∈ good i) = good i by ext; simp,card_univ] at h
    rw [sum_boole,eq_sub_iff_add_eq,add_comm]
    exact_mod_cast h
  rw [flip,card_univ,nsmul_eq_mul] at bound
  by_contra! h
  have lt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul] at lt
  linarith

omit [Nonempty I] in
theorem query_union (q : ℕ) (bad : Fin q → Finset I) (p : ℝ)
    (bound : ∀ i, ((bad i).card : ℝ) ≤ p * Fintype.card I) :
    ((univ.biUnion bad).card : ℝ) ≤ q*p*Fintype.card I := by
  have le : ((univ.biUnion bad).card : ℝ) ≤ ∑ i, ((bad i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (univ.biUnion bad).card ≤ ∑ i, (bad i).card)
  apply le.trans
  simpa [nsmul_eq_mul,mul_assoc] using sum_le_card_nsmul univ _ _ (fun i _ => bound i)

/-- Arbitrary fields, including extension fields. Tapes can be correlated across
the calls. A row is charged whenever a required denominator vanishes. -/
theorem randomized_rational {K : Type} [Field K] (n a e : ℕ) (odd : n = 2*a+1)
    (N c : ℝ) (pos : 0 < N) (slack : log 16 ≤ c*log N) (width : c*log N ≤ n)
    (z : K) (nz : z ≠ 0) (diff : z ≠ 1)
    (good : I → Finset (Fin n → Bool))
    (point : ∀ x, (#{i | x ∉ good i} : ℝ) ≤ 1/N^c * Fintype.card I)
    (fit : ∀ i, let x := fun t : good i => t.val
      ∃ A B : good i → K, A ∈ lowSpace x K e ∧ B ∈ lowSpace x K e ∧
        (∀ t, B t ≠ 0) ∧ A = B * character x z univ) :
    Real.sqrt (c*n*log N)/8 ≤ e := by
  obtain ⟨i,h⟩ := fixed_coins good (1/N^c) point
  obtain ⟨A,B,num,den,ok,eq⟩ := fit i
  have le := rational_agreement (fun t : good i => t.val) Subtype.val_injective a e odd z nz diff
    A B num den ok eq
  rw [Fintype.card_coe] at le
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    one_div,inv_mul_eq_div] at h
  apply polynomial_error n a e odd N c pos slack width
  exact le_trans (sub_le_sub_left (by exact_mod_cast le) _) h

theorem slice_exclusion (n h d j e : ℕ) (N c : ℝ)
    (project : h ≤ n+4) (dim : 8 ≤ h)
    (large : 1 ≤ c*log N)
    (degree : e ≤ 8*(j*d))
    (forced : Real.sqrt (c*n*log N)/8 ≤ e) :
    Real.sqrt h ≤ 128*(j:ℝ)*d := by
  have r : (h:ℝ) ≤ 2*n := by exact_mod_cast (show h ≤ 2*n by omega)
  have le : (h:ℝ) ≤ 4*(c*n*log N) := by
    nlinarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) n)]
  have cmp := Real.sqrt_le_sqrt le
  rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num] at cmp
  linarith [show (e:ℝ) ≤ 8*(j*d:ℝ) by exact_mod_cast degree]

theorem agreement_witness :
    let x : Unit → Fin 3 → Bool := fun _ _ => false
    ∃ A B : Unit → ZMod 3, A ∈ lowSpace x (ZMod 3) 0 ∧ B ∈ lowSpace x (ZMod 3) 0 ∧
      (∀ t, B t ≠ 0) ∧ A = B * character x (-1) univ := by
  intro x
  refine ⟨mon x ∅,mon x ∅,mon_low x ∅ _ le_rfl,mon_low x ∅ _ le_rfl,?_,?_⟩
  · simp [mon]
  ext; simp [character,x,mon]

end RhoFloor.Track105
