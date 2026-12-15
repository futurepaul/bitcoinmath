module

public import RhoFloor.Frontier.Track82Signals

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72
variable {n d k : ℕ} {K : Type} [Field K] [Algebra B K]
variable (e : Cube n ≃ₗ[B] K)

def inversion : Equiv.Perm (Cube n) :=
  e.toEquiv.trans ((Equiv.inv K).trans e.symm.toEquiv)

@[simp] theorem inv_read (x : Cube n) : e (inversion e x) = (e x)⁻¹ :=
  e.apply_symm_apply _

theorem inv_power (hn : 3 ≤ n) (x : Cube n) :
    e (inversion e x) = e x ^ (2^n-2) := by
  let := Fintype.ofEquiv _ e.toEquiv
  have hc : Fintype.card K = 2^n := (Fintype.card_congr e.toEquiv).symm.trans (cube_card n)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  rw [inv_read]
  by_cases hx : e x = 0
  · rw [hx,inv_zero,zero_pow (by omega)]
  apply mul_left_cancel₀ hx
  rw [mul_inv_cancel₀ hx,← pow_succ',show 2^n-2+1 = Fintype.card K-1 by omega,
    FiniteField.pow_card_sub_one_eq_one _ hx]

def fpow (s : Finset (Fin n)) (x : K) := ∏ i ∈ s, x ^ (2^i.val)

omit [Algebra B K] in
theorem full_pow (x : K) : fpow (univ : Finset (Fin n)) x = x ^ (2^n-1) := by
  unfold fpow
  rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => 2^i),Nat.geomSum_eq (by decide)]
  simp

include e in
theorem full_one (x : K) (hx : x ≠ 0) : fpow (univ : Finset (Fin n)) x = 1 := by
  let := Fintype.ofEquiv _ e.toEquiv
  have hc : Fintype.card K = 2^n := (Fintype.card_congr e.toEquiv).symm.trans (cube_card n)
  rw [full_pow,← hc,FiniteField.pow_card_sub_one_eq_one x hx]

include e in
theorem pow_dual (s : Finset (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty) (x : K) :
    fpow s x⁻¹ = fpow sᶜ x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := ht
    rw [inv_zero,fpow,fpow,prod_eq_zero hi (zero_pow (by positivity)),
      prod_eq_zero hj (zero_pow (by positivity))]
  have h : fpow sᶜ x * fpow s x = 1 :=
    (prod_compl_mul_prod s (fun i => x^(2^i.val))).trans (full_one e _ hx)
  rw [eq_inv_of_mul_eq_one_left h]
  simp [fpow,prod_inv_distrib]

variable [CharP K 2]

theorem fpow_signal (s : Finset (Fin n)) :
    Signal (inputs n ^ s.card) (fun x => fpow s (e x)) := by
  have h : Signal (inputs n) e := sigBits e.toLinearMap (u := id) (fun i => aff_mem _ i)
  induction s using Finset.induction_on with
  | empty => simpa [fpow] using (sigConst (S := (1 : Space (Cube n))) le_rfl (1:K))
  | @insert i s hi ih =>
    simp only [fpow,prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h.frob _).product ih

def coeff (f : Word (Cube n)) (s : Finset (Fin n)) := ∑ x, f x • fpow sᶜ (e x)

theorem vanish_above {f : Word (Cube n)} (hf : f ∈ inputs n ^ d)
    {s : Finset (Fin n)} (hs : d < s.card) : coeff e f s = 0 := by
  have h := (Signal.bitwire f (1:K) hf).product (fpow_signal e sᶜ)
  rw [← pow_add] at h
  have hc := s.card_le_univ
  rw [Fintype.card_fin] at hc
  simpa [coeff] using h.vanish (by rw [card_compl,Fintype.card_fin]; omega)

omit [CharP K 2] in
theorem inverse_coeff (f : Word (Cube n)) (s : Finset (Fin n))
    (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    coeff e (f ∘ inversion e) s = coeff e f sᶜ := by
  apply Fintype.sum_equiv (inversion e)
  intro x
  simp only [Function.comp_apply,compl_compl,inv_read,pow_dual e s hs ht]

theorem reconstruct (hn : 0 < n) (f : Word (Cube n)) (y : Cube n) :
    (∑ s : Finset (Fin n), coeff e f s * fpow s (e y)) + ∑ x, f x • (1:K) = f y • (1:K) := by
  classical
  simp only [coeff,sum_mul]
  rw [sum_comm]
  have key (x : Cube n) :
      (∑ s : Finset (Fin n), f x • fpow sᶜ (e x) * fpow s (e y)) =
        f x • fpow (univ : Finset (Fin n)) (e y + e x) := by
    simp only [smul_mul_assoc,← Finset.smul_sum]
    congr 1
    unfold fpow
    simp only [add_pow_char_pow _ _ 2]
    rw [prod_add (fun i : Fin n => e y ^ (2^i.val)) (fun i => e x ^ (2^i.val)),powerset_univ]
    exact sum_congr rfl fun s _ => mul_comm _ _
  simp_rw [key]
  rw [← sum_add_distrib,Fintype.sum_eq_single y]
  · have := hn
    rw [CharTwo.add_self_eq_zero,full_pow,zero_pow (by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n by omega); omega),
      smul_zero,zero_add]
  · intro x hx
    rw [full_one e _ (fun h => hx (e.injective (CharTwo.add_eq_zero.mp h).symm)),
      CharTwo.add_self_eq_zero]

theorem degree_spectrum (hn : 0 < n) (f : Word (Cube n)) :
    f ∈ inputs n ^ d ↔ ∀ s : Finset (Fin n), d < s.card → coeff e f s = 0 := by
  refine ⟨fun h _ hs => vanish_above e h hs,fun h => ?_⟩
  have h1 : 1 ≤ inputs n ^ d := by simpa using pow_up (aff_one (coords (id : Cube n → Cube n))) (Nat.zero_le d)
  have g : Signal (inputs n ^ d) (fun x => f x • (1:K)) := by
    rw [show (fun x => f x • (1:K)) = _ from funext fun x => (reconstruct e hn f x).symm]
    apply Signal.add _ (sigConst h1 _)
    apply sigSum _ (a := fun s x => coeff e f s * fpow s (e x))
    intro s _
    by_cases hd : s.card ≤ d
    · exact ((fpow_signal e s).up (pow_up (aff_one _) hd)).scale _
    simp only [h s (by omega),zero_mul]
    exact sigZero
  have he : e.symm 1 ≠ 0 := fun hz => one_ne_zero (e.symm.injective (hz.trans (map_zero _).symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hbit : e.symm 1 i = 1 := (bit _).resolve_left hi
  simpa [LinearMap.comp_apply,hbit] using g.read ((LinearMap.proj i).comp e.symm.toLinearMap)

theorem dual_degree (hn : 0 < n) (f : Word (Cube n))
    (hf : f ∈ inputs n ^ d) (hg : f ∘ inversion e ∈ inputs n ^ k)
    (hne : f ∉ (1 : Space (Cube n))) : n ≤ d+k := by
  by_contra! h
  apply hne
  rw [← pow_zero (inputs n),degree_spectrum e hn]
  intro s hs
  by_cases hd : d < s.card
  · exact vanish_above e hf hd
  have ht : k < sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  have z := inverse_coeff e f sᶜ (card_pos.mp (by omega)) (by simpa using card_pos.mp hs)
  rw [compl_compl] at z
  exact z.symm.trans (vanish_above e hg ht)

theorem inverse_separation (h : d+k ≤ n-3) (hn : 3 ≤ n) :
    Separated (inversion e) d k := by
  rintro f ⟨i,hi,P,p,hf⟩ ⟨j,hj,Q,q,hg⟩
  have hy : f ∘ inversion e ∈ inputs n ^ (j+1) := by
    have g := precomp q (inversion e)
    rw [map_aff] at g
    have he : (fun i => coords (inversion e) i ∘ inversion e) =
        coords (id : Cube n → Cube n) := by
      funext i x
      change inversion e (inversion e x) i = x i
      exact congrFun (e.injective (by simp)) _
    rw [he] at g
    exact g.degree (aff_one _) ⟨_,hg,rfl⟩
  by_contra hh
  have := dual_degree e (by omega) f (p.degree (aff_one _) hf) hy hh
  omega

theorem inverse_floor (hn : 3 ≤ n) (C : CleanToffoliCircuit n)
    (hc : C.computes (inversion e)) :
    3*n-2 ≤ dim C.W ∧ 2*n-3 ≤ C.toffolis := by
  have := two_end (by omega) (inverse_separation e (d := n-3) (k := 0) (by omega) hn) C hc
  omega

theorem inverse_minimum (hn : 3 ≤ n) :
    2*n-3 ≤ Tclean (inversion e) := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec (inversion e)
  exact (inverse_floor e hn C hc).2.trans ht.le

end RhoFloor.Track82
