module

public import RhoFloor.Frontier.Track82Interpolate

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72 Polynomial
variable {A K : Type} [Field K] {d m : ℕ}

theorem cut_dvd (p : K[X]) (d : ℕ) : X^d ∣ p - p %ₘ X^d := by
  exact ⟨p /ₘ X^d,sub_eq_iff_eq_add.mpr (by rw [add_comm,modByMonic_add_div])⟩

theorem cut_lt (p : K[X]) (hd : 0 < d) : (p %ₘ X^d).natDegree < d := by
  have hn : (X^d : K[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    simp [hd.ne'] at this
  simpa using natDegree_modByMonic_lt p (monic_X_pow d) hn

variable [CharP K 2]

theorem newton_step (a b : K[X]) (h : X^d ∣ a*b-1) :
    X^(2*d) ∣ a*((a %ₘ X^(2*d)*b^2) %ₘ X^(2*d))-1 := by
  let c := a %ₘ X^(2*d)
  have h1 : X^(2*d) ∣ a*(a*b^2)-1 := by
    have he : a*(a*b^2)-1 = (a*b-1)^2 := by
      rw [sub_eq_add_neg,sub_eq_add_neg,add_sq,show (2 : K[X]) = 0 by simpa using CharP.cast_eq_zero K[X] 2,
        zero_mul,zero_mul,add_zero,neg_sq,one_pow,mul_pow,sq a,mul_assoc]
      rw [CharTwo.neg_eq]
    rw [he,mul_comm 2,pow_mul]
    exact pow_dvd_pow_of_dvd h _
  have h2 := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (cut_dvd a (2*d)) (b^2)) a
  have h3 := dvd_mul_of_dvd_right (cut_dvd (c*b^2) (2*d)) a
  convert dvd_sub (dvd_sub h1 h2) h3 using 1
  unfold c; ring

variable [Algebra B K] {S : Space A} {p : A → K[X]}

theorem poly_square (h : PolyWord S p) : PolyWord S (fun x => p x ^ 2) :=
  h.transform (frobenius K[X] 2).toAddMonoidHom

/-- Truncated reciprocal with the length-two seed obtained for free. -/
theorem reciprocal [Fintype K] (M : Multiplier K m) (ho : 1 ≤ S)
    (hp : PolyWord S p) (hu : ∀ x, (p x).eval 0 = 1)
    (n : ℕ) (hn : 1 ≤ n) (hc : 2*2^n ≤ Fintype.card K) :
    Build S ((4*2^n-8)*m) (fun T => ∃ b : A → K[X], PolyWord T b ∧
      ∀ x, (b x).natDegree < 2^n ∧ X^(2^n) ∣ p x*b x-1) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [show 4*2^1-8 = 0 by decide,zero_mul]
    refine ⟨_,.start,fun x => p x %ₘ X^2,hp.transform (modByMonicHom (X^2)).toAddMonoidHom,
      fun x => ⟨cut_lt _ (by decide),?_⟩⟩
    have h : X^1 ∣ p x*1-1 := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [show i = 0 by omega,coeff_zero_eq_eval_zero,mul_one,eval_sub,hu,eval_one,sub_self]
    have he : (p x %ₘ X^2) %ₘ X^2 = p x %ₘ X^2 :=
      (modByMonic_eq_self_iff (monic_X_pow 2)).mpr (degree_modByMonic_lt _ (monic_X_pow _))
    simpa [he] using newton_step _ _ h
  | succ n hn ih =>
    rw [pow_succ'] at hc ⊢
    obtain ⟨T,t,b,hb,hg⟩ := ih (by omega)
    let c (x : A) := p x %ₘ X^(2*2^n)
    have hs : PolyWord T c := (hp.up t.le).transform (modByMonicHom _).toAddMonoidHom
    have hdeg (x) : (c x * b x ^ 2).natDegree < 2*(2*2^n) := by
      have := cut_lt (p x) (show 0 < 2*2^n by positivity)
      have := (hg x).1
      apply natDegree_mul_le.trans_lt
      have := natDegree_pow_le (p := b x) (n := 2)
      unfold c; omega
    obtain ⟨R,r,hr⟩ := poly_product M (ho.trans t.le) hs (poly_square hb) hc hdeg
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    rw [show 4*(2*2^n)-8 = (4*2^n-8) + 2*(2*2^n) by omega,add_mul]
    exact ⟨_,seqProg t r,fun x => (c x * b x ^ 2) %ₘ X^(2*2^n),
      hr.transform (modByMonicHom _).toAddMonoidHom,fun x =>
        ⟨cut_lt _ (by positivity),newton_step _ _ (hg x).2⟩⟩

omit [Algebra B K] [CharP K 2] in
theorem geometric_read (p : K[X]) (a : K) (h : X^d ∣ p*(1-C a*X)-1) :
    ∀ i < d, p.coeff i = a^i := by
  intro i
  induction i with
  | zero =>
    intro hi
    have he := X_pow_dvd_iff.mp h _ hi
    simpa [coeff_zero_eq_eval_zero,sub_eq_zero] using he
  | succ i ih =>
    intro hi
    have he := X_pow_dvd_iff.mp h _ hi
    rw [mul_sub,mul_one,← mul_assoc,coeff_sub,coeff_sub,coeff_mul_X,coeff_mul_C,
      show (1 : K[X]).coeff (i+1) = 0 by rw [coeff_one]; simp,sub_zero,sub_eq_zero] at he
    exact he.trans (by rw [ih (by omega),pow_succ])

end RhoFloor.Track82
