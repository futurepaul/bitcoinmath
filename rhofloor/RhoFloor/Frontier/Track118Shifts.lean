module
public import RhoFloor.Frontier.Track116Tails
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Track105
variable {F : Type} [Field F]

theorem tower_start : ∀ x : Bit, x^2+x ≠ 1 := by decide

def extensionSquare (c : F) (v : F × F) := (v.1^2+c*v.2^2,v.2^2)

theorem tower_step [CharP F 2] (c : F) (outside : ∀ x : F, x^2+x ≠ c) :
    (∀ x : F, x^2+x+c ≠ 0) ∧
      ∀ v : F × F, extensionSquare c v + v ≠ (0,c) := by
  constructor
  · intro x h
    apply outside x
    rw [← neg_eq_iff_add_eq_zero.mpr h,CharTwo.neg_eq]
  exact fun v h => outside v.2 (congrArg Prod.snd h)

theorem field_bias [Fintype F] (P : Polynomial F) (ne : P ≠ 0)
    (sign : F → ℝ) (fair : ∑ v, sign v = 0) (unit : sign 0 = 1)
    (a : ℕ) (width : P.natDegree*2^a ≤ Fintype.card F) :
    (∑ u, ∑ v, sign (v*P.eval u))*2^a ≤ (Fintype.card F:ℝ)^2 := by
  let R := univ.filter fun x => P.eval x = 0
  have sub : R ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ne]
    exact (mem_filter.mp hx).2
  have lim := (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans P.card_roots')
  have eq (u : F) : (∑ v, sign (v*P.eval u)) =
      if P.eval u = 0 then (Fintype.card F:ℝ) else 0 := by
    split
    · rename_i h; simp [h,unit]
    rename_i h
    exact (Equiv.sum_comp (Equiv.mulRight₀ _ h) sign).trans fair
  rw [sum_congr rfl (fun u _ => eq u),← sum_filter,sum_const,nsmul_eq_mul]
  have h : (#R:ℝ)*2^a ≤ Fintype.card F := by
    exact_mod_cast (Nat.mul_le_mul_right _ lim).trans width
  change (#R:ℝ)*_*_ ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card F))]

theorem fourier_shift {I : Type} [Fintype I] (ρ ε : ℝ) (energy bias : I → ℝ)
    (non : ∀ i, 0 ≤ energy i) (small : ∀ i, bias i ≤ ε) (pos : 0 ≤ ε)
    (parseval : (∑ i, energy i) ≤ ρ) (density : ρ ≤ ε) (lo : 0 ≤ ρ) :
    ρ^2 + (∑ i, energy i * bias i) ≤ 2*ε^2 := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (small i) (non i)
  rw [← sum_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right parseval pos]

def accuracy (i : ℕ) := 1+2^(i+1)

theorem shift_exponent (i : ℕ) : accuracy (i+1)+1 = 2*accuracy i := by
  unfold accuracy; rw [pow_succ 2 (i+1)]; omega

theorem rounds_bound (k r : ℕ) (least : ∀ i < r, accuracy i ≤ k) : 2^r ≤ k+1 := by
  cases r with
  | zero => simp
  | succ r =>
    have := least r (by omega)
    unfold accuracy at this
    omega

theorem shift_seeds (k r : ℕ) (least : ∀ i < r, accuracy i ≤ k) (done : k < accuracy r)
    (w : ℕ → ℕ) (rounding : ∀ i < r, w i ≤ 2*(accuracy i+Nat.clog 2 k)) :
    (∑ i ∈ range r, 2*w i) ≤ 48*(k+1) := by
  have logk : Nat.clog 2 k ≤ r+2 := Nat.clog_le_of_le_pow (by
    unfold accuracy at done; rw [pow_succ 2 (r+1)]; omega)
  have square (i : ℕ) : (i+2)^2 ≤ 8*2^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      by_cases t : i = 0
      · subst i; decide
      rw [pow_succ 2]
      nlinarith [show 1 ≤ i by omega]
  have geom (n : ℕ) : (∑ i ∈ range n, 2^(i+1)) + 2 = 2^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ 2 (n+1)]; omega
  have bound (i) (hi : i ∈ range r) : 2*w i ≤ 4*(r+3)+4*2^(i+1) := by
    have := rounding i (mem_range.mp hi)
    unfold accuracy at this; omega
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum]
  have e := geom r
  rw [pow_succ] at e
  nlinarith [square r,rounds_bound k r least]

theorem quantified_bits (b k r seeds : ℕ) (le : k ≤ b) (rounds : r ≤ k+1)
    (size : seeds ≤ 48*(k+1)) :
    ((b+k)+k+seeds)+k+(b+r) ≤ 54*(b+1) := by omega

variable {G : Type} [AddCommGroup G] [DecidableEq G]
def extend (s : Finset G) (v : G) := s ∪ s.image (· + v)
def translates (s : Finset G) : List G → Finset G
  | [] => s
  | v::vs => translates (extend s v) vs

theorem translate_cost (s : Finset G) (vs : List G) : #(translates s vs) ≤ #s*2^vs.length := by
  induction vs generalizing s with
  | nil => simp [translates]
  | cons v vs ih =>
    have le : #(extend s v) ≤ #s*2 :=
      (card_union_le ..).trans (by have := card_image_le (s := s) (f := (· + v)); omega)
    rw [translates,List.length_cons,pow_succ',← mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_right _ le)

theorem covering_shifts [Fintype G] (k r : ℕ)
    (s : Finset G) (initial : #(univ \ s)*8 ≤ 2^k)
    (choices : ℕ → Finset G) (done : k < accuracy r)
    (bias : ∀ i < r, ∀ t : Finset G, #(univ \ t)*2^accuracy i ≤ 2^k →
      ∃ v ∈ choices i, #(univ \ extend t v)*2^accuracy (i+1) ≤ 2^k) :
    ∃ vs : List G, vs.length = r ∧ (∀ j : Fin vs.length, vs.get j ∈ choices j.val) ∧
      translates s vs = univ := by
  have build (n : ℕ) (le : n ≤ r) :
      ∃ vs : List G, vs.length = n ∧ (∀ j : Fin vs.length, vs.get j ∈ choices j.val) ∧
        #(univ \ translates s vs)*2^accuracy n ≤ 2^k := by
    induction n with
    | zero => exact ⟨[],rfl,by simp,initial⟩
    | succ n ih =>
      obtain ⟨vs,len,good,ok⟩ := ih (by omega)
      obtain ⟨v,mem,next⟩ := bias n le _ ok
      have eq (t : Finset G) (l : List G) :
          translates t (l++[v]) = extend (translates t l) v := by
        induction l generalizing t <;> simp_all only [List.nil_append,translates,List.cons_append]
      refine ⟨vs++[v],by simp [len],?_,by rw [eq]; exact next⟩
      intro j
      by_cases h : j.val < vs.length
      · simpa only [List.get_eq_getElem,List.getElem_append_left h] using good ⟨_,h⟩
      have u := j.isLt
      simp at u
      have e : j.val = vs.length := by omega
      simpa [List.get_eq_getElem,e,len] using mem
  obtain ⟨vs,len,good,ok⟩ := build r le_rfl
  refine ⟨vs,len,good,?_⟩
  apply eq_univ_iff_forall.mpr
  intro x
  by_contra no
  have pos := card_pos.mpr (show (univ \ translates s vs).Nonempty from ⟨x,by simp [no]⟩)
  have c := (Nat.le_mul_of_pos_left _ pos).trans ok
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) done).not_ge c

end RhoFloor.Track118
