module

public import RhoFloor.Frontier.Track81Dual

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Matrix Finset
open scoped Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] [Fintype I] in
private theorem block_size (d n : ℕ) (hd : 0 < d) (hn : 54*d ≤ n) :
    ∃ K : ℕ, 1 ≤ K ∧ 54*K^2*d ≤ n ∧ n < 216*K^2*d := by
  let K := Nat.sqrt (n / (54*d))
  have hl : K^2 * (54*d) ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hu : n < (K+1)^2 * (54*d) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by rw [sq]; exact Nat.lt_succ_sqrt _)
  have hp : 1 ≤ K := by
    by_contra! h
    rw [show K = 0 by omega] at hu; simp at hu; omega
  refine ⟨K,hp,by linarith only [hl],?_⟩
  have he := Nat.pow_le_pow_left (show K+1 ≤ 2*K by omega) 2
  linarith only [hu,Nat.mul_le_mul_right (54*d) he]

private theorem sign_block [Fintype J] (q : J → Terms I) {L : ℚ} (hl : 1 ≤ L)
    (hc : ∀ j, cost (q j) ≤ L) (K : ℕ) (hk : 1 ≤ K)
    (hn : Fintype.card J = 2*(27*K^2*Fintype.card I)) :
    ∃ A : Finset J, A.card = 27*K^2*Fintype.card I ∧ ∃ s : Cube J,
      ∀ x : Vec I, (∀ i, x i ^ 2 = 1) →
      ∑ j ∈ A, sign (s j) * value (q j) x ≤ 27*L*K*Fintype.card I := by
  choose B E hb hv using fun j => realize id (q j)
  obtain ⟨A,ha,s,hs,hpd⟩ := schedule B E hb hk rfl hn
  refine ⟨A,ha,fun i => decide (s i ≠ 1),fun x hx => ?_⟩
  have he (i) : sign (decide (s i ≠ 1)) = s i := by
    rcases sq_eq_one_iff.mp (hs i) with h|h <;> norm_num [sign,h]
  have hu := qnn hpd.posSemidef x
  have ex : x ⬝ᵥ x = (Fintype.card I : ℚ) := by simp [dotProduct,← sq,hx]
  have hB (i) : x ⬝ᵥ B i *ᵥ x = cost (q i) := (hv i x hx).1
  have hE (i) : x ⬝ᵥ E i *ᵥ x = value (q i) x := (hv i x hx).2
  simp only [reg,signedSum,sub_mulVec,smul_mulVec,add_mulVec,one_mulVec,sum_mulVec,
    dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_sum,smul_eq_mul,ex,hB,hE] at hu
  simp only [he]
  apply (sub_nonneg.mp hu).trans
  have hh := sum_le_sum (s := univ) fun i _ => hc i
  rw [sum_const,card_univ,hn,nsmul_eq_mul] at hh
  have hk' : (1:ℚ) ≤ K := by exact_mod_cast hk
  have hp : (0:ℚ) < K := by positivity
  push_cast at hh
  field_simp
  have hL := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hk' (n := 2))
  linarith only [hh,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℚ) (Fintype.card I)),
    Nat.cast_nonneg (α := ℚ) (Fintype.card I)]

/-- Complete the signing on the complement, keeping the original cost budget.
The induction parameter a is a rational upper bound on the geometric mean. -/
theorem full_sign (q : J → Terms I) {L : ℚ} (hl : 1 ≤ L) (hc : ∀ j, cost (q j) ≤ L)
    (S : Finset J) (a : ℚ) (ha : 0 < a) (hn : (S.card:ℚ) * Fintype.card I ≤ a^2) :
    ∃ s : Cube J, ∀ x : Vec I, (∀ i, x i ^ 2 = 1) →
      ∑ j ∈ S, sign (s j) * value (q j) x ≤ 432 * L * a := by
  classical
  have hL : 0 < L := by linarith
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases hs : 54 * Fintype.card I ≤ S.card
    · obtain ⟨K,hk,hu,hv⟩ := block_size _ _ Fintype.card_pos hs
      obtain ⟨U,hU,he⟩ := exists_subset_card_eq hu
      have he' : Fintype.card U = 2*(27*K^2*Fintype.card I) := by rw [Fintype.card_coe,he]; ring
      obtain ⟨A,hA,t,ht⟩ := sign_block (fun i : U => q i) hl (fun _ => hc _) K hk he'
      let f : U ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
      let B := A.map f
      have hb : B.card = 27*K^2*Fintype.card I := by rw [show B = A.map f from rfl,card_map,hA]
      have hsub : B ⊆ S := by
        intro j hj
        obtain ⟨i,_,rfl⟩ := mem_map.mp hj
        exact hU i.property
      have hd : (S \ B).card = S.card - B.card := card_sdiff_of_subset hsub
      have hbc := card_le_card hsub
      have hl' : 256 * (S \ B).card ≤ 225 * S.card := by
        have hh : S.card < 8 * B.card := by rw [hb]; linarith only [hv]
        omega
      have hsmall : S \ B ⊂ S := by
        refine ⟨sdiff_subset,fun h => ?_⟩
        have hle := card_le_card h
        have hpos : 0 < B.card := by rw [hb]; positivity
        omega
      have hnext : ((S \ B).card:ℚ)*Fintype.card I ≤ (15*a/16)^2 := by
        have hcast : 256*((S \ B).card:ℚ) ≤ 225*S.card := by exact_mod_cast hl'
        linarith only [hn,mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg (α := ℚ) (Fintype.card I))]
      obtain ⟨v,hv'⟩ := ih _ hsmall _ (by positivity) hnext
      let s j := if j ∈ B then Function.extend f t v j else v j
      refine ⟨s,fun x hx => ?_⟩
      rw [← sum_sdiff hsub]
      have eq : ∑ i ∈ B, sign (s i) * value (q i) x =
          ∑ i ∈ A, sign (t i) * value (q i) x := by
        rw [show B = A.map f from rfl,sum_map]
        apply sum_congr rfl
        intro i hi
        simp only [s,ite_eq_left (show f i ∈ B from mem_map.mpr ⟨i,hi,rfl⟩),f.injective.extend_apply]; rfl
      -- Extend just on the selected set to protect the recursive signs.
      have hka : (K:ℚ) * Fintype.card I ≤ a := by
        apply le_of_sq_le_sq _ ha.le
        have hcast : 54*(K:ℚ)^2*Fintype.card I ≤ S.card := by exact_mod_cast hu
        linarith only [hn,mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg (α := ℚ) (Fintype.card I)),
          sq_nonneg ((K:ℚ)*Fintype.card I)]
      rw [eq]
      have bound := ht x hx
      have rest := hv' x hx
      have er : ∑ j ∈ S \ B, sign (s j) * value (q j) x = ∑ j ∈ S \ B, sign (v j) * value (q j) x := by
        apply sum_congr rfl; intro j hj; simp [s,(mem_sdiff.mp hj).2]
      rw [er]
      linarith only [rest,bound,mul_le_mul_of_nonneg_left hka hL.le]
    refine ⟨fun _ => false,fun x hx => ?_⟩
    have e (j) : sign false * value (q j) x ≤ L := by
      rw [show sign false = 1 from rfl,one_mul]
      exact (le_abs_self _).trans ((value_bound _ _ hx).trans (hc j))
    apply (sum_le_sum (s := S) fun j _ => e j).trans
    rw [sum_const,nsmul_eq_mul]
    have hu : (S.card:ℚ) ≤ 8*a := by
      apply le_of_sq_le_sq _ (by positivity)
      have hc' : (S.card:ℚ) < 54*Fintype.card I := by exact_mod_cast (not_le.mp hs)
      linarith only [hn,mul_le_mul_of_nonneg_left hc'.le (Nat.cast_nonneg (α := ℚ) S.card),sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_right hu hL.le,mul_pos hL ha]
