module

public import RhoFloor.Frontier.Track81Square

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

private theorem scalar_load {m n τ : ℚ} (hm : 0 < m) (hn : 0 < n)
    (hs : 2*τ^2*m^3 ≤ n^2) :
    τ * (τ / (n / m) + τ / (n / m)) ≤ n / m^2 := by
  field_simp; linarith only [hs]

theorem light_control (g : Scale (Fintype.card I) (Fintype.card J))
    (a b c : J → I) (w : J → ℚ) (hw : ∀ i, |w i| ≤ 1)
    (hb : ∀ i, w i ≠ 0 → deg (joint a b) (a i,b i) ≤ g.τ)
    (hc : ∀ i, w i ≠ 0 → deg (joint a c) (a i,c i) ≤ g.τ) :
    Controls g g.budget (Fintype.card J / (1000 : ℚ)) (cubicSum a b c w) := by
  let M := (Fintype.card I : ℚ)
  let N := (Fintype.card J : ℚ)
  have hm : 0 < M := g.hm
  have hn : 0 < N := g.hn
  have ht := g.tpos
  let k v := N/M + deg a v
  have hK : 0 < N/M := by positivity
  have hk (v) : N/M ≤ k v := le_add_of_nonneg_right (deg_nn _ _)
  have hv (v) : deg a v ≤ k v := le_add_of_nonneg_left hK.le
  have hp (v) := hK.trans_le (hk v)
  let A := pairMap b
  let B := pairMap c
  let W := crossWeight a w k
  let U (f : J × J → I × I) v := pile f v (fun e => |W e|)
  let D (v : I × I) := N/M^2 + (U A v + U B v)
  have e (v) : N/M^2 ≤ D v := le_add_of_nonneg_right (add_nonneg
    (pile_nn _ _ (fun _ => abs_nonneg _)) (pile_nn _ _ (fun _ => abs_nonneg _)))
  have hD (v) : 0 < D v := lt_of_lt_of_le (by positivity) (e v)
  have hs : Sparse (network A B W (doubles J) D) g.power g.r := by
    refine network_sparse _ _ _ _ _ g.pos g.small ht g.step hD
      (fun v => le_add_of_nonneg_left (by positivity)) ?_
    intro v j f hf
    apply le_trans _ (e v)
    apply le_trans _ (scalar_load hm hn g.square)
    apply mul_le_mul_of_nonneg_left _ ht.le
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact cross_load a b w k hk hK ht hw hb v j
    exact cross_load a c w k hk hK ht hw hc v j
  have vol : ∑ v, D v ≤ 3*N := by
    simp only [D,U,sum_add_distrib,pile_all,sum_const,card_univ,Fintype.card_prod,
      nsmul_eq_mul,Nat.cast_mul]
    change M*M*(N/M^2) + _ ≤ _
    rw [← sq,mul_div_cancel₀ _ (by positivity)]
    have hh : ∑ e, |W e| ≤ N := cross_volume a w k hv hp hw
    linarith only [hh]
  have htol : 0 < tol := by norm_num [tol]
  obtain ⟨P,hP,hi,h⟩ := network_bound A B W (doubles J) D (k := g.k) hs hD htol
  refine ⟨P,hP,by simpa only [Scale.budget,Scale.power,Fintype.card_prod,Nat.cast_mul,sq] using hi,
    fun s => ⟨(h s).1,fun hlt x => ?_⟩⟩
  let y (v : I × I) := sign (x v.1) * sign (x v.2)
  have hq : 2 * |edgeValue a b c w k s x| ≤ tol * ∑ v, D v :=
    (h s).2 hlt y (by intro v; simp [y,mul_pow,sign_square])
  have hv' : edgeValue a b c w k s x ≤ 2*tol*N := by
    linarith only [hq,le_abs_self (edgeValue a b c w k s x),mul_le_mul_of_nonneg_left vol htol.le,
      mul_pos htol hn]
  have eq : ∑ v, k v = 2*N := by
    simp only [k,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,deg_all]
    change M*(N/M) + N = 2*N
    rw [mul_div_cancel₀ _ hm.ne',two_mul]
  have hsq := kikuchi_square a b c w k hv hp hw s x
  rw [eq] at hsq
  have hM : M ≤ tol * N := by
    unfold tol
    linarith only [show g.τ*M ≤ N from g.linear,mul_le_mul_of_nonneg_right g.large hm.le]
  have hsum := hsq.trans (mul_le_mul_of_nonneg_left (add_le_add hM hv') (by positivity))
  change _ ≤ N / 1000
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  unfold tol at hsum
  linarith only [hsum,sq_nonneg N]

theorem cubic_control (g : Scale (Fintype.card I) (Fintype.card J))
    (a b c : J → I) (w : J → ℚ) (hw : ∀ i, |w i| ≤ 1) :
    Controls g (3*g.budget) (Fintype.card J / (500 : ℚ)) (cubicSum a b c w) := by
  let A i := g.τ ≤ deg (joint a b) (a i,b i)
  let B i := g.τ ≤ deg (joint a c) (a i,c i)
  classical
  let u i := if A i then w i else 0
  let v i := if ¬A i ∧ B i then w i else 0
  let z i := if ¬A i ∧ ¬B i then w i else 0
  obtain ⟨P,hp,ip,ep⟩ := heavy_control g a b c u
    (fun i => by unfold u; split <;> simp [hw]) (fun i hi => by unfold u at hi; split at hi <;> first | assumption | contradiction)
  obtain ⟨Q,hq,iq,eq⟩ := heavy_control g a c b v
    (fun i => by unfold v; split <;> simp [hw]) (by
      intro i hi; unfold v at hi; split at hi
      · exact (show ¬A i ∧ B i from ‹_›).2
      contradiction)
  have hz (i) (hi : z i ≠ 0) : ¬A i ∧ ¬B i := by
    unfold z at hi; split at hi <;> first | assumption | contradiction
  obtain ⟨R,hr,ir,er⟩ := light_control g a b c z
    (fun i => by unfold z; split <;> simp [hw])
    (fun i hi => le_of_not_ge (hz i hi).1) (fun i hi => le_of_not_ge (hz i hi).2)
  refine ⟨fun h => P h + Q h + R h,fun l m n h => ?_,?_,fun s => ?_⟩
  · linarith only [hp l m n h,hq l m n h,hr l m n h]
  · linarith only [ip,iq,ir]
  obtain ⟨p,hp'⟩ := ep s
  obtain ⟨q,hq'⟩ := eq s
  obtain ⟨r,hr'⟩ := er s
  refine ⟨by linarith,fun h x => ?_⟩
  have he : cubicSum a b c w s x =
      cubicSum a b c u s x + cubicSum a c b v s x + cubicSum a b c z s x := by
    unfold cubicSum
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases ha : A i <;> by_cases hb : B i <;> simp only [u,v,z,ha,hb,not_true_eq_false,not_false_eq_true,and_true,and_false,↓reduceIte] <;> ring
  rw [he]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  have he' := add_le_add (add_le_add (hp' (by linarith) x) (hq' (by linarith) x)) (hr' (by linarith) x)
  unfold tol at he'
  linarith only [he',g.hn]
