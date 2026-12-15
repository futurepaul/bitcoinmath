module
public import RhoFloor.Frontier.Track82Encoding
@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Polynomial Finset
variable {n r m b : ℕ} {T : Type}

theorem rs_distance {L : ℕ} {K : Type} [Field K] [DecidableEq K] (points : Fin (L) ↪ K)
    (x y : Fin b → K) (hne : x ≠ y) :
    L-b ≤ (univ.filter (fun i => (∑ j, x j * points i ^ j.val) ≠
      ∑ j, y j * points i ^ j.val)).card := by
  classical
  let p : K[X] := ∑ j, C (x j - y j) * Polynomial.X ^ j.val
  have hp : p ≠ 0 := by
    intro he; apply hne; ext j
    have h := congrArg (fun q : K[X] => q.coeff j.val) he
    simpa [-map_sub,p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,sub_eq_zero] using h
  let P (i : Fin (L)) := (∑ j, x j * points i ^ j.val) = ∑ j, y j * points i ^ j.val
  have hdeg : p.natDegree ≤ b := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le ..).trans i.isLt.le
  have h := (root_bound p hp (fun i : Subtype P => points i.val)
    (fun _ _ he => Subtype.ext (points.injective he)) (fun i => by
      simpa [p,eval_finsetSum,sub_mul,sum_sub_distrib,sub_eq_zero] using i.property)).trans hdeg
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [Fintype.card_subtype] at h
  rw [card_univ,Fintype.card_fin] at he
  change L-b ≤ (univ.filter fun i => ¬P i).card
  rw [Nat.sub_le_iff_le_add,add_comm]
  exact he.ge.trans (Nat.add_le_add_right h _)

def highCode {L w d : ℕ} [Fintype T] (idx : T ≃ Fin (Fintype.card T)) (hm : 0 < m) (hsize : Fintype.card T ≤ 2^(m*b))
    (he : L ≤ 2^m) (gv : 2^m * (ball w d).card < 2^w) (hd : 2*r < (L-b)*(d+1)) : TagCode T (L*(w)) r := by
  classical
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2^m := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m hm.ne'
  let index := number ((binaryBasis m hm).toEquiv.trans (bitsIndex m)).toEmbedding
  let pack := (idx.toEmbedding.trans (Fin.castLEEmb
    (show Fintype.card T ≤ Fintype.card K ^ b by rw [hc,← pow_mul]; exact hsize))).trans
    (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) index.symm)).toEmbedding
  let pt := (Fin.castLEEmb (show L ≤ Fintype.card K by rwa [hc])).trans index.symm.toEmbedding
  let inner := greedy (n := w) (r := d) index (by rw [hc]; exact gv)
  let enc := inner.val
  have henc : ∀ i j, i ≠ j → d < dist (enc i) (enc j) := inner.property
  let symb (x : T) (i : Fin (L)) := ∑ j, pack x j * pt i ^ j.val
  let E (x : T) (ij : Fin (L) × Fin (w)) := enc (symb x ij.1) ij.2
  refine ⟨fun x => E x ∘ finProdFinEquiv.symm,?_⟩
  intro x y hxy
  have eq : dist (E x ∘ finProdFinEquiv.symm) (E y ∘ finProdFinEquiv.symm) =
      ∑ i, dist (enc (symb x i)) (enc (symb y i)) := by
    simp only [dist,card_filter,Function.comp_apply]
    rw [← Fintype.sum_prod_type' (fun i j => if enc (symb x i) j ≠ enc (symb y i) j then 1 else (0:ℕ))]
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [eq]
  let s := univ.filter fun i => symb x i ≠ symb y i
  have hcard : L-b ≤ s.card := rs_distance pt _ _ (pack.injective.ne hxy)
  have hs : s.card * (d+1) ≤ ∑ i, dist (enc (symb x i)) (enc (symb y i)) := by
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ s))
    exact sum_le_sum fun i hi => henc _ _ (mem_filter.mp hi).2
  exact hd.trans_le ((Nat.mul_le_mul_right _ hcard).trans hs)

end RhoFloor.Track82
