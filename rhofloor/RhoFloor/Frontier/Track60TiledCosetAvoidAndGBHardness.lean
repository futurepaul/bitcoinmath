module

public import RhoFloor.Frontier.Track57RigidSubspacesAndMixedAvoid

@[expose] public section
namespace RhoFloor.Track60
open Track57 AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor Finset Module
open scoped Matrix
noncomputable section

section Tiles
variable {q k r s : ℕ}

def extractBlock (q k : ℕ) (X : Square (q*k)) (i j : Fin q) : Square k :=
  X.submatrix (fun a => finProdFinEquiv (i,a)) (fun b => finProdFinEquiv (j,b))

def tile (q : ℕ) (B : Square k) : Square (q*k) :=
  B.submatrix (fun i => (finProdFinEquiv.symm i : Fin q × Fin k).2)
    (fun j => (finProdFinEquiv.symm j : Fin q × Fin k).2)

theorem tile_block (B : Square k) (Z : Square (q*k)) (i j : Fin q) :
    extractBlock q k (tile q B + Z) i j = B + extractBlock q k Z i j := by
  ext
  simp only [extractBlock,tile,Matrix.submatrix_apply,Matrix.add_apply,Equiv.symm_apply_apply]

open scoped Classical in
def blockRankCertifier (q k r s : ℕ) (X : Square (q*k)) :=
  s + 1 ≤ #{p : Fin q × Fin q | r < (extractBlock q k X p.1 p.2).rank}

theorem blockRankCertifier_sound {X : Square (q*k)} (h : blockRankCertifier q k r s X) :
    s < matrixRigidity X r := by
  classical
  rw [matrixRigidity_gt_iff]
  intro L hl
  let bad : Finset (Fin (q*k) × Fin (q*k)) := {p | X p.1 p.2 ≠ L p.1 p.2}
  let loc (p : Fin (q*k) × Fin (q*k)) :=
    ((finProdFinEquiv.symm p.1 : Fin q × Fin k).1,(finProdFinEquiv.symm p.2 : Fin q × Fin k).1)
  have he : matHammingDist X L = bad.card := by simp [bad,matHammingDist]
  rw [he]
  apply lt_of_lt_of_le (show s < _ from h)
  apply le_trans _ (card_image_le (s := bad) (f := loc))
  apply card_le_card
  rintro ⟨i,j⟩ hp
  by_contra hn
  have he : extractBlock q k X i j = extractBlock q k L i j := by
    ext a b
    by_contra hh
    exact hn (mem_image.mpr ⟨(finProdFinEquiv (i,a),finProdFinEquiv (j,b)),
      mem_filter.mpr ⟨mem_univ _,hh⟩,by simp only [loc,Equiv.symm_apply_apply]⟩)
  have ht : r < (extractBlock q k X i j).rank := (mem_filter.mp hp).2
  rw [he] at ht
  exact ht.not_ge ((Matrix.rank_submatrix_le L _ _).trans hl)

def RankSeparated (U : Submodule Bit (Square k)) (r : ℕ) :=
  ∀ B ∈ U, B ≠ 0 → 2*r + 1 ≤ B.rank

theorem tiled_gabidulin_space (hk : 2*r+1 ≤ k) :
    let U := LinearMap.range (gabidulin (show 0 < k by omega) (k-2*r))
    finrank Bit U = k*(k-2*r) ∧ RankSeparated U r := by
  intro U
  have h := gabidulin_space (show 0 < k by omega) r
  refine ⟨h.1, fun B hB hn => ?_⟩
  exact (zero_sparse_iff_rank B).mp (by simpa using h.2 B hB hn)

open scoped Classical in
def badTiles {U : Submodule Bit (Square k)} (q r s : ℕ)
    (T : Finset U) (Z : Square (q*k)) :=
  T.filter fun B => ¬blockRankCertifier q k r s (tile q B.val + Z)

theorem blockTiling_doubleCounting_difference_cancellation
    {U : Submodule Bit (Square k)} (hU : RankSeparated U r) (hs : s < q*q)
    (T : Finset U) (Z : Square (q*k)) :
    #(badTiles q r s T Z) ≤ q*q/(q*q-s) := by
  classical
  let low (B : U) (p : Fin q × Fin q) := (B.val + extractBlock q k Z p.1 p.2).rank ≤ r
  let D := badTiles q r s T Z
  have one (p) : #(D.filter fun B => low B p) ≤ 1 := by
    apply card_le_one.mpr
    intro B hb C hc
    have hb' := (mem_filter.mp hb).2
    have hc' := (mem_filter.mp hc).2
    unfold low at hb' hc'
    by_contra h
    have hr := hU _ (U.sub_mem B.property C.property)
      (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))
    have hh := (rank_difference _ _).trans (Nat.add_le_add hb' hc')
    rw [add_sub_add_right_eq_sub] at hh
    omega
  have many (B) (hb : B ∈ D) : q*q-s ≤ #(univ.filter (low B)) := by
    have ha := (mem_filter.mp hb).2
    unfold blockRankCertifier at ha
    simp only [tile_block, Nat.not_le] at ha
    have he := card_filter_add_card_filter_not (s := univ) (low B)
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,low,not_le] at he
    unfold low
    omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < q*q-s)).mpr
  calc
    _ = ∑ _B ∈ D, (q*q-s) := by simp [D]
    _ ≤ ∑ B ∈ D, #(univ.filter (low B)) := sum_le_sum many
    _ = ∑ p, #(D.filter fun B => low B p) := by simp only [card_filter]; rw [sum_comm]
    _ ≤ ∑ _p : Fin q × Fin q, 1 := sum_le_sum fun p _ => one p
    _ = _ := by simp

theorem mixedRigidityGen_sPos_tiled_coset_avoid {M : ℕ}
    (A : Matrix (Fin M) (Fin (q*k) × Fin (q*k)) Bit) (b : Word (Fin M))
    (U : Submodule Bit (Square k)) (hU : RankSeparated U r) (hs : s < q*q)
    (hc : q*q/(q*q-s) * 2^finrank Bit (LinearMap.ker (mixingMap A)) < 2^finrank Bit U) :
    let I := Fin (q*q/(q*q-s) * 2^finrank Bit (LinearMap.ker (mixingMap A))+1)
    Nonempty (I ↪ U) ∧ ∀ e : I ↪ U, ∃ i : I,
      (∀ z : LinearMap.ker (mixingMap A),
        blockRankCertifier q k r s (tile q (e i).val + z.val)) ∧
      (∀ z : LinearMap.ker (mixingMap A), s < matrixRigidity (tile q (e i).val + z.val) r) ∧
      ∀ (L : Matrix (Fin (q*k)) (Fin r) Bit) (R : Matrix (Fin r) (Fin (q*k)) Bit)
        (S : Square (q*k)), matrixSparsity S ≤ s →
        A *ᵥ (L*R + S).vec + b ≠ A *ᵥ (tile q (e i).val).vec + b := by
  classical
  intro I
  let K := LinearMap.ker (mixingMap A)
  have he : Fintype.card I ≤ Fintype.card U := by
    unfold I
    rw [Fintype.card_fin,Module.card_eq_pow_finrank (K := Bit),show Fintype.card Bit = 2 from ZMod.card 2]
    exact hc
  refine ⟨Function.Embedding.nonempty_of_card_le he, fun e => ?_⟩
  let T := univ.map e
  let bad (z : K) := badTiles q r s T z.val
  have hlt : #(univ.biUnion bad) < T.card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum fun z _ =>
      blockTiling_doubleCounting_difference_cancellation hU hs T z.val)
    rw [sum_const, card_univ, smul_eq_mul, Module.card_eq_pow_finrank (K := Bit),
      show Fintype.card Bit = 2 from ZMod.card 2, mul_comm]
    unfold T I K
    rw [card_map,card_univ,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨B,hB,hgood⟩ := not_subset.mp (mt card_le_card hlt.not_ge)
  obtain ⟨i,_,rfl⟩ := mem_map.mp hB
  have hg (z : K) : blockRankCertifier q k r s (tile q (e i).val + z.val) := by
    by_contra hn
    exact hgood (mem_biUnion.mpr ⟨z,mem_univ _,mem_filter.mpr ⟨hB,hn⟩⟩)
  refine ⟨i,hg,fun z => blockRankCertifier_sound (hg z),?_⟩
  apply mixed_of_coset (mixingMap A) b (tile q (e i).val)
  intro z L hL
  have h := (matrixRigidity_gt_iff _ _ _).mp (blockRankCertifier_sound (hg z))
    L ((hasRankLe_iff_rank_le _ _).mp hL)
  rw [show matrixHammingDist (tile q (e i).val + z.val) L = matHammingDist (tile q (e i).val + z.val) L by
    unfold matrixHammingDist matHammingDist; apply congrArg Finset.card; ext; simp only [mem_filter]]
  exact h
/-- Direct application to the degree-bounded linearized polynomials of Track 57. -/
theorem gabidulin_tiled_avoid {M : ℕ} (hk : 2*r+1 ≤ k) (hs : s < q*q)
    (A : Matrix (Fin M) (Fin (q*k) × Fin (q*k)) Bit) (b : Word (Fin M))
    (hc : q*q/(q*q-s) * 2^finrank Bit (LinearMap.ker (mixingMap A)) < 2^(k*(k-2*r))) :
    ∃ c : Fin (k-2*r) → GaloisField 2 k,
      let B := gabidulin (show 0 < k by omega) (k-2*r) c
      (∀ z : LinearMap.ker (mixingMap A), s < matrixRigidity (tile q B + z.val) r) ∧
      AvoidMixed (mixingMap A) b r s (A *ᵥ (tile q B).vec + b) := by
  have hg := tiled_gabidulin_space hk
  let U := LinearMap.range (gabidulin (show 0 < k by omega) (k-2*r))
  obtain ⟨⟨e⟩,he⟩ := mixedRigidityGen_sPos_tiled_coset_avoid A b U hg.2 hs
    (by rw [show finrank Bit U = _ from hg.1]; exact hc)
  obtain ⟨i,_,hr,ha⟩ := he e
  obtain ⟨c,hc⟩ := (e i).property
  refine ⟨c,?_⟩
  dsimp only
  rw [hc]
  exact ⟨hr,ha⟩
end Tiles

section Switching
variable {n : ℕ}

abbrev Twice (n : ℕ) := Fin n × Fin 2

def X_M (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Twice n) (Twice n) Bit :=
  fun i j => if (i.2 = j.2 ↔ M i.1 j.1 = 1) then 1 else 0

def switching (M : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℤ) :=
  ∑ i, ∑ j, a i * M i j * b j

def polarity (a : Bool) : ℤ := if a then 1 else -1

def galeBerlekamp (M : Matrix (Fin n) (Fin n) ℤ) :=
  univ.sup' univ_nonempty fun p : (Fin n → Bool) × (Fin n → Bool) =>
    switching M (polarity ∘ p.1) (polarity ∘ p.2)

private def bitZ (x : Bit) : ℤ := if x = 0 then 0 else 1
private def diff (u : Twice n → Bit) (i : Fin n) := bitZ (u (i,0)) - bitZ (u (i,1))

private theorem four_cost (z : ℤ) (hz : z = 1 ∨ z = -1) (u v : Fin 2 → Bit) :
    (∑ a, ∑ b, if (if (a = b ↔ z = 1) then (1:Bit) else 0) ≠ u a * v b
      then (1:ℤ) else 0) =
    2 - (bitZ (u 0) - bitZ (u 1)) * z * (bitZ (v 0) - bitZ (v 1)) := by
  rcases hz with rfl|rfl <;> simp only [Fin.sum_univ_two] <;>
    generalize u 0 = a, u 1 = b, v 0 = c, v 1 = d <;> revert a b c d <;> decide

private theorem rect_cost (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j, M i j = 1 ∨ M i j = -1)
    (u v : Twice n → Bit) :
    (matHammingDist (X_M M) (Matrix.vecMulVec u v) : ℤ) =
      2*(n:ℤ)^2 - switching M (diff u) (diff v) := by
  have hd : matHammingDist (X_M M) (Matrix.vecMulVec u v) =
      #{p : Twice n × Twice n | X_M M p.1 p.2 ≠ u p.1 * v p.2} := by
    unfold matHammingDist; apply congrArg Finset.card; ext; simp only [mem_filter]; rfl
  rw [hd, card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Fintype.sum_prod_type]
  trans ∑ i, ∑ j, (2 - diff u i * M i j * diff v j)
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => four_cost _ (h i j) (fun a => u (i,a)) (fun b => v (j,b))
  · simp [sum_sub_distrib,switching]; ring

private theorem round_bit (x y : Bit) (z : ℤ) :
    (bitZ x - bitZ y) * z ≤ polarity (decide (0 ≤ z)) * z := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    by_cases h : 0 ≤ z <;> simp [bitZ,polarity,h] <;> omega

private theorem corners (M : Matrix (Fin n) (Fin n) ℤ) (u v : Twice n → Bit) :
    switching M (diff u) (diff v) ≤ galeBerlekamp M := by
  let a (i) := decide (0 ≤ ∑ j, M i j * diff v j)
  let b (j) := decide (0 ≤ ∑ i, polarity (a i) * M i j)
  apply le_trans _ (le_sup' _ (mem_univ (a,b)))
  change _ ≤ switching M (polarity ∘ a) (polarity ∘ b)
  trans switching M (polarity ∘ a) (diff v)
  · refine sum_le_sum fun i _ => ?_
    simpa only [mul_sum, ← mul_assoc, diff, a, Function.comp_apply] using round_bit (u (i,0)) (u (i,1)) (∑ j, M i j * diff v j)
  · unfold switching
    rw [sum_comm, sum_comm (f := fun i j => (polarity ∘ a) i * M i j * (polarity ∘ b) j)]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul, ← sum_mul,mul_comm,mul_comm _ ((polarity ∘ b) j)]
    exact round_bit _ _ _

private theorem factor_rect (L : Matrix (Twice n) (Twice n) Bit) (h : L.rank ≤ 1) :
    ∃ u v, L = Matrix.vecMulVec u v := by
  let e : Twice n ≃ Fin (n*2) := finProdFinEquiv
  have hh : (L.submatrix e.symm e.symm).rank ≤ 1 := by rw [rank_submatrix_equiv]; exact h
  obtain ⟨U,V,he⟩ := (hasRankLe_iff_rank_le _ _).mpr hh
  refine ⟨fun i => U (e i) 0, fun j => V 0 (e j), ?_⟩
  ext i j
  simpa [Matrix.vecMulVec, Matrix.mul_apply] using
    congrArg (fun A : Square (n*2) => A (e i) (e j)) he

theorem galeBerlekamp_eq_rank1_f2_rigidity (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (matrixRigidity (X_M M) 1 : ℤ) = 2*(n:ℤ)^2 - galeBerlekamp M := by
  classical
  apply le_antisymm
  · rw [le_sub_comm]
    refine sup'_le _ _ fun ⟨a,b⟩ _ => ?_
    let lift (x : Fin n → Bool) (i : Twice n) : Bit :=
      if (i.2 = 0 ↔ x i.1 = true) then 1 else 0
    have hl (x : Fin n → Bool) : diff (lift x) = polarity ∘ x := by
      funext i
      cases hx : x i <;> simp [diff,lift,bitZ,polarity,hx]
    have hh : (matrixRigidity (X_M M) 1 : ℤ) ≤
        matHammingDist (X_M M) (Matrix.vecMulVec (lift a) (lift b)) :=
      Int.ofNat_le.mpr (matrixRigidity_le_of_rank_le (Matrix.rank_vecMulVec_le _ _))
    rw [rect_cost M h,hl,hl] at hh
    exact le_sub_comm.mp hh
  · obtain ⟨L,hl,hd⟩ : ∃ L, Matrix.rank L ≤ 1 ∧ matHammingDist (X_M M) L ≤ matrixRigidity (X_M M) 1 := by
      by_contra! hn
      exact (lt_irrefl _) ((matrixRigidity_gt_iff (X_M M) 1 _).mpr hn)
    obtain ⟨u,v,rfl⟩ := factor_rect L hl
    have hh : matHammingDist (X_M M) (Matrix.vecMulVec u v) ≤ matrixRigidity (X_M M) 1 := by exact hd
    apply le_trans _ (Int.ofNat_le.mpr hh)
    rw [rect_cost M h]
    exact sub_le_sub_left (corners M u v) _
end Switching
end
end RhoFloor.Track60
