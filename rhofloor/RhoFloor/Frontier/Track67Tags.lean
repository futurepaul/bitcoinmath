module

public import RhoFloor.Frontier.Track67Moore
public import RhoFloor.Frontier.Track67Tower
public import Mathlib.Data.Nat.Log

/-!
# Short binary tags with guaranteed decoding radius

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {n r m b : ℕ} {I T : Type}

def ball (n r : ℕ) := univ.filter fun s : Finset (Fin n) => s.card ≤ r

theorem ball_bound (n r a : ℕ) (ha : 1 ≤ a) :
    (ball n r).card * a^n ≤ a^r * (1+a)^n := by
  have iden : (1+a)^n = ∑ s : Finset (Fin n), a^(n-s.card) := by
    simpa [card_sdiff_of_subset,subset_univ] using
      prod_add (fun _ : Fin n => (1:ℕ)) (fun _ => a) univ
  rw [iden, mul_sum, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (ball n r)))
  apply sum_le_sum
  intro s hs
  have h := (mem_filter.mp hs).2
  rw [← pow_add]
  exact Nat.pow_le_pow_right ha (by omega)

def dist [Fintype I] (x y : Word I) := (univ.filter fun i => x i ≠ y i).card

theorem dist_symm [Fintype I] (x y : Word I) : dist x y = dist y x := by
  simp [dist,ne_comm]

theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem neighbors (x : Cube n) :
    (univ.filter fun y => dist x y ≤ r).card ≤ (ball n r).card := by
  let f (y : Cube n) := univ.filter fun i => x i ≠ y i
  have inj : Function.Injective f := by
    intro y z he
    ext i
    have h : x i ≠ y i ↔ x i ≠ z i := by
      simpa [f] using (show i ∈ f y ↔ i ∈ f z by rw [he])
    exact (show ∀ a b c : B, (a ≠ b ↔ a ≠ c) → b = c by decide) _ _ _ h
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro s hs
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩

def number {A : Type} [Fintype A] {q : ℕ} (key : A ↪ Fin q) : A ≃ Fin (Fintype.card A) :=
  let _ := LinearOrder.lift' key key.injective
  (Fintype.orderIsoFinOfCardEq A rfl).symm.toEquiv

def ordered {A D : Type} [Fintype A] [Fintype D] {q u : ℕ}
    (a : A ↪ Fin q) (d : D ↪ Fin u) (h : Fintype.card A ≤ Fintype.card D) : A ↪ D :=
  ((number a).toEmbedding.trans (Fin.castLEEmb h)).trans (number d).symm.toEmbedding

def bitsIndex (n : ℕ) : Cube n ≃ Fin (2^n) := finFunctionFinEquiv

def setIndex (n : ℕ) : Finset (Fin n) ↪ Fin (2^n) where
  toFun s := bitsIndex n (fun i => if i ∈ s then 1 else 0)
  inj' := by
    intro s t he
    have h := (bitsIndex n).injective he
    ext i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hs,ht] <;> simpa [hs,ht] using congrFun h i

def pairIndex {A D : Type} {q u : ℕ} (a : A ↪ Fin q) (d : D ↪ Fin u) : A × D ↪ Fin (q*u) :=
  (a.prodMap d).trans finProdFinEquiv.toEmbedding

/-- Scan binary words in numeric order, retaining a word if no previous
word lies in its forbidden ball. -/
def scan (r : ℕ) : List (Cube n) → Finset (Cube n)
  | [] => ∅
  | x :: xs =>
    let s := scan r xs
    if ∀ y ∈ s, r < dist y x then insert x s else s

theorem scan_spec (l : List (Cube n)) (r : ℕ) :
    (∀ x ∈ scan r l, ∀ y ∈ scan r l, x ≠ y → r < dist x y) ∧
    ∀ x ∈ l, ∃ y ∈ scan r l, dist y x ≤ r := by
  induction l with
  | nil => simp [scan]
  | cons x l ih =>
    obtain ⟨ha,hb⟩ := ih
    rw [scan]
    split
    · next h =>
      constructor
      · intro a ha' b hb' hn
        rcases mem_insert.mp ha' with rfl|hu <;> rcases mem_insert.mp hb' with he|hv
        · exact (hn he.symm).elim
        · rw [dist_symm]; exact h _ hv
        · rw [he]; exact h _ hu
        · exact ha _ hu _ hv hn
      · intro a h'
        rcases List.mem_cons.mp h' with rfl|hl
        · exact ⟨_,mem_insert_self ..,by simp [dist]⟩
        obtain ⟨y,hy,he⟩ := hb _ hl
        exact ⟨y,mem_insert_of_mem hy,he⟩
    · next h =>
      push Not at h
      exact ⟨ha,fun a h' => (List.mem_cons.mp h').elim (fun he => he.symm ▸ h) (hb _)⟩

def greedy [Fintype T] (idx : T ≃ Fin (Fintype.card T))
    (h : Fintype.card T * (ball n r).card < 2^n) :
    { f : T → Cube n // ∀ i j, i ≠ j → r < dist (f i) (f j) } := by
  let l := ((List.finRange (2^n)).reverse.map (bitsIndex n).symm)
  let s := scan r l
  let bad (x : Cube n) := univ.filter fun y => dist x y ≤ r
  have hc : Fintype.card T ≤ Fintype.card ↥s := by
    rw [Fintype.card_coe]
    by_contra! hlt
    have hsize : (s.biUnion bad).card < (univ : Finset (Cube n)).card := by
      rw [card_univ,cube_card]
      refine card_biUnion_le.trans_lt ((sum_le_sum fun x _ => neighbors (r := r) x).trans_lt ?_)
      rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hlt.le).trans_lt h
    obtain ⟨z,hz⟩ := exists_mem_notMem_of_card_lt_card hsize
    have hm : z ∈ l := List.mem_map.mpr ⟨bitsIndex n z,by simp,(bitsIndex n).symm_apply_apply _⟩
    obtain ⟨y,hy,he⟩ := (scan_spec l r).2 z hm
    exact hz.2 (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  let e := ordered idx.toEmbedding ((Function.Embedding.subtype (· ∈ s)).trans
    (bitsIndex n).toEmbedding) hc
  exact ⟨fun i => e i, fun i j hne => (scan_spec l r).1 _ (e i).2 _ (e j).2
    (fun he => hne (e.injective (Subtype.ext he)))⟩

theorem inner_bound (m : ℕ) (hm : 0 < m) :
    2^m * (ball (4*m) (m/2)).card < 2^(4*m) := by
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℕ) ≤ 4^(4*m))
  rw [mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (ball_bound _ _ 4 (by decide)))
  have h : 4^(m/2) ≤ 2^m := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
  exact Nat.pow_lt_pow_left (by decide) hm.ne'

open Polynomial

theorem outer_distance {K : Type} [Field K] [DecidableEq K] (points : Fin (2*b) ↪ K)
    (x y : Fin b → K) (hne : x ≠ y) :
    b ≤ (univ.filter (fun i => (∑ j, x j * points i ^ j.val) ≠
      ∑ j, y j * points i ^ j.val)).card := by
  classical
  let p : K[X] := ∑ j, C (x j - y j) * Polynomial.X ^ j.val
  have hp : p ≠ 0 := by
    intro he; apply hne; ext j
    have h := congrArg (fun q : K[X] => q.coeff j.val) he
    simpa [-map_sub,p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,sub_eq_zero] using h
  let P (i : Fin (2*b)) := (∑ j, x j * points i ^ j.val) = ∑ j, y j * points i ^ j.val
  have hdeg : p.natDegree ≤ b := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le ..).trans i.isLt.le
  have h := (root_bound p hp (fun i : Subtype P => points i.val)
    (fun _ _ he => Subtype.ext (points.injective he)) (fun i => by
      simpa [p,eval_finsetSum,sub_mul,sum_sub_distrib,sub_eq_zero] using i.property)).trans hdeg
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [Fintype.card_subtype] at h
  rw [card_univ,Fintype.card_fin] at he
  change b ≤ (univ.filter fun i => ¬P i).card
  exact Nat.le_of_add_le_add_left (a := b) (((he.trans (two_mul b)).ge.trans (Nat.add_le_add_right h _)))

structure TagCode (T : Type) (t r : ℕ) where
  encode : T → Cube t
  far : ∀ x y, x ≠ y → 2*r < dist (encode x) (encode y)

def concat_code [Fintype T] (stage : Stage m) (idx : T ≃ Fin (Fintype.card T)) (hm : 0 < m) (hsize : Fintype.card T ≤ 2^(m*b))
    (he : 2*b ≤ 2^m) (hd : 4*r < m*b) : TagCode T (2*b*(4*m)) r := by
  classical
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2^m := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m hm.ne'
  let index := number (stage.bits.toEquiv.trans (bitsIndex m)).toEmbedding
  let pack := (idx.toEmbedding.trans (Fin.castLEEmb
    (show Fintype.card T ≤ Fintype.card K ^ b by rw [hc,← pow_mul]; exact hsize))).trans
    (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) index.symm)).toEmbedding
  let pt := (Fin.castLEEmb (show 2*b ≤ Fintype.card K by rwa [hc])).trans index.symm.toEmbedding
  let inner := greedy (n := 4*m) (r := m/2) index (by rw [hc]; exact inner_bound m hm)
  let enc := inner.val
  have henc : ∀ i j, i ≠ j → m/2 < dist (enc i) (enc j) := inner.property
  let symb (x : T) (i : Fin (2*b)) := ∑ j, pack x j * pt i ^ j.val
  let E (x : T) (ij : Fin (2*b) × Fin (4*m)) := enc (symb x ij.1) ij.2
  refine ⟨fun x => E x ∘ finProdFinEquiv.symm,?_⟩
  intro x y hxy
  have eq : dist (E x ∘ finProdFinEquiv.symm) (E y ∘ finProdFinEquiv.symm) =
      ∑ i, dist (enc (symb x i)) (enc (symb y i)) := by
    simp only [dist,card_filter,Function.comp_apply]
    rw [← Fintype.sum_prod_type' (fun i j => if enc (symb x i) j ≠ enc (symb y i) j then 1 else (0:ℕ))]
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [eq]
  let s := univ.filter fun i => symb x i ≠ symb y i
  have hcard : b ≤ s.card := outer_distance pt _ _ (pack.injective.ne hxy)
  have hs : s.card * (m/2+1) ≤ ∑ i, dist (enc (symb x i)) (enc (symb y i)) := by
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ s))
    exact sum_le_sum fun i hi => henc _ _ (mem_filter.mp hi).2
  have hmul := Nat.mul_le_mul hcard (show m ≤ 2*(m/2+1) by omega)
  rw [← mul_assoc,mul_comm s.card 2,mul_assoc,mul_comm b m] at hmul
  omega

end RhoFloor.Track67
