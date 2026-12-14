module

public import RhoFloor.Frontier.Track52Dense

/-! Transfer of homogeneous minor identities to smaller rectangles using a coefficient pairing.
Apply the resulting identities in the quotient by the minor ideal. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open Reduction SFPoly

variable {m n k : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def pairing (φ : R →+* S) (w : Edges m n → S) : SFPoly R m n →+ S where
  toFun f := ∑ E, φ (coeff E f) * w E
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul,sum_add_distrib]

lemma pair_term (φ : R →+* S) (w : Edges m n → S) (E : Edges m n) (c : R) :
    pairing φ w (term E c) = φ c * w E := by
  change ∑ F, φ (coeff F (term E c)) * w F = _
  rw [sum_eq_single E]
  · simp [coeff_term]
  · intro F _ hf; simp [coeff_term,hf]
  · simp

lemma annihilate (L : SFPoly R m n →+ S)
    (h : ∀ E c (u : Fin (k+1) ↪ Fin m) (v : Fin (k+1) ↪ Fin n),
      L (term E c * sfMinor R u v) = 0)
    {f : SFPoly R m n} (hf : f ∈ sfMinorIdeal R m n k) : L f = 0 := by
  suffices ∀ x, x ∈ sfMinorIdeal R m n k → ∀ a, L (a*x) = 0 by
    simpa using this f hf 1
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,v,rfl⟩ := hx
    intro a
    rw [← decomp a]
    erw [sum_mul,map_sum]
    exact sum_eq_zero fun _ _ => h ..
  | zero => simp
  | add _ _ _ _ hx hy => intro a; rw [mul_add,map_add,hx,hy,zero_add]
  | smul _ _ _ ih => intro a; rw [smul_eq_mul,← mul_assoc,ih]

lemma apply_minor (L : SFPoly R m n →+ S) (E : Edges m n) (c : R)
    (u : Fin (k+1) ↪ Fin m) (v : Fin (k+1) ↪ Fin n) :
    L (term E c * sfMinor R u v) = ∑ σ : Equiv.Perm (Fin (k+1)), Equiv.Perm.sign σ •
      L (term E c * ∏ l, sfX R (u (σ l)) (v l)) := by
  unfold sfMinor minor
  rw [Matrix.det_apply,mul_sum,map_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, mul_smul_comm, map_zsmul]

private lemma mon_eval (φ : R →+* S) (X : Fin m → Fin n → S) (hn : NilSq X)
    (p : S) (d : ℕ) (E : Edges m n) (c : R) {I : Type*} (s : Finset I)
    (u : I → Fin m) (v : I → Fin n) :
    pairing φ (fun F => if F.card = d then p * mono X F else 0)
      (term E c * ∏ i ∈ s, sfX R (u i) (v i)) =
    if E.card+s.card = d then φ c * (p * mono X E * ∏ i ∈ s, X (u i) (v i)) else 0 := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty => simp [pair_term,mul_ite]
  | @insert a s ha ih =>
    rw [prod_insert ha,← mul_assoc,sfX,sfMonomial,term_mul,mul_one,card_insert_of_notMem ha,prod_insert ha]
    by_cases he : (u a,v a) ∈ E
    · have hh : mono X E * X (u a) (v a) = 0 := by
        unfold mono
        rw [← prod_erase_mul _ _ he,mul_assoc,hn,mul_zero]
      simp only [disjoint_singleton_right,he,not_true_eq_false,ite_false,zero_mul,map_zero]
      rw [← mul_assoc (p * mono X E), mul_assoc p,hh,mul_zero,zero_mul,mul_zero,ite_self]
    · simp only [disjoint_singleton_right,he,not_false_eq_true,ite_true]
      rw [ih,card_union_of_disjoint (disjoint_singleton_right.mpr he),card_singleton,
        show E.card+1+s.card = E.card+(s.card+1) by omega]
      have hh : mono X (E ∪ {(u a,v a)}) = mono X E * X (u a) (v a) := by
        unfold mono; rw [prod_union (disjoint_singleton_right.mpr he),prod_singleton]
      rw [hh]; simp only [mul_assoc]

private lemma zero_from_top (φ : R →+* S) (X : Fin m → Fin n → S) (hn : NilSq X)
    (ht : SFTop R m n k) (p : S) (E : Edges m n) (hd : k*n < E.card)
    (h : Test X univ univ k E.card p) : p * mono X E = 0 := by
  let L := pairing φ (fun F : Edges m n => if F.card = E.card then p * mono X F else 0)
  have hz : L (sfMonomial R E) = 0 := by
    refine annihilate L ?_ (ht E hd)
    intro Q c u v
    rw [apply_minor]
    unfold L
    simp only [mon_eval φ X hn,card_univ,Fintype.card_fin]
    by_cases he : Q.card+(k+1) = E.card
    · have hh := h _ _ (word_of X (show Q ⊆ univ ×ˢ univ by simp)) he u v
        (fun _ => mem_univ _) (fun _ => mem_univ _)
      have heq := congrArg (φ c * ·) hh
      unfold minor at heq
      rw [Matrix.det_apply,mul_sum,mul_sum,mul_zero] at heq
      simpa only [he,ite_true,Matrix.of_apply,Units.smul_def,mul_smul_comm] using heq
    · simp [he]
  simpa [L,sfMonomial,pair_term] using hz

lemma sf_restrict {I J : Type*} [DecidableEq I] [DecidableEq J] {A : Finset I} {B : Finset J}
    (φ : R →+* S) (X : I → J → S) (hn : NilSq X)
    (ha : A.card = m) (hb : B.card = n) (ht : SFTop R m n k) : Top X A B k := by
  let f := (Finset.equivFinOfCardEq ha).symm
  let g := (Finset.equivFinOfCardEq hb).symm
  let u (i : Fin m) := (f i).val
  let v (j : Fin n) := (g j).val
  let b (z : Fin m × Fin n) := (u z.1,v z.2)
  have hi : Function.Injective b := fun _ _ h =>
    Prod.ext (f.injective (Subtype.ext (congrArg Prod.fst h)))
      (g.injective (Subtype.ext (congrArg Prod.snd h)))
  let Y (i : Fin m) (j : Fin n) := X (u i) (v j)
  rintro p d x hd (rfl|⟨E,he,rfl,rfl⟩) h
  · rw [mul_zero]
  let F := univ.filter (fun z => b z ∈ E)
  have hF : F.image b = E := by
    ext z
    constructor
    · intro hz; obtain ⟨a,ha',rfl⟩ := mem_image.mp hz; exact (mem_filter.mp ha').2
    · intro hz
      obtain ⟨ha',hb'⟩ := mem_product.mp (he hz)
      obtain ⟨i,hi'⟩ := f.surjective ⟨z.1,ha'⟩
      obtain ⟨j,hj'⟩ := g.surjective ⟨z.2,hb'⟩
      have he' : b (i,j) = z := by simp [b,u,v,hi',hj']
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,he' ▸ hz⟩,he'⟩
  have hc : F.card = E.card := by rw [← hF,card_image_of_injective _ hi]
  have hxy : mono X E = mono Y F := by
    rw [← hF]; exact prod_image hi.injOn
  rw [hxy]
  refine zero_from_top φ Y (fun _ _ => hn ..) ht p F (by rwa [hc,← hb]) ?_
  rintro q z (rfl|⟨Q,_,rfl,rfl⟩) hq a c _ _
  · simp
  have hh : Word X A B Q.card (mono Y Q) :=
    word_prod hn Q (fun z => u z.1) (fun z => v z.2) (fun _ _ => (f _).property)
      (fun _ _ => (g _).property)
  exact h _ _ hh (hq.trans hc) (u ∘ a) (v ∘ c) (fun _ => (f _).property) (fun _ => (g _).property)

abbrev SFQuot (R : Type*) [CommRing R] (m n k : ℕ) := SFPoly R m n ⧸ sfMinorIdeal R m n k

def qX (R : Type*) [CommRing R] (m n k : ℕ) (i : Fin m) (j : Fin n) : SFQuot R m n k :=
  Ideal.Quotient.mk _ (sfX R i j)

lemma q_nil : NilSq (qX R m n k) := by
  intro i j
  unfold qX
  rw [← map_mul,sf_sq,map_zero]

lemma q_minor (a : Fin (k+1) → Fin m) (b : Fin (k+1) → Fin n) :
    minor (qX R m n k) a b = 0 := by
  by_cases ha : Function.Injective a
  · by_cases hb : Function.Injective b
    · have h : sfMinor R (k := k) ⟨a,ha⟩ ⟨b,hb⟩ ∈ sfMinorIdeal R m n k :=
        Ideal.subset_span ⟨_,_,rfl⟩
      have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
      unfold sfMinor minor at hz
      rw [RingHom.map_det] at hz
      exact hz
    · unfold Function.Injective at hb
      push Not at hb
      obtain ⟨i,j,hij,hn⟩ := hb
      exact Matrix.det_zero_of_column_eq hn (fun s => by simp [hij])
  · unfold Function.Injective at ha
    push Not at ha
    obtain ⟨i,j,hij,hn⟩ := ha
    exact Matrix.det_zero_of_row_eq hn (by ext; simp [hij])

lemma q_mem (E : Edges m n) : sfMonomial R E ∈ sfMinorIdeal R m n k ↔
    mono (qX R m n k) E = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,← sf_prod,map_prod]
  rfl

lemma sf_of_top (h : Top (qX R m n k) univ univ k) : SFTop R m n k := by
  intro E hd
  rw [q_mem,← one_mul (mono _ _)]
  refine h (by simpa) (word_of _ (by simp)) ?_
  intro q z _ _ a b _ _
  rw [q_minor,mul_zero]

def scalarSF (R : Type*) [CommRing R] (m n : ℕ) : R →+* SFPoly R m n where
  toFun := term ∅
  map_zero' := term_zero _
  map_add' _ _ := Pi.single_add ..
  map_one' := rfl
  map_mul' _ _ := by rw [term_mul]; simp

theorem sfMinorIdeal_rect_lift (hmn : m < n) (hk : k < m) (ht : SFTop R m (n-1) k) :
    SFTop R m n k := by
  apply sf_of_top
  apply lift_top q_nil (by simp; omega)
  intro j _
  exact sf_restrict ((Ideal.Quotient.mk _).comp (scalarSF R m n)) _ q_nil
    (by simp) (by simp) ht

theorem sfMinorIdeal_k_eq_m_sub_1 (hm : 1 ≤ m) (hmn : m ≤ n) :
    SFTop R m n (m-1) :=
  sf_of_top (top_near q_nil (by simpa) (by simp; omega) (by simp; omega))

theorem sfMinorIdeal_k_eq_m_sub_2 (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n)
    (E : Edges m n) (hE : (m-2)*n+1 ≤ E.card) :
    sfMonomial R E ∈ sfMinorIdeal R m n (m-2) :=
  sf_of_top (top_near q_nil (by simpa) (by simp; omega) (by simp; omega)) E hE

theorem sfMinorIdeal_k_eq_1 (_hm : 2 ≤ m) (hmn : m ≤ n) : SFTop R m n 1 := by
  intro E hd
  rw [q_mem]
  apply rank_one_zero q_nil _ (by simp; omega) (by simp; omega)
  intro i i' j j'
  have h := q_minor (R := R) (k := 1) ![i,i'] ![j,j']
  simpa [minor,Matrix.det_fin_two, sub_eq_zero] using h
