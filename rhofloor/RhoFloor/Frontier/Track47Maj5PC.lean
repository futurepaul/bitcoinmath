module

public import RhoFloor.SyzygyAvoidFloor
public import RhoFloor.AvoidPercolationFloor

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-! Stretching majority systems. Local leading relations and a common graded
normal form give an obstruction for dynamic PC and static certificates. -/
noncomputable section
namespace RhoFloor.Frontier.Track47
open Finset RhoFloor.SyzygyAvoidFloor RhoFloor.BeamAvoidFloor
open BoolPoly

structure Maj5Spec (m N : ℕ) where
  vars : Fin N → Finset (Fin m)
  five : ∀ i, (vars i).card = 5

variable {m N s D : ℕ} (G : Maj5Spec m N)

def nbrs (U : Finset (Fin N)) := U.biUnion G.vars

def IsMaj5BoundaryExpander (s : ℕ) : Prop :=
  ∀ U : Finset (Fin N), U.card ≤ s → 15*U.card ≤ 4*(nbrs G U).card

def potential (A : Finset (Fin m)) (U : Finset (Fin N)) : ℤ :=
  8 * ((nbrs G U \ A).card : ℤ) - 29 * U.card

theorem maj5Minimizer (s : ℕ) (A : Finset (Fin m)) :
    ∃ C : Finset (Fin N), C.card ≤ s/2 ∧
    ∀ U : Finset (Fin N), U.card ≤ s/2 →
    potential G A C ≤ potential G A U ∧ (potential G A U ≤ potential G A C → U.card ≤ C.card) := by
  let S := univ.filter fun U : Finset (Fin N) => U.card ≤ s/2
  obtain ⟨P,hP,h⟩ := exists_min_image S (potential G A) ⟨∅,by simp [S]⟩
  obtain ⟨C,hC,h'⟩ := exists_max_image (S.filter fun U => potential G A U = potential G A P)
    card ⟨P,mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨hc,he⟩ := mem_filter.mp hC
  refine ⟨C,(mem_filter.mp hc).2,fun U hu => ?_⟩
  have hU : U ∈ S := mem_filter.mpr ⟨mem_univ _,hu⟩
  rw [he]
  exact ⟨h U hU,fun he' => h' U (mem_filter.mpr ⟨hU,le_antisymm he' (h U hU)⟩)⟩

def closure (s : ℕ) (A : Finset (Fin m)) := (maj5Minimizer G s A).choose

def footprint (s : ℕ) (A : Finset (Fin m)) := A ∪ nbrs G (closure G s A)

private theorem small (s : ℕ) (A : Finset (Fin m)) :
    (closure G s A).card ≤ s/2 := (maj5Minimizer G s A).choose_spec.1

private theorem nonpos (s : ℕ) (A : Finset (Fin m)) :
    potential G A (closure G s A) ≤ 0 := by
  simpa [potential,nbrs,closure] using ((maj5Minimizer G s A).choose_spec.2 ∅ (by simp)).1

private theorem bound (h : IsMaj5BoundaryExpander G s)
    (A : Finset (Fin m)) (U : Finset (Fin N)) (hu : U.card ≤ s) (he : potential G A U ≤ 0) :
    U.card ≤ 8*A.card := by
  have := h U hu
  have hc := card_le_card_sdiff_add_card (s := nbrs G U) (t := A)
  unfold potential at he
  omega

private theorem nbr_mono {U V : Finset (Fin N)} (h : U ⊆ V) : nbrs G U ⊆ nbrs G V := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,h hi,hx⟩

private theorem marginal (A : Finset (Fin m)) (U V : Finset (Fin N)) (hd : Disjoint U V) :
    potential G A (U ∪ V) = potential G A U +
      (8 * ((nbrs G V \ (A ∪ nbrs G U)).card : ℤ) - 29 * V.card) := by
  have he : nbrs G (U ∪ V) \ A =
      (nbrs G U \ A) ∪ (nbrs G V \ (A ∪ nbrs G U)) := by
    ext x
    simp only [nbrs,union_biUnion,mem_sdiff,mem_union]
    tauto
  have hdis : Disjoint (nbrs G U \ A) (nbrs G V \ (A ∪ nbrs G U)) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp hx).1)
  unfold potential
  rw [he,card_union_of_disjoint hdis,card_union_of_disjoint hd]
  omega

private theorem outside (h : IsMaj5BoundaryExpander G s)
    {A : Finset (Fin m)} (ha : 16*A.card ≤ s) {W : Finset (Fin N)}
    (hw : W.card ≤ s/2) (hn : W.Nonempty) (hd : Disjoint (closure G s A) W) :
    29*W.card < 8*(nbrs G W \ footprint G s A).card := by
  by_contra! hh
  let C := closure G s A
  have he : potential G A (C ∪ W) ≤ potential G A C := by
    rw [marginal G A C W hd]
    unfold footprint at hh
    unfold C
    omega
  have hc : (C ∪ W).card = C.card + W.card := card_union_of_disjoint hd
  have hs : C.card ≤ s/2 := small G s A
  have hle := bound G h A _ (by omega : (C ∪ W).card ≤ s) (he.trans (nonpos G s A))
  have hmax : (C ∪ W).card ≤ C.card := ((maj5Minimizer G s A).choose_spec.2 _ (by omega)).2 he
  have := card_pos.mpr hn
  omega

theorem maj5_submodular_closure_mono (h : IsMaj5BoundaryExpander G s)
    {A B : Finset (Fin m)} (hb : 16*B.card ≤ s) (hab : A ⊆ footprint G s B) :
    closure G s A ⊆ closure G s B := by
  let U := closure G s A
  let V := closure G s B
  have hs : U.card ≤ s/2 := small G s A
  have hc := card_le_card (inter_subset_left (s₁ := U) (s₂ := V))
  have hp : potential G A U ≤ potential G A (U ∩ V) :=
    ((maj5Minimizer G s A).choose_spec.2 _ (hc.trans hs)).1
  have he := marginal G A (U ∩ V) (U \ V) (by
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2)
  rw [union_comm,sdiff_union_inter] at he
  by_contra hn
  have hne : (U \ V).Nonempty := sdiff_nonempty.mpr hn
  have ho := outside G h hb ((card_le_card sdiff_subset).trans hs) hne
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  have hsub : A ∪ nbrs G (U ∩ V) ⊆ footprint G s B :=
    union_subset hab ((nbr_mono G inter_subset_right).trans subset_union_right)
  have hle := card_le_card (show nbrs G (U \ V) \ footprint G s B ⊆
      nbrs G (U \ V) \ (A ∪ nbrs G (U ∩ V)) from
    fun _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun hh => (mem_sdiff.mp hi).2 (hsub hh)⟩)
  omega

private theorem pin_mem (h : IsMaj5BoundaryExpander G s)
    {A : Finset (Fin m)} (ha : 16*A.card ≤ s) {i : Fin N} (hi : G.vars i ⊆ A) :
    i ∈ closure G s A := by
  have := card_le_card hi
  rw [G.five] at this
  by_contra hn
  have ho := outside G h ha (W := {i}) (by rw [card_singleton]; omega)
    (singleton_nonempty i) (by simpa using hn)
  have he : nbrs G {i} ⊆ footprint G s A := by
    simpa [nbrs,footprint] using (hi.trans (subset_union_left (s₂ := nbrs G (closure G s A))))
  rw [sdiff_eq_empty_iff_subset.mpr he,card_empty] at ho
  omega


private theorem peel {W : Finset (Fin N)} {V : Finset (Fin m)}
    (h : 29*W.card < 8*(nbrs G W \ V).card) :
    ∃ i ∈ W, 3 ≤ (G.vars i \ (V ∪ nbrs G (W.erase i))).card := by
  classical
  by_contra! hn
  let X := nbrs G W \ V
  let P i := G.vars i \ (V ∪ nbrs G (W.erase i))
  have hs (x) (hx : x ∈ X) : 2 ≤
      (W.filter fun i => x ∈ G.vars i).card + (W.filter fun i => x ∈ P i).card := by
    obtain ⟨hm,hv⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hm
    let S := W.filter fun i => x ∈ G.vars i
    have hi' : i ∈ S := mem_filter.mpr ⟨hi,he⟩
    by_cases hh : S.card ≤ 1
    · have hx' : x ∈ P i := by
        refine mem_sdiff.mpr ⟨he,fun hc => ?_⟩
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp ((mem_union.mp hc).resolve_left hv)
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact hne (card_le_one.mp hh j (mem_filter.mpr ⟨hj,hxj⟩) i hi')
      exact Nat.add_le_add (card_pos.mpr ⟨i,hi'⟩)
        (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hx'⟩⟩)
    · exact le_add_right (Nat.lt_of_not_ge hh)
  have hd (f : Fin N → Finset (Fin m)) :
      (∑ x ∈ X, (W.filter fun i => x ∈ f i).card) ≤ ∑ i ∈ W, (f i).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← card_filter]
    exact card_le_card fun _ hx => (mem_filter.mp hx).2
  have h1 := sum_le_sum hs
  rw [sum_add_distrib] at h1
  have h2 := h1.trans (Nat.add_le_add (hd G.vars) (hd P))
  have h3 : ∑ i ∈ W, (P i).card ≤ ∑ _i ∈ W, 2 :=
    sum_le_sum fun i hi => Nat.le_of_lt_succ (hn i hi)
  simp only [G.five,sum_const,smul_eq_mul] at h2 h3
  change 29*W.card < 8*X.card at h
  omega

def majority (A : Finset (Fin m)) (x : Fin m → ZMod 2) : ZMod 2 :=
  if 3 ≤ (A.filter fun j => x j = 1).card then 1 else 0

variable (y : Fin N → ZMod 2)

def Solves (U : Finset (Fin N)) (x : Fin m → ZMod 2) : Prop :=
  ∀ i ∈ U, majority (G.vars i) x = y i

private def fixBits (F : Finset (Fin m)) (b : ZMod 2) (x : Fin m → ZMod 2) (i : Fin m) :=
  if i ∈ F then b else x i

private theorem fixes {A F : Finset (Fin m)} (ha : A.card = 5) (hf : F ⊆ A)
    (hc : 3 ≤ F.card) (b : ZMod 2) (x : Fin m → ZMod 2) :
    majority A (fixBits F b x) = b := by
  unfold majority
  rcases f2_eq_zero_or_one b with rfl | rfl
  · rw [ite_eq_right]
    have hle : F ⊆ A.filter (fun j => ¬fixBits F 0 x j = 1) := by
      intro j hj; exact mem_filter.mpr ⟨hf hj,by simp [fixBits,hj]⟩
    have := card_le_card hle
    have := card_filter_add_card_filter_not (s := A) (fun j => fixBits F 0 x j = 1)
    omega
  · rw [ite_eq_left]
    exact hc.trans (card_le_card fun j hj => mem_filter.mpr ⟨hf hj,by simp [fixBits,hj]⟩)

private theorem fixes_disjoint {A F : Finset (Fin m)} (hd : Disjoint A F)
    (b : ZMod 2) (x : Fin m → ZMod 2) : majority A (fixBits F b x) = majority A x := by
  have he : A.filter (fun j => fixBits F b x j = 1) = A.filter (fun j => x j = 1) :=
    filter_congr fun j hj => by simp [fixBits,disjoint_left.mp hd hj]
  unfold majority
  rw [he]

def grade (M : Finset (Fin m)) : ℕ :=
  M.card * Fintype.card (Finset (Fin m)) + (Fintype.equivFin _ M).val

private theorem grade_lt {M T : Finset (Fin m)} (h : M.card < T.card) : grade M < grade T := by
  have hc := Nat.mul_le_mul_right (Fintype.card (Finset (Fin m))) h
  rw [Nat.succ_mul] at hc
  unfold grade
  have := (Fintype.equivFin _ M).isLt
  omega

private theorem grade_le {M T : Finset (Fin m)} (h : grade M ≤ grade T) : M.card ≤ T.card :=
  le_of_not_gt fun h' => (grade_lt h').not_ge h

private theorem grade_inj {M T : Finset (Fin m)} (h : grade M = grade T) : M = T := by
  have he := le_antisymm (grade_le h.le) (grade_le h.ge)
  unfold grade at h
  rw [he] at h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

def Leading (U : Finset (Fin N)) (M : Finset (Fin m)) : Prop :=
  ∃ p : BoolPoly m, (∀ T ∈ p.supp, grade T < grade M) ∧
    ∀ x, Solves G y U x → (monomial M).eval x = p.eval x

private theorem sum_supp {α : Type} {S : Finset α} {f : α → BoolPoly m} {M}
    (h : M ∈ (∑ i ∈ S, f i).supp) : ∃ i ∈ S, M ∈ (f i).supp := by
  by_contra! hn
  have he := (coeff_eq_one_iff _ _).mpr h
  rw [coeff_sum,sum_eq_zero (fun i hi => (coeff_eq_zero_iff _ _).mpr (hn i hi))] at he
  exact zero_ne_one he

private def fixPoly (F : Finset (Fin m)) (b : ZMod 2) (p : BoolPoly m) : BoolPoly m :=
  ∑ T ∈ p.supp, if ∏ _i ∈ T ∩ F, b = (1:ZMod 2) then monomial (T \ F) else 0

private theorem fix_eval (F : Finset (Fin m)) (b : ZMod 2) (p : BoolPoly m) (x : Fin m → ZMod 2) :
    (fixPoly F b p).eval x = p.eval (fixBits F b x) := by
  unfold fixPoly
  rw [eval_sum]
  refine sum_congr rfl fun T _ => ?_
  have he : ∏ j ∈ T, fixBits F b x j =
      (∏ j ∈ T \ F, x j) * ∏ _j ∈ T ∩ F, b := by
    conv => lhs; rw [← sdiff_union_inter T F, prod_union (by
      exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2)
      (prod_congr rfl fun i hi => ite_eq_left (mem_inter.mp hi).2)
  rw [he]
  rcases f2_eq_zero_or_one (∏ _j ∈ T ∩ F, b) with hz | hz <;> simp [hz]

private theorem fix_supp (F : Finset (Fin m)) (b : ZMod 2) (p : BoolPoly m)
    {T} (h : T ∈ (fixPoly F b p).supp) : ∃ S ∈ p.supp, T = S \ F := by
  obtain ⟨S,hS,ht⟩ := sum_supp h
  refine ⟨S,hS,?_⟩
  split at ht
  · exact mem_singleton.mp ht
  · simp at ht

private theorem restrict_lead {U W : Finset (Fin N)} {M F : Finset (Fin m)} {b : ZMod 2}
    (hd : Disjoint M F) (h : Leading G y W M)
    (he : ∀ x, Solves G y U x → Solves G y W (fixBits F b x)) :
    ∃ p : BoolPoly m, (∀ T ∈ p.supp, grade T < grade M ∧ Disjoint T F) ∧
      ∀ x, Solves G y U x → (monomial M).eval x = p.eval x := by
  obtain ⟨p,hp,hx⟩ := h
  refine ⟨fixPoly F b p,?_,fun x hs => ?_⟩
  · intro T ht
    obtain ⟨S,hS,rfl⟩ := fix_supp _ _ _ ht
    refine ⟨?_,disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2⟩
    by_cases heq : S \ F = S
    · rw [heq]; exact hp S hS
    · exact (grade_lt (card_lt_card ⟨sdiff_subset,fun h' =>
        heq (Subset.antisymm sdiff_subset h')⟩)).trans (hp S hS)
  · rw [fix_eval,← hx _ (he x hs),eval_monomial,eval_monomial]
    exact prod_congr rfl fun i hi => (ite_eq_right (disjoint_left.mp hd hi)).symm


private theorem var_sub {i : Fin N} {U : Finset (Fin N)} (hi : i ∈ U) :
    G.vars i ⊆ nbrs G U := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩

theorem maj5_graded_groebner_LM_stability (h : IsMaj5BoundaryExpander G s)
    {A M : Finset (Fin m)} (ha : 16*A.card ≤ s) (hm : M ⊆ footprint G s A)
    (W : Finset (Fin N)) (hw : W.card ≤ s/2) (hd : Disjoint (closure G s A) W)
    (hl : Leading G y (closure G s A ∪ W) M) : Leading G y (closure G s A) M := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hn
    · simpa using hl
    obtain ⟨i,hi,hc⟩ := peel G (outside G h ha hw hn hd)
    let V := footprint G s A
    let F := G.vars i \ (V ∪ nbrs G (W.erase i))
    have hmf : Disjoint M F := disjoint_left.mpr fun _ hx hf =>
      (mem_sdiff.mp hf).2 (mem_union_left _ (hm hx))
    have he (x) (hx : Solves G y (closure G s A ∪ W.erase i) x) :
        Solves G y (closure G s A ∪ W) (fixBits F (y i) x) := by
      intro j hj
      by_cases hji : j = i
      · subst j; exact fixes (G.five i) sdiff_subset hc _ _
      have hj' : j ∈ closure G s A ∪ W.erase i := by
        rcases mem_union.mp hj with h' | h'
        · exact mem_union_left _ h'
        · exact mem_union_right _ (mem_erase.mpr ⟨hji,h'⟩)
      have hdj : Disjoint (G.vars j) F := by
        refine disjoint_left.mpr fun a hv hf => (mem_sdiff.mp hf).2 ?_
        rcases mem_union.mp hj' with h' | h'
        · exact mem_union_left _ (mem_union_right _ (var_sub G h' hv))
        · exact mem_union_right _ (var_sub G h' hv)
      rw [fixes_disjoint hdj]
      exact hx j hj'
    obtain ⟨p,hp,hx⟩ := restrict_lead G y hmf hl he
    exact ih _ (erase_ssubset hi) ((card_le_card (erase_subset _ _)).trans hw)
      (hd.mono_right (erase_subset _ _)) ⟨p,fun T ht => (hp T ht).1,hx⟩

def Normal (U : Finset (Fin N)) (p : BoolPoly m) : Prop :=
  ∀ M ∈ p.supp, ¬ Leading G y U M

private theorem normal_unique {U : Finset (Fin N)} {p : BoolPoly m}
    (hn : Normal G y U p) (hz : ∀ x, Solves G y U x → p.eval x = 0) : p = 0 := by
  rcases p.supp.eq_empty_or_nonempty with h | h
  · exact BoolPoly.ext h
  obtain ⟨M,hm,he⟩ := exists_max_image _ grade h
  exfalso
  apply hn M hm
  refine ⟨⟨p.supp.erase M⟩,?_,?_⟩
  · intro T ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    exact lt_of_le_of_ne (he T ht) (fun hh => hne (grade_inj hh))
  · intro x hx
    have h0 := hz x hx
    unfold eval at h0
    rw [← add_sum_erase _ _ hm] at h0
    rw [eval_monomial]
    exact (f2_add_eq_zero_iff _ _).mp h0

theorem normal_exists (U : Finset (Fin N)) (V : Finset (Fin m)) (hv : nbrs G U ⊆ V)
    (M : Finset (Fin m)) (hm : M ⊆ V) :
    ∃ p : BoolPoly m, Normal G y U p ∧ (∀ T ∈ p.supp, T ⊆ V ∧ T.card ≤ M.card) ∧
    ∀ x, Solves G y U x → p.eval x = (monomial M).eval x := by
  classical
  by_cases hl : Leading G y U M
  · let F := univ \ V
    have hd {T} (ht : T ⊆ V) : Disjoint T F :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (ht hi)
    have he (x) (hx : Solves G y U x) : Solves G y U (fixBits F 0 x) := by
      intro i hi
      rw [fixes_disjoint (hd ((var_sub G hi).trans hv))]
      exact hx i hi
    obtain ⟨q,hq,hx⟩ := restrict_lead G y (hd hm) hl he
    have hrec (T) (ht : T ∈ q.supp) : ∃ p : BoolPoly m, Normal G y U p ∧
        (∀ S ∈ p.supp, S ⊆ V ∧ S.card ≤ T.card) ∧
        ∀ x, Solves G y U x → p.eval x = (monomial T).eval x := by
      have hs : T ⊆ V := by
        intro i hi
        by_contra hh
        exact disjoint_left.mp (hq T ht).2 hi (mem_sdiff.mpr ⟨mem_univ _,hh⟩)
      have hlt := (hq T ht).1
      exact normal_exists U V hv T hs
    choose p hp hs hp' using fun T : ↥q.supp => hrec T.val T.property
    refine ⟨∑ T, p T,?_,?_,fun x hsol => ?_⟩
    · intro S hS
      obtain ⟨i,_,hi⟩ := sum_supp hS
      exact hp i S hi
    · intro S hS
      obtain ⟨i,_,hi⟩ := sum_supp hS
      exact ⟨(hs i S hi).1,(hs i S hi).2.trans (grade_le (hq _ i.property).1.le)⟩
    · rw [hx x hsol,eval_sum]
      simp_rw [fun i => hp' i x hsol,eval_monomial]
      exact sum_attach q.supp (fun T => ∏ j ∈ T, x j)
  · refine ⟨monomial M,?_,?_,fun _ _ => rfl⟩
    · intro T ht; obtain rfl := mem_singleton.mp ht; exact hl
    · intro T ht; obtain rfl := mem_singleton.mp ht; exact ⟨hm,le_rfl⟩
termination_by grade M
decreasing_by exact hlt

def remMon (s : ℕ) (M : Finset (Fin m)) :=
  (normal_exists G y (closure G s M) (footprint G s M) subset_union_right M subset_union_left).choose

def reduceMaj (s : ℕ) (p : BoolPoly m) : BoolPoly m :=
  ∑ M ∈ p.supp, remMon G y s M

private theorem rem_spec (s : ℕ) (M : Finset (Fin m)) :
    Normal G y (closure G s M) (remMon G y s M) ∧
    (∀ T ∈ (remMon G y s M).supp, T ⊆ footprint G s M ∧ T.card ≤ M.card) ∧
    ∀ x, Solves G y (closure G s M) x → (remMon G y s M).eval x = (monomial M).eval x :=
  (normal_exists G y (closure G s M) (footprint G s M) subset_union_right M subset_union_left).choose_spec

private theorem reduce_add (s : ℕ) (p q : BoolPoly m) :
    reduceMaj G y s (p+q) = reduceMaj G y s p + reduceMaj G y s q := by
  apply ext_coeff
  intro T
  let E : DualLinear m := ⟨fun M => (remMon G y s M).coeff T⟩
  simp only [reduceMaj,coeff_add,coeff_sum]
  exact E.eval_add p q

private theorem reduce_sum {α : Type} (s : ℕ) (S : Finset α) (f : α → BoolPoly m) :
    reduceMaj G y s (∑ i ∈ S, f i) = ∑ i ∈ S, reduceMaj G y s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [reduceMaj]
  | insert i S hi ih => rw [sum_insert hi,sum_insert hi,reduce_add,ih]

private theorem reduce_zero (h : IsMaj5BoundaryExpander G s) {A : Finset (Fin m)}
    (ha : 16*A.card ≤ s) {p : BoolPoly m} (hp : ∀ M ∈ p.supp, M ⊆ footprint G s A ∧ 16*M.card ≤ s)
    (he : ∀ x, Solves G y (closure G s A) x → p.eval x = 0) :
    reduceMaj G y s p = 0 := by
  have hsub (M) (hm : M ∈ p.supp) :=
    maj5_submodular_closure_mono G h ha (hp M hm).1
  apply normal_unique G y (U := closure G s A)
  · intro T ht hl
    obtain ⟨M,hm,ht⟩ := sum_supp ht
    obtain ⟨hn,hs,_⟩ := rem_spec G y s M
    apply hn T ht
    let W := closure G s A \ closure G s M
    apply maj5_graded_groebner_LM_stability G y h (hp M hm).2 (hs T ht).1 W
      ((card_le_card sdiff_subset).trans (small _ _ _))
      (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
    rw [union_comm,sdiff_union_of_subset (hsub M hm)]
    exact hl
  · intro x hx
    rw [← he x hx,reduceMaj,eval_sum]
    refine sum_congr rfl fun M hm => ?_
    rw [(rem_spec G y s M).2.2 x (fun i hi => hx i (hsub M hm hi)),eval_monomial]


private theorem red_one (h : IsMaj5BoundaryExpander G s) : reduceMaj G y s 1 = 1 := by
  have he : closure G s ∅ = ∅ := by
    have hb := bound G h ∅ _ ((small G s ∅).trans (Nat.div_le_self _ _)) (nonpos G s ∅)
    simpa using hb
  have hr := (rem_spec G y s ∅).2.2
  rw [he] at hr
  simp only [reduceMaj,supp_one,sum_singleton]
  exact ext_eval fun x => hr x (by simp [Solves])

private theorem mul_supp {p q : BoolPoly m} {T} (h : T ∈ (p*q).supp) :
    ∃ A ∈ p.supp, ∃ B ∈ q.supp, A ∪ B = T := by
  obtain ⟨A,ha,hb⟩ := mem_biUnion.mp (mem_filter.mp h).1
  exact ⟨A,ha,mem_image.mp hb⟩

private theorem red_step_mon (h : IsMaj5BoundaryExpander G s) (i : Fin m) (M : Finset (Fin m))
    (hd : 16*(M.card+1) ≤ s) :
    reduceMaj G y s (BoolPoly.var i * monomial M) =
    reduceMaj G y s (BoolPoly.var i * remMon G y s M) := by
  let A := insert i M
  have ha : 16*A.card ≤ s := (Nat.mul_le_mul_left _ (card_insert_le i M)).trans hd
  have hsub : closure G s M ⊆ closure G s A :=
    maj5_submodular_closure_mono G h ha ((subset_insert i M).trans subset_union_left)
  obtain ⟨_,hs,he⟩ := rem_spec G y s M
  have hf : footprint G s M ⊆ footprint G s A :=
    union_subset_union (subset_insert i M) (nbr_mono G hsub)
  have hh : reduceMaj G y s (BoolPoly.var i * (monomial M + remMon G y s M)) = 0 := by
    apply reduce_zero G y h ha
    · intro T ht
      obtain ⟨U,hu,B,hb,rfl⟩ := mul_supp ht
      obtain rfl : U = {i} := mem_singleton.mp hu
      have hB : B ⊆ footprint G s M ∧ B.card ≤ M.card := by
        rcases mem_symmDiff.mp hb with hb | hb
        · obtain rfl := mem_singleton.mp hb.1
          exact ⟨subset_union_left,le_rfl⟩
        · exact hs B hb.1
      rw [singleton_union]
      refine ⟨insert_subset (mem_union_left _ (mem_insert_self _ _)) (hB.1.trans hf),?_⟩
      exact (Nat.mul_le_mul_left _ ((card_insert_le i B).trans (Nat.succ_le_succ hB.2))).trans hd
    · intro x hx
      rw [eval_mul,eval_add,he x (fun j hj => hx j (hsub hj))]
      exact mul_eq_zero_of_right _ ((f2_add_eq_zero_iff _ _).mpr rfl)
  rw [mul_add,reduce_add] at hh
  exact add_right_cancel (hh.trans (BoolPoly.add_self _).symm)

private theorem red_step (h : IsMaj5BoundaryExpander G s) {p : BoolPoly m}
    (hd : 16*(p.deg+1) ≤ s) (hp : reduceMaj G y s p = 0) (i : Fin m) :
    reduceMaj G y s (BoolPoly.var i * p) = 0 := by
  calc
    _ = reduceMaj G y s (BoolPoly.var i * reduceMaj G y s p) := by
      conv => lhs; rw [eq_sum_monomial p]
      rw [show reduceMaj G y s p = ∑ M ∈ p.supp, remMon G y s M from rfl,mul_sum,mul_sum,reduce_sum,reduce_sum]
      exact sum_congr rfl fun M hm => red_step_mon G y h i M (by have := card_le_deg hm; omega)
    _ = 0 := by rw [hp,mul_zero]; simp [reduceMaj]

def elementary (A : Finset (Fin m)) (d : ℕ) : BoolPoly m :=
  ∑ S ∈ powersetCard d A, monomial S

private theorem elem_eval (A : Finset (Fin m)) (d : ℕ) (x : Fin m → ZMod 2) :
    (elementary A d).eval x = ((A.filter fun i => x i = 1).card.choose d : ZMod 2) := by
  let T := A.filter fun i => x i = 1
  have he : powersetCard d T ⊆ powersetCard d A := by
    intro S hs
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp hs
    exact mem_powersetCard.mpr ⟨h1.trans (filter_subset _ _),h2⟩
  rw [elementary,eval_sum,← sum_subset he]
  · rw [sum_congr rfl (g := fun _ => (1:ZMod 2)) (by
      intro S hs
      rw [eval_monomial]
      exact prod_eq_one fun i hi => (mem_filter.mp ((mem_powersetCard.mp hs).1 hi)).2)]
    simp [card_powersetCard,T]
  · intro S hs hn
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp hs
    have hns : ¬ S ⊆ T := fun h' => hn (mem_powersetCard.mpr ⟨h',h2⟩)
    obtain ⟨i,hi,ht⟩ := not_subset.mp hns
    rw [eval_monomial]
    exact prod_eq_zero hi ((f2_eq_zero_or_one (x i)).resolve_right fun hh =>
      ht (mem_filter.mpr ⟨h1 hi,hh⟩))

def majPin (i : Fin N) : BoolPoly m :=
  elementary (G.vars i) 3 + elementary (G.vars i) 4 + const (y i)

theorem majPin_eval (i : Fin N) (x : Fin m → ZMod 2) :
    (majPin G y i).eval x = majority (G.vars i) x + y i := by
  rw [majPin,eval_add,eval_const,eval_add,elem_eval,elem_eval,majority]
  congr 1
  have h := (card_filter_le (G.vars i) (fun j => x j = 1)).trans (G.five i).le
  generalize (filter (fun j => x j = 1) (G.vars i)).card = k at *
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem pin_supp (i : Fin N) {S} (hs : S ∈ (majPin G y i).supp) :
    S ⊆ G.vars i ∧ S.card ≤ 4 := by
  have aux (d : ℕ) (h : S ∈ (elementary (G.vars i) d).supp) :
      S ⊆ G.vars i ∧ S.card = d := by
    obtain ⟨T,hT,hst⟩ := sum_supp h
    obtain rfl := mem_singleton.mp hst
    exact mem_powersetCard.mp hT
  unfold majPin at hs
  rcases mem_symmDiff.mp hs with ha | ha
  · rcases mem_symmDiff.mp ha.1 with hb | hb
    · exact ⟨(aux _ hb.1).1,(aux _ hb.1).2.le.trans (by decide)⟩
    · exact ⟨(aux _ hb.1).1,(aux _ hb.1).2.le⟩
  · have hc := card_le_deg ha.1
    rw [deg_const] at hc
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this]

theorem maj5_shift_zero (h : IsMaj5BoundaryExpander G s)
    (i : Fin N) (M : Finset (Fin m)) (hd : 16*(M.card+5) ≤ s) :
    reduceMaj G y s (monomial M * majPin G y i) = 0 := by
  let A := M ∪ G.vars i
  have ha : 16*A.card ≤ s := by
    have := card_union_le M (G.vars i)
    rw [G.five] at this
    unfold A
    omega
  apply reduce_zero G y h ha
  · intro T ht
    obtain ⟨S,hS,B,hB,rfl⟩ := mul_supp ht
    have hSM : S = M := mem_singleton.mp hS
    subst S
    have hb : M ∪ B ⊆ A := union_subset_union Subset.rfl (pin_supp G y i hB).1
    exact ⟨hb.trans subset_union_left,(Nat.mul_le_mul_left _ (card_le_card hb)).trans ha⟩
  · intro x hx
    rw [eval_mul,majPin_eval,hx i (pin_mem G h ha subset_union_right)]
    exact mul_eq_zero_of_right _ ((f2_add_eq_zero_iff _ _).mpr rfl)

/-- Both the premise and the resulting line may have degree D. -/
inductive MajPC (D : ℕ) : BoolPoly m → Prop
  | pin (i) : (majPin G y i).deg ≤ D → MajPC D (majPin G y i)
  | zero : MajPC D 0
  | add {p q} : MajPC D p → MajPC D q → MajPC D (p+q)
  | step {p} (i : Fin m) : MajPC D p → p.deg ≤ D → (BoolPoly.var i * p).deg ≤ D →
      MajPC D (BoolPoly.var i * p)

/-- Quartic counterpart of the quadratic printer certificate. -/
structure MajSyzygyDegDCert (D : ℕ) where
  q : Fin N → BoolPoly m
  hDeg : ∀ i, (q i).deg + 4 ≤ D
  hSum : ∑ i, q i * majPin G y i = 1

theorem maj5_zmod2_syzygy_and_pc_omega_m (h : IsMaj5BoundaryExpander G s)
    (hd : 16*(D+5) ≤ s) :
    (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧ ∀ i M, M.card ≤ D →
      E.eval (monomial M * majPin G y i) = 0) ∧
    IsEmpty (MajSyzygyDegDCert G y D) ∧ ¬ MajPC G y D 1 := by
  have ann (i) (M : Finset (Fin m)) (hm : M.card ≤ D) :=
    maj5_shift_zero G y h i M (by omega)
  have one := red_one G y h
  have ne : reduceMaj G y s 1 ≠ 0 := by
    rw [one]
    intro he
    have := congrArg (BoolPoly.eval 0) he
    simp at this
  refine ⟨?_,⟨fun cert => ne ?_⟩,?_⟩
  · let E : DualLinear m := ⟨fun M => (remMon G y s M).coeff ∅⟩
    have he (p : BoolPoly m) : E.eval p = (reduceMaj G y s p).coeff ∅ := by
      rw [reduceMaj,coeff_sum]; rfl
    refine ⟨E,?_,fun i M hm => by rw [he,ann i M hm,coeff_zero]⟩
    rw [← E.eval_one,he,one]
    exact (coeff_eq_one_iff _ _).mpr (by simp)
  · rw [← cert.hSum,reduce_sum]
    apply sum_eq_zero
    intro i _
    rw [eq_sum_monomial (cert.q i),sum_mul,reduce_sum]
    exact sum_eq_zero fun M hm => ann i M (by
      have := card_le_deg hm; have := cert.hDeg i; omega)
  · have hz {p} (hp : MajPC G y D p) : reduceMaj G y s p = 0 := by
      induction hp with
      | pin i _ =>
        have he : (monomial ∅ : BoolPoly m) = 1 := rfl
        simpa only [he,one_mul] using ann i ∅ (by simp)
      | zero => simp [reduceMaj]
      | add _ _ ih ig => rw [reduce_add,ih,ig,zero_add]
      | step i _ hh _ ih => exact red_step G y h (by omega) ih i
    exact fun hp => ne (hz hp)


-- Local elementary binomial estimates from AvoidPercolationFloor (private there).
private theorem two_pow_pred_le_factorial (j : ℕ) (hj : 1 ≤ j) : 2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel] at hprev ⊢
      rw [pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ m + 1 + 1 := by omega
      calc 2 ^ m * 2 ≤ (m + 1).factorial * 2 := Nat.mul_le_mul_right 2 hprev
        _ = 2 * (m + 1).factorial := mul_comm _ _
        _ ≤ (m + 1 + 1) * (m + 1).factorial := Nat.mul_le_mul_right _ h2

private theorem sum_half_pow_le_two (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have hclosed : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hclosed r]
  have hnonneg : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ r := by positivity
  linarith

private theorem pow_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have hstep : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℝ) ^ n) ≤ 3 * (n : ℝ) ^ n := by
    intro n hn
    have hbin : ((1 : ℝ) + (n : ℝ)) ^ n =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (n : ℝ) ^ (n - j) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have hsplit : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (n : ℝ) ^ (n - j) =
        (n : ℝ) ^ n + ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j) := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rfl
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (n : ℝ) ^ (n - j) ≤ (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hnat : n.choose j * 2 ^ (j - 1) ≤ n ^ j := by
        calc n.choose j * 2 ^ (j - 1)
            ≤ n.choose j * j.factorial := Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j hj1)
          _ = j.factorial * n.choose j := mul_comm _ _
          _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
          _ ≤ n ^ j := Nat.descFactorial_le_pow n j
      have hreal : (n.choose j : ℝ) * (2 : ℝ) ^ (j - 1) ≤ (n : ℝ) ^ j := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
      have hdiv : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (2 : ℝ) ^ (j - 1) :=
        (le_div_iff₀ hpos).mpr hreal
      have hpow : (n : ℝ) ^ j * (n : ℝ) ^ (n - j) = (n : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      calc (n.choose j : ℝ) * (n : ℝ) ^ (n - j)
          ≤ ((n : ℝ) ^ j / (2 : ℝ) ^ (j - 1)) * (n : ℝ) ^ (n - j) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ((n : ℝ) ^ j * (n : ℝ) ^ (n - j)) * (1 / (2 : ℝ) ^ (j - 1)) := by ring
        _ = (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) := by rw [hpow, one_div_pow]
    have hsum : ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j) ≤
        2 * (n : ℝ) ^ n := by
      calc ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j)
          ≤ ∑ j ∈ Finset.Icc 1 n, (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) ^ n * ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (j - 1) := by
            rw [← Finset.mul_sum]
        _ = (n : ℝ) ^ n * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
            congr 1
            refine Finset.sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
            · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
            · intro j hj; simp only [Finset.mem_Icc] at hj; omega
            · intro i _; omega
            · intro j _; rfl
        _ ≤ (n : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two n) (by positivity)
        _ = 2 * (n : ℝ) ^ n := mul_comm _ _
    have hcomm : ((n : ℝ) + 1) ^ n = ((1 : ℝ) + (n : ℝ)) ^ n := by ring
    linarith
  induction r with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      have hreal_ih : (((m + 1 : ℕ) : ℝ) ^ (m + 1)) ≤ (3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
        exact_mod_cast ih
      have hst := hstep (m + 1) (by omega)
      have hreal : (((m + 2 : ℕ) : ℝ) ^ (m + 2)) ≤ (3 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) := by
        have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hfac : ((m + 2).factorial : ℝ) = (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hcast, pow_succ, hfac, pow_succ]
        have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1)
            ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * (((m + 1 : ℕ) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hst hpos
          _ ≤ (3 * ((3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) * (((m + 1 : ℕ) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hreal_ih (by norm_num)) hpos
          _ = (3 : ℝ) ^ (m + 1) * 3 * ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ)) := by ring
      exact_mod_cast hreal

private theorem choose_le_three_pow_div {n r : ℕ} (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hnat : n.choose r * r ^ r ≤ (3 * n) ^ r := by
    calc n.choose r * r ^ r
        ≤ n.choose r * (3 ^ r * r.factorial) :=
          Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial r)
      _ = 3 ^ r * (r.factorial * n.choose r) := by ring
      _ = 3 ^ r * n.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 3 ^ r * n ^ r := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n r)
      _ = (3 * n) ^ r := by rw [mul_pow]
  have hreal : (n.choose r : ℝ) * (r : ℝ) ^ r ≤ (3 * (n : ℝ)) ^ r := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  rw [div_pow]
  exact (le_div_iff₀ hpos).mpr hreal


/-- An explicit denominator for the linear expansion range. -/
def majScale : ℕ := (4 * 24^5)^4

private theorem layer_ratio {r k : ℕ} (hr : 1 ≤ r) (hm : majScale*r ≤ m)
    (hk : k = 15*r/4) :
    ((m+1).choose r : ℝ) * (m.choose k : ℝ) * ((k:ℝ)/m)^(5*r) ≤ (1/4:ℝ)^r := by
  have hk1 : r ≤ k := by omega
  have hk2 : k ≤ 4*r := by omega
  have hm0 : 1 ≤ m := by unfold majScale at hm; omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm0
  have hk' : (r:ℝ) ≤ k := by exact_mod_cast hk1
  have hk'' : (k:ℝ) ≤ 4*r := by exact_mod_cast hk2
  let X := 6*(m:ℝ)/r
  let Y := 4*(r:ℝ)/m
  have hX : (4*24^5:ℝ)^4 ≤ X := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr
    have hm1 : ((4*24^5:ℝ)^4)*r ≤ m := by unfold majScale at hm; exact_mod_cast hm
    linarith
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hxy : X*Y = 24 := by unfold X Y; field_simp; ring
  have h1 : ((m+1).choose r : ℝ) ≤ X^r := by
    apply (choose_le_three_pow_div hr).trans
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (by push_cast; linarith) (by positivity)) _
  have h2 : (m.choose k : ℝ) ≤ X^k := by
    apply (choose_le_three_pow_div (hr.trans hk1)).trans
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) hk'
  have h3 : ((k:ℝ)/m)^(5*r) ≤ Y^(5*r) :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hk'' (by positivity)) _
  have h4 : (4*24^5:ℝ)^r ≤ X^(4*r-k) := by
    calc
      _ ≤ (4*24^5:ℝ)^(4*(4*r-k)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hX _
  calc
    _ ≤ X^r * X^k * Y^(5*r) := by gcongr
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ (pow_pos hx (4*r-k))
      calc
        _ = X^(r+k+(4*r-k))*Y^(5*r) := by rw [pow_add,pow_add]; ring
        _ = 24^(5*r) := by rw [show r+k+(4*r-k) = 5*r by omega,← mul_pow,hxy]
        _ = (1/4:ℝ)^r * (4*24^5:ℝ)^r := by rw [← mul_pow,pow_mul]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

private abbrev Draw (m : ℕ) := Fin (m+1) → Fin 5 → Fin m

private def hit (U : Finset (Fin (m+1))) (T : Finset (Fin m)) : Finset (Draw m) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ => if i ∈ U then T else univ

private theorem hit_card (U : Finset (Fin (m+1))) (T : Finset (Fin m)) :
    (hit U T).card = T.card^(5*U.card) * m^(5*(m+1-U.card)) := by
  rw [hit,Fintype.card_piFinset,← prod_mul_prod_compl U]
  congr 1
  · rw [pow_mul]
    exact (prod_congr rfl (g := fun _ => T.card^5) (fun i hi => by simp [hi])).trans
      (prod_const _)
  · have hc : Uᶜ.card = m+1-U.card := by rw [card_compl,Fintype.card_fin]
    rw [pow_mul,← hc]
    exact (prod_congr rfl (g := fun _ => m^5) (fun i hi => by
      simp [mem_compl.mp hi])).trans (prod_const _)

private def layer (m r : ℕ) : Finset (Draw m) :=
  (powersetCard r univ).biUnion fun U =>
    (powersetCard (15*r/4) univ).biUnion fun T => hit U T

private theorem layer_size {r : ℕ} (hr : 1 ≤ r) (hm : majScale*r ≤ m) :
    ((layer m r).card : ℝ) ≤ (1/4:ℝ)^r * (Fintype.card (Draw m) : ℝ) := by
  let k := 15*r/4
  have hle : (layer m r).card ≤ (m+1).choose r *
      (m.choose k * (k^(5*r) * m^(5*(m+1-r)))) := by
    unfold layer
    refine card_biUnion_le.trans ?_
    apply le_trans (b := ∑ _U ∈ powersetCard r (univ : Finset (Fin (m+1))),
      m.choose k * (k^(5*r) * m^(5*(m+1-r))))
    · apply sum_le_sum
      intro U hu
      refine card_biUnion_le.trans ?_
      have he := (mem_powersetCard.mp hu).2
      rw [sum_congr rfl (g := fun _ => k^(5*r) * m^(5*(m+1-r))) (by
        intro T ht; rw [hit_card, he,(mem_powersetCard.mp ht).2])]
      simp [card_powersetCard,k]
    · simp [card_powersetCard]
  have hle' : ((layer m r).card : ℝ) ≤ ((m+1).choose r : ℝ) *
      ((m.choose k : ℝ) * ((k:ℝ)^(5*r) * (m:ℝ)^(5*(m+1-r)))) := by exact_mod_cast hle
  apply hle'.trans
  have hmr : r ≤ m := by unfold majScale at hm; omega
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (hr.trans hmr)
  have hcard : (Fintype.card (Draw m) : ℝ) =
      (m:ℝ)^(5*r) * (m:ℝ)^(5*(m+1-r)) := by
    rw [← pow_add,show 5*r+5*(m+1-r) = 5*(m+1) by omega,pow_mul]
    simp [Draw]
  refine le_trans (b := ((m+1).choose r : ℝ) * (m.choose k : ℝ) * ((k:ℝ)/m)^(5*r) *
    (Fintype.card (Draw m) : ℝ)) ?_ (mul_le_mul_of_nonneg_right (layer_ratio hr hm rfl) (by positivity))
  rw [hcard,div_pow]
  exact le_of_eq (by field_simp)

private theorem partial_geom (s : ℕ) :
    ∑ i ∈ range s, (1/4:ℝ)^(i+1) = 1/3 - 1/3*(1/4:ℝ)^s := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem exists_expanding_maj5_spec (hm : 5 ≤ m) (hs : majScale*s ≤ m) :
    ∃ G : Maj5Spec m (m+1), IsMaj5BoundaryExpander G s := by
  classical
  let Bad := (range s).biUnion (fun i => layer m (i+1))
  have hp : 0 < (Fintype.card (Draw m) : ℝ) := by simp [Draw]; positivity
  have hbad : (Bad.card : ℝ) < (Fintype.card (Draw m) : ℝ) := by
    calc
      _ ≤ ∑ i ∈ range s, ((layer m (i+1)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range s) (t := fun i => layer m (i+1)))
      _ ≤ ∑ i ∈ range s, (1/4:ℝ)^(i+1) * (Fintype.card (Draw m) : ℝ) :=
        sum_le_sum fun i hi => layer_size (by omega)
          ((Nat.mul_le_mul_left _ (mem_range.mp hi)).trans hs)
      _ < _ := by
        rw [← sum_mul,partial_geom]
        apply mul_lt_of_lt_one_left hp
        have : 0 < (1/4:ℝ)^s := by positivity
        linarith
  have hex : ∃ ω : Draw m, ω ∉ Bad := by
    by_contra! hh
    have he : Bad = univ := eq_univ_of_forall hh
    rw [he,card_univ] at hbad
    exact lt_irrefl _ hbad
  obtain ⟨ω,hω⟩ := hex
  have hpad (i : Fin (m+1)) : ∃ V : Finset (Fin m), univ.image (ω i) ⊆ V ∧ V.card = 5 := by
    obtain ⟨V,hv,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (univ.image (ω i)))
      (card_image_le.trans (by simp) : (univ.image (ω i)).card ≤ 5) (by simpa using hm)
    exact ⟨V,hv,hc⟩
  choose V hv hc using hpad
  let H : Maj5Spec m (m+1) := ⟨V,hc⟩
  refine ⟨H,fun U hu => ?_⟩
  by_contra! hh
  have h1 : 1 ≤ U.card := by omega
  have hm' : 15*U.card/4 ≤ m := by unfold majScale at hs; omega
  obtain ⟨T,ht,_,hk⟩ := exists_subsuperset_card_eq (subset_univ (nbrs H U))
    (show (nbrs H U).card ≤ 15*U.card/4 by omega) (by simpa using hm')
  apply hω
  refine mem_biUnion.mpr ⟨U.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel h1]
  refine mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_biUnion.mpr
    ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hk⟩,?_⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
  split
  next hi => exact ht (var_sub H hi (hv i (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
  next => exact mem_univ _


theorem stretching_maj5_lower (hm : 5 ≤ m) (hs : majScale * (16*(D+5)) ≤ m) :
    ∃ (H : Maj5Spec m (m+1)) (b : Fin (m+1) → ZMod 2),
      IsMaj5BoundaryExpander H (16*(D+5)) ∧
      (∀ x, ¬ Solves H b univ x) ∧ IsEmpty (MajSyzygyDegDCert H b D) ∧ ¬ MajPC H b D 1 := by
  classical
  obtain ⟨H,h⟩ := exists_expanding_maj5_spec hm hs
  let f : (Fin m → ZMod 2) → (Fin (m+1) → ZMod 2) := fun x i => majority (H.vars i) x
  have hn : ¬ Function.Surjective f := by
    intro he
    have hl := Fintype.card_le_of_surjective f he
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_succ] at hl
    have : 0 < 2^m := by positivity
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨b,hb⟩ := hn
  exact ⟨H,b,h,fun x hx => hb x (funext fun i => hx i (mem_univ _)),
    (maj5_zmod2_syzygy_and_pc_omega_m H b h le_rfl).2⟩

/-- Applied to either eight-point fiber of a balanced four-bit predicate. -/
theorem four_bit_immunity_ceiling (A : Finset (Fin 4 → ZMod 2)) (h : A.card = 8) :
    ∃ p : BoolPoly 4, p ≠ 0 ∧ p.deg ≤ 2 ∧ ∀ x ∈ A, p.eval x = 0 := by
  classical
  let S := (monomialsLe 4 2).powerset
  let f : ↥S → ↥A → ZMod 2 := fun T x => (BoolPoly.mk T.val).eval x.val
  have hlt : Fintype.card (↥A → ZMod 2) < Fintype.card ↥S := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,h,ZMod.card]
    unfold S
    rw [card_powerset,card_monomialsLe_two]
    decide
  obtain ⟨U,V,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hd (T : ↥S) : (BoolPoly.mk T.val).deg ≤ 2 :=
    deg_le_iff.mpr fun M hm => (mem_monomialsLe M).mp ((mem_powerset.mp T.property) hm)
  refine ⟨BoolPoly.mk U.val + BoolPoly.mk V.val,?_,(deg_add_le _ _).trans
    (max_le (hd U) (hd V)),fun x hx => ?_⟩
  · intro hz
    have hh := add_right_cancel (hz.trans (BoolPoly.add_self (BoolPoly.mk V.val)).symm)
    exact hne (Subtype.ext (congrArg BoolPoly.supp hh))
  · rw [eval_add,f2_add_eq_zero_iff]
    exact congrFun he ⟨x,hx⟩

def gold4 (x : Fin 4 → ZMod 2) := x 0 + x 1 + x 2 * x 3

private theorem affine_eval {p : BoolPoly 4} (hp : p.deg ≤ 1)
    (a b c : Fin 4 → ZMod 2) : p.eval (a+b+c) = p.eval a + p.eval b + p.eval c := by
  unfold eval
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hs := (card_le_deg hS).trans hp
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [card_eq_zero.mp h]; simp
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
    simp

theorem gold4_immunity_two (b : ZMod 2) :
    (∃ p : BoolPoly 4, p ≠ 0 ∧ p.deg ≤ 2 ∧ ∀ x, gold4 x = b → p.eval x = 0) ∧
    (∀ p : BoolPoly 4, p.deg ≤ 1 → (∀ x, gold4 x = b → p.eval x = 0) → p = 0) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor
  · let p : BoolPoly 4 := BoolPoly.var 0 + BoolPoly.var 1 +
        BoolPoly.var 2 * BoolPoly.var 3 + const b
    have ev (x) : p.eval x = gold4 x + b := by simp [p,gold4]
    refine ⟨p,?_,?_,fun x hx => by rw [ev,hx,f2_add_eq_zero_iff]⟩
    · intro he
      have hh := ev ![b+1,0,0,0]
      rw [he,eval_zero] at hh
      simp [gold4,add_right_comm b 1 b,(f2_add_eq_zero_iff b b).mpr rfl] at hh
    · apply (deg_add_le _ _).trans
      apply max_le _ (by simp)
      apply (deg_add_le _ _).trans
      exact max_le ((deg_add_le _ _).trans (by simp)) ((deg_mul_le _ _).trans (by simp))
  · intro p hp hz
    apply ext_eval
    intro x
    rw [eval_zero]
    by_cases h : gold4 x = b
    · exact hz x h
    let w (u v : ZMod 2) : Fin 4 → ZMod 2 := ![b+x 1+u*v,x 1,u,v]
    have hw (u v) : p.eval (w u v) = 0 := by
      apply hz
      simp [gold4,w]
      linear_combination (x 1 + u*v) * h2
    have hh : gold4 x + b = 1 :=
      (f2_ne_zero_iff _).mp (fun he => h ((f2_add_eq_zero_iff _ _).mp he))
    unfold gold4 at hh
    have he : x = w (x 2 + 1) (x 3) + w (x 2) (x 3 + 1) + w (x 2 + 1) (x 3 + 1) := by
      funext j
      fin_cases j <;> simp [w]
      · linear_combination hh - (2*b + 2*x 1 + 2*x 2*x 3 + x 2 + x 3) * h2
      · linear_combination -(x 2 + 1) * h2
      · linear_combination -(x 3 + 1) * h2
    rw [he,affine_eval hp,hw,hw,hw,zero_add,zero_add]

end RhoFloor.Frontier.Track47
