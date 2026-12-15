module

public import RhoFloor.Frontier.Track84Spacing

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {m t k : ℕ} {X I : Type}

theorem product_cost {S : Space X} (ho : 1 ≤ S) (s : Finset I)
    (a : I → Word X) (ha : ∀ i ∈ s, a i ∈ S) :
    ∃ P, Program S (s.card-1) P ∧ (∏ i ∈ s, a i) ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.start,by rw [prod_empty]; exact one_le.mp ho⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    have h := ha i (mem_insert_self ..)
    by_cases e : s = ∅
    · subst s; simp only [prod_empty,mul_one,card_empty]; exact ⟨_,.start,h⟩
    obtain ⟨P,p,hp⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    rw [show s.card+1-1 = s.card-1+1 by omega]
    exact ⟨_,p.gate (p.le h) hp,new_mem _ _⟩

abbrev Controls (a : Fin m) := {i : Fin m // i ≠ a}

def readBit (a : Fin m) (c : Word (Controls a)) (i : Fin m) :=
  if h : i ≠ a then c ⟨i,h⟩ else (1 : B)

def breaker (M : Finset (Fin m)) (a : Fin m) (c : Word (Controls a)) (i : Fin m) :=
  if i = a then 1 + ∏ j ∈ M.erase a, readBit a c j else readBit a c i

variable {M : Finset (Fin m)} {a : Fin m}

theorem breaker_cost (ha : a ∈ M) : Computes (breaker M a) (M.card-2) := by
  have h (j : Fin m) (hj : j ≠ a) : coords (readBit a) j ∈ vars (Controls a) := by
    unfold coords readBit
    simp only [dite_eq_left hj]
    exact aff_mem (coords id) (⟨j,hj⟩ : Controls a)
  obtain ⟨P,p,hp⟩ := product_cost (aff_one _) (M.erase a) (coords (readBit a))
    (fun j hj => h j (mem_erase.mp hj).1)
  rw [card_erase_of_mem ha,Nat.sub_sub] at p
  refine ⟨_,p,aff_le ((aff_one _).trans p.le) ?_⟩
  intro i
  by_cases hi : i = a
  · subst i
    convert add_mem (p.le (one_le.mp (aff_one _))) hp using 1
    ext
    simp [coords,breaker]
  unfold coords breaker
  simp only [ite_eq_right hi]
  exact p.le (h i hi)

theorem breaker_reset (_ha : a ∈ M) (c : Word (Controls a)) : ∃ j, breaker M a c j = 0 := by
  by_cases h : ∃ j ∈ M.erase a, readBit a c j = 0
  · obtain ⟨j,hj,hz⟩ := h
    exact ⟨j,by simp [breaker,(mem_erase.mp hj).1,hz]⟩
  have hh := prod_eq_one (s := M.erase a) (f := readBit a c)
    (fun j hj => (bit _).resolve_left (fun e => h ⟨j,hj,e⟩))
  exact ⟨a,by simp [breaker,hh]⟩

theorem breaker_varies (ha : a ∈ M) (hm : 2 ≤ M.card) (i : Fin m) :
    ∃ u v, breaker M a u i + breaker M a v i = 1 := by
  refine ⟨0,1,?_⟩
  by_cases hi : i = a
  · subst i
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (M.erase a).card by rw [card_erase_of_mem ha]; omega)
    have h0 := prod_eq_zero (f := readBit a 0) hj (by simp [readBit,(mem_erase.mp hj).1])
    have h1 := prod_eq_one (s := M.erase a) (f := readBit a 1) (fun i _ => by simp [readBit])
    simp [breaker,h0,h1]
  simp [breaker,readBit,hi]

theorem breaker_pin (ha : a ∈ M) {b i : Fin m} (hb : b ∈ M) (hbi : b < i)
    (h : ∀ j ∈ M, j ≤ b ∨ i ≤ j) (z : Word (Option ↥(exposed M b i))) :
    breaker M a (fun j => pin b i (exposed M b i) z j.val) = pin b i (exposed M b i) z := by
  let c := pin b i (exposed M b i) z
  have he (j : Fin m) (hj : j ≠ a) :
      readBit a (fun l => c l.val) j = c j := by simp [readBit,hj]
  have ho (j) (hj : j ∈ M) (hne : j ≠ b) : c j = 1 := by
    have hn : ¬ (b < j ∧ j < i) := by have := h j hj; omega
    have hh : j ∉ exposed M b i := by simp [exposed,hj]
    simp [c,pin,hne,dist_between hbi,hn,hh]
  funext j
  change breaker M a (fun l => c l.val) j = c j
  rw [breaker]
  split
  · subst j
    by_cases hab : a = b
    · subst a
      rw [prod_eq_one (fun j hj => (he j (mem_erase.mp hj).1).trans
        (ho j (mem_erase.mp hj).2 (mem_erase.mp hj).1)),twice]
      simp [c,pin]
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hab,hb⟩)
      ((he b (Ne.symm hab)).trans (by simp [c,pin])),add_zero,ho a ha hab]
  exact he _ (by assumption)

variable [NeZero m]

theorem breaker_inverse (ha : a ∈ M) :
    Function.LeftInverse (twoPass (breaker M a)) (cycleMap (breaker M a)) ∧
    Function.RightInverse (twoPass (breaker M a)) (cycleMap (breaker M a)) := by
  classical
  have h : Function.LeftInverse (twoPass (breaker M a)) (cycleMap (breaker M a)) :=
    fun _ => twoPass_left (breaker_reset ha _)
  exact ⟨h,h.rightInverse_of_surjective
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h.injective,rfl⟩).surjective⟩

def brokenPerm (ha : a ∈ M) : Equiv.Perm (PairBits (Controls a) m) :=
  ⟨_,_,(breaker_inverse ha).1,(breaker_inverse ha).2⟩

theorem broken_lower (h : 2 ≤ t) (h' : t < m) (ha : a ∈ marks h h')
    {G} (hg : SectionOf (cycleMap (breaker (marks h h') a)) G) (hk : Computes G k) :
    2*m-2*t-gap m t ≤ k := by
  classical
  let D := (marks h h')ᶜ
  have hD : D.card = m-t := by rw [show D = _ from rfl,card_compl,Fintype.card_fin,marks_size]
  let : Nonempty ↥D := (card_pos.mp (by omega : 0 < D.card)).to_subtype
  choose b hb hl hu hn using fun i : D => prev_mark h h' i.val (mem_compl.mp i.property)
  let s (i : D) := exposed (marks h h') (b i) i.val
  have hi (i : D) : i.val ∈ s i :=
    mem_sdiff.mpr ⟨i.property,by simp⟩
  have hs (i : D) : m-t-gap m t < (s i).card := by
    have hh : m - t - (i.val-(b i).val-1) ≤ (s i).card := by
      simpa [marks_size,s] using (exposed_size (M := marks h h') (b := b i) (i := i.val))
    have := card_pos.mpr ⟨_,hi i⟩
    have := hu i
    have := hl i
    omega
  have he (i : D) j (hj : j ∈ s i) : j ≠ b i ∧ distance (b i) j ≤ distance (b i) i.val := by
    obtain ⟨e,f⟩ := mem_sdiff.mp hj
    exact ⟨fun hh => mem_compl.mp e (hh.symm ▸ hb i), le_of_not_gt fun hh =>
      f (mem_filter.mpr ⟨mem_univ _,(dist_between (hl i)).mp hh⟩)⟩
  have hh := cycle_lower hg hk Subtype.val b Subtype.val_injective s hi hs he
    (fun i z j => pin (b i) i.val (s i) z j.val)
    (fun i j => pin_aff _ _ _ j.val) (fun i => breaker_pin ha (hb i) (hl i) (hn i))
  rw [Fintype.card_coe,hD] at hh
  omega

theorem broken_bounds (h : 2 ≤ t) (h' : t < m) (ha : a ∈ marks h h') :
    let F := brokenPerm ha
    Fintype.card (Controls a ⊕ Fin m) = 2*m-1 ∧
    Computes F (m+t-2) ∧ (∀ k, Computes F k → m ≤ k) ∧
    Computes F.symm (2*m+t-4) ∧ (∀ k, Computes F.symm k → 2*m-2*t-gap m t ≤ k) := by
  have hM := marks_size h h'
  obtain ⟨p,q⟩ := cycle_cost (breaker_cost ha)
  rw [hM,show t-2+m = m+t-2 by omega] at p
  rw [hM,show t-2+(2*m-2) = 2*m+t-4 by omega] at q
  refine ⟨?_,p,fun _ hc => cycle_forward hc (breaker_varies ha (by omega)),q,fun _ hc =>
    broken_lower h h' ha (twoPass_section _) hc⟩
  unfold Controls
  simp [Fintype.card_subtype_compl]
  omega

end RhoFloor.Track84
