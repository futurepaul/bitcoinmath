module
public import RhoFloor.Frontier.Track65Retraction
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
namespace RhoFloor.Track65
open Track59 Equiv Finset Module
noncomputable section

section Lock

/-- The partial path on Fin m has a forward edge from i to i+1
and a backward edge in the opposite direction. Complete the two
permutations on one additional state, closing only one edge there. -/
def locked (m : ℕ) := Equiv.swap 0 (Fin.last m) * finRotate (m+1)

lemma locked_walk (m j : ℕ) (hj : j < m) :
    (locked m ^ j) 0 = (⟨j,by omega⟩ : Fin (m+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply,ih (by omega),locked,Perm.mul_apply,finRotate_of_lt (by omega)]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Fin.ext_iff]; omega)

lemma open_walk (m j : ℕ) (hj : j ≤ m) :
    (finRotate (m+1) ^ j) 0 = (⟨j,by omega⟩ : Fin (m+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply,ih (by omega),finRotate_of_lt (by omega)]

/-- The positive powers of the forward partial transition starting at zero.
The reverse transition follows the same edges backwards. -/
def stallRead (m j : ℕ) : Option (Fin m) :=
  if h : j < m then some ⟨j,h⟩ else none

def stallNext {m : ℕ} (q : Fin m) := stallRead m (q.val+1)

lemma stallStep (m j : ℕ) :
    (stallRead m j).bind stallNext = stallRead m (j+1) := by
  by_cases h : j < m
  · simp [stallRead,h,stallNext]
  · simp [stallRead,h,show ¬ j+1 < m by omega]

theorem stallings_readable (m j : ℕ) (hj : j ≤ m) :
    (stallRead m j).map Fin.castSucc = some ((finRotate (m+1)^j) 0) ↔ j < m := by
  rw [open_walk _ _ hj]
  by_cases h : j < m
  · simp [stallRead,h]
  · simp [stallRead,h]

def sectorA : FreeGroup (Fin 2) := FreeGroup.of 0
def sectorB : FreeGroup (Fin 2) := FreeGroup.of 1

theorem stallings_threeSector_not_mem_prevSubgroup (m : ℕ) (hm : 1 ≤ m) :
    sectorA^m * sectorB^m ∉ Subgroup.closure
      {w | ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ w = sectorA^j * sectorB^j} := by
  let ρ : FreeGroup (Fin 2) →* Perm (Fin (m+1)) :=
    FreeGroup.lift (fun i => if i = 0 then (locked m)⁻¹ else finRotate (m+1))
  let H := (MulAction.stabilizer (Perm (Fin (m+1))) (0 : Fin (m+1))).comap ρ
  have e (j : ℕ) : sectorA^j * sectorB^j ∈ H ↔
      (finRotate (m+1)^j) 0 = (locked m^j) 0 := by
    change ρ (sectorA^j * sectorB^j) 0 = 0 ↔ _
    simp only [ρ,sectorA,sectorB,map_mul,map_pow,FreeGroup.lift_apply_of,↓reduceIte,
      one_ne_zero,inv_pow,Perm.mul_apply]
    exact Equiv.symm_apply_eq _
  have sub : Subgroup.closure {w | ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ w = sectorA^j * sectorB^j} ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro w ⟨j,_,hj,rfl⟩
    have hw := (stallings_readable m j hj.le).mpr hj
    simp only [stallRead,hj,↓reduceDIte,Option.map_some,Option.some.injEq] at hw
    exact (e j).mpr (hw.symm.trans (locked_walk m j hj).symm)
  intro h
  have h' := (e m).mp (sub h)
  have hfix : (locked m ^ m) (Fin.last m) = Fin.last m := by
    have h0 : locked m (Fin.last m) = Fin.last m := by
      rw [locked,Perm.mul_apply,finRotate_last,swap_apply_left]
    exact Function.IsFixedPt.perm_pow h0 m
  have he : (0 : Fin (m+1)) = Fin.last m :=
    (locked m ^ m).injective (h'.symm.trans ((open_walk m m le_rfl).trans hfix.symm))
  have := congrArg Fin.val he
  simp at this
  omega
end Lock

section Variation
variable {k : ℕ} {G E : Type} [Group G] [NormedAddCommGroup E]
variable (C : (Fin k → G) → E) {D : ℝ}

/-- Works for any norm, in particular the sum norm on a finite vector. -/
theorem fk_quasimorphism_additive_split (hk : 1 ≤ k)
    (h : ∀ x y, ‖C (x*y) - C x - C y‖ ≤ D) (g : Fin k → G) :
    ‖C g - ∑ i, C (Pi.mulSingle i (g i))‖ ≤ ((k-1:ℕ):ℝ)*D := by
  let v (s : Finset (Fin k)) : Fin k → G := fun i => if i ∈ s then g i else 1
  have aux (s : Finset (Fin k)) (hs : s.Nonempty) :
      ‖C (v s) - ∑ i ∈ s, C (Pi.mulSingle i (g i))‖ ≤ ((s.card-1:ℕ):ℝ)*D := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi ih =>
      have ev : v (insert i s) = Pi.mulSingle i (g i) * v s := by
        funext j
        by_cases he : j = i <;> simp [v,he,hi,Pi.mulSingle_eq_of_ne]
      rw [sum_insert hi,card_insert_of_notMem hi]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · have hv : v ∅ = 1 := by funext j; simp [v]
        rw [ev,hv]; simp
      have hc := card_pos.mpr hne
      rw [ev]
      apply le_trans _ ((add_le_add (h (Pi.mulSingle i (g i)) (v s)) (ih hne)).trans_eq
        (by rw [Nat.add_sub_cancel, Nat.cast_sub hc,Nat.cast_one]; ring))
      apply le_trans _ (norm_add_le _ _)
      exact le_of_eq (by congr 1; abel)
  simpa [v] using aux univ ⟨⟨0,hk⟩,mem_univ _⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinate t is cumulative variation along each projected walk.
Columns are indexed by arbitrary tuples of visits. -/
theorem fk_totalVariation_rank_ceiling {I : Type} (hk : 1 ≤ k) (s : ℕ) (hs : 0 < s)
    (h : ∀ x y, ‖C (x*y) - C x - C y‖ ≤ D)
    (x : I → Fin k → G) (t : Fin k → I → ℝ) (V : Fin k → ℝ)
    (hv : ∀ i, 0 ≤ V i) (ht : ∀ i j, t i j ∈ Set.Icc 0 (V i))
    (hw : ∀ i j l, ‖C (Pi.mulSingle i (x j i)) - C (Pi.mulSingle i (x l i))‖ ≤
      |t i j - t i l|) :
    ∃ A : I → E, finrank ℝ (Submodule.span ℝ (Set.range A)) ≤ s+k ∧
      ∀ j, ‖C (x j) - A j‖ ≤ k * ((∑ i, V i) / s) + ((k-1:ℕ):ℝ)*D := by
  classical
  let δ := (∑ i, V i) / s
  have nn : 0 ≤ δ := div_nonneg (sum_nonneg fun i _ => hv i) (by positivity)
  let q (i : Fin k) := ⌊V i / δ⌋₊
  let b (i : Fin k) (j : I) := ⌊t i j / δ⌋₊
  have hb (i j) : b i j ≤ q i := Nat.floor_mono (div_le_div_of_nonneg_right (ht i j).2 nn)
  have hsum : ∑ i, q i ≤ s := by
    by_cases he : δ = 0
    · simp [q,he]
    have hp : 0 < δ := lt_of_le_of_ne nn (Ne.symm he)
    have hh := sum_le_sum (s := univ) fun i _ => Nat.floor_le (div_nonneg (hv i) nn)
    rw [← Finset.sum_div,← Nat.cast_sum] at hh
    apply Nat.cast_le (α := ℝ) |>.mp
    refine hh.trans ?_
    rw [div_le_iff₀ hp,show (s:ℝ)*δ = ∑ i, V i by unfold δ; field_simp]
  let J := Σ i, Fin (q i+1)
  let idx (i : Fin k) (j : I) : J := ⟨i,b i j,Nat.lt_succ_of_le (hb i j)⟩
  let row (i : Fin k) (j : I) := C (Pi.mulSingle i (x j i))
  let Y (w : J) := if he : ∃ j, b w.1 j = w.2.val then row w.1 he.choose else 0
  have hy (i j) : ‖row i j - Y (idx i j)‖ ≤ δ := by
    have he : ∃ l, b i l = b i j := ⟨j,rfl⟩
    change ‖row i j - (if h : ∃ l, b i l = b i j then row i h.choose else 0)‖ ≤ δ
    rw [dite_eq_left he]
    apply (hw i j he.choose).trans
    by_cases hp : δ = 0
    · have hz : ∑ i, V i = 0 := (div_eq_zero_iff.mp hp).resolve_right (by positivity)
      have hi := single_le_sum (f := V) (fun i _ => hv i) (mem_univ i)
      have h1 := ht i j
      have h2 := ht i he.choose
      rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    have hd := lt_of_le_of_ne nn (Ne.symm hp)
    have hh (l : I) : (b i l:ℝ)*δ ≤ t i l ∧ t i l < (b i l + 1:ℝ)*δ :=
      ⟨(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (ht i l).1 nn)),
        (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
    have hx := hh he.choose
    rw [he.choose_spec] at hx
    rw [abs_le]; constructor <;> linarith [hh j]
  refine ⟨fun j => ∑ i, Y (idx i j),?_,fun j => ?_⟩
  · have hc : Fintype.card J ≤ s+k := by
      simp [J,Fintype.card_sigma,sum_add_distrib]; exact hsum
    have sub : Submodule.span ℝ (Set.range (fun j => ∑ i, Y (idx i j))) ≤
        Submodule.span ℝ (Set.range Y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_,rfl⟩
    exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card Y).trans hc)
  · have ht' := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ => hy i j)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht'
    have hh := fk_quasimorphism_additive_split C hk h (x j)
    apply le_trans _ (add_le_add ht' hh)
    apply le_trans _ (norm_add_le _ _)
    exact le_of_eq (by unfold row; congr 1; abel)
end Variation
end
end RhoFloor.Track65
