module
public import RhoFloor.Frontier.Track91History

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

open scoped Classical
variable {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {P W : Space (Grid I)} {f g : Word (Grid I)} {i : ι}
variable [DecidableEq ι]
private theorem quad_inc {K : Type} : vars K ≤ vars K ^ 2 := by
  rw [sq]
  intro a ha
  simpa using mul_mem_mul ha (one_le.mp (aff_one (coords (id : Word K → _))))

private theorem low_slice (hi : i ∈ s) :
    (A I s).map (pull (injectAt I i)) ≤ vars (I i) ^ 2 := by
  rw [A,project_bank hi (aff_one _)]
  exact quad_inc

private theorem see_output {F : ∀ i, Word (I i) → Word (O i)} (hi : i ∈ s)
    (hw : A I s ≤ W) (h : Solves s F W) :
    aff (coords (F i)) ≤ W.map (pull (injectAt I i)) := by
  have hm := Submodule.map_mono (f := pull (injectAt I i)) hw
  rw [A,project_bank hi (aff_one _)] at hm
  exact aff_le ((aff_one _).trans hm) fun k =>
    ⟨_,h i hi k,funext fun x => congrArg (coords (F i) k) (Function.update_self ..)⟩

variable [Fintype ι] [∀ i, Fintype (I i)]

omit [Fintype ι] in
private theorem choose_bit (hi : i ∈ s) (ha : f ∈ A I s) {v : Word (I i)}
    (hv : f (injectAt I i v) + f 0 = 1) :
    ∃ k, f (injectAt I i (Pi.single k 1)) + f 0 = 1 := by
  let a := pull (injectAt I i) f
  have hz : a 0 = f 0 := congrArg f (Function.update_eq_self i 0)
  have hh := mem_map_of_mem (f := pull (injectAt I i)) ha
  rw [A,project_bank hi (aff_one _)] at hh
  have he : a ∈ vars (I i) := hh
  by_contra! n
  have h (r : Finset (I i)) : a (∑ k ∈ r, v k • Pi.single k 1) = a 0 := by
    induction r using Finset.induction_on with
    | empty => simp
    | insert k r hk ih =>
      rw [sum_insert hk,difference_aff he,ih,add_assoc,twice,add_zero]
      rcases bit (v k) with h|h
      · rw [h,zero_smul]
      rw [h,one_smul,hz]
      exact (show ∀ x y : B, x+y ≠ 1 → x=y by decide) _ _ (n k)
  have hh' := h univ
  rw [show ∑ k, v k • Pi.single k 1 = v by ext; simp [Pi.single_apply],hz] at hh'
  change a v + f 0 = 1 at hv
  simp [hh'] at hv

theorem affine_elimination {F : ∀ i, Word (I i) → Word (O i)}
    (p : Program (A I s) t W) (h : Solves s F W)
    (hn : ¬ W ≤ A I s) :
    ∃ i ∈ s, ∃ k u a b, a ∈ A I s ∧ b ∈ A I s ∧ a*b ∈ W ∧ a*b ∉ A I s ∧
      u ∈ A I (s.erase i) ∧
      let T := pull (replaceBit i (Pi.single k 1) u)
      T (a*b) = 0 ∧ (∀ l, T (liftAt I i (coords (F i) l)) ∈ A I (s.erase i)) ∧
      Program (A I (s.erase i)) t (W.map T) ∧ Solves (s.erase i) F (W.map T) ∧
      debt (s.erase i) (W.map T) + (cubicRank (F i)+1) ≤ debt s W := by
  obtain ⟨_,_,_,hP,_,a,ha,b,hb,hm,hq⟩ := first_exit le_rfl p hn
  have hv : a ≠ fun _ => a 0 := by
    intro e; apply hq
    rw [e]; exact unary unitA (hP hb) (fun z => a 0*z)
  obtain ⟨i,hi,v,hv⟩ := varying (separate (hP ha)) hv
  obtain ⟨k,hk⟩ := choose_bit hi (hP ha) hv
  let u := pull (clearAt I i) a
  let D := pull (replaceBit i (Pi.single k 1) u)
  let R := A I (s.erase i)
  have hu : u ∈ R := by
    have e := mem_map_of_mem (f := pull (clearAt I i)) (hP ha)
    rw [A,clear_bank] at e
    exact e
  have hz : D (a*b) = 0 := kill_factor (separate (hP ha)) hk b
  have hl : (A I s).map D ≤ R := change_bank _ le_rfl hu
  have he : R ≤ W.map D := by
    have e : R = (A I s).map (pull (clearAt I i)) := (clear_bank s i _).symm
    rw [e]
    rintro _ ⟨d,hd,rfl⟩
    have hh : pull (clearAt I i) d ∈ A I s := prefix_split .start separate i (mem_map_of_mem hd)
    exact ⟨_,p.le hh,fix_other ..⟩
  have r : Program R t (W.map D) := by
    have r := chain .start (precompose p (replaceBit i (Pi.single k 1) u)) hl
    change Program R (0+t) (R ⊔ W.map D) at r
    rwa [zero_add,sup_eq_right.mpr he] at r
  have hx (l) : D (liftAt I i (coords (F i) l)) ∈ R := by
    change (fun x : Grid I => F i (Function.update x i (u x • Pi.single k 1) i) l) ∈ R
    simp only [Function.update_self]
    exact unary unitA hu (fun z => F i (z • Pi.single k 1) l)
  refine ⟨i,hi,k,u,a,b,hP ha,hP hb,hm,hq,hu,hz,hx,r,survives h i _,?_⟩
  let U := W ⊓ R.comap D
  let L := pull (injectAt I i)
  have hw : plus (A I s) (a*b) ≤ U :=
    plus_le (le_inf p.le (map_le_iff_le_comap.mp hl))
      ⟨hm,show D (a*b) ∈ R by rw [hz]; exact zero_mem _⟩
  have lo : (plus (A I s) (a*b)).map L ≤ vars (I i)^2 := by
    apply map_le_iff_le_comap.mpr
    apply plus_le (map_le_iff_le_comap.mp (low_slice hi))
    have ee : (A I s).map L = vars (I i) := project_bank hi (aff_one _)
    have h₁ := mem_map_of_mem (f := L) (hP ha)
    have h₂ := mem_map_of_mem (f := L) (hP hb)
    rw [ee] at h₁ h₂
    change L a * L b ∈ vars (I i)^2
    rw [sq]; exact mul_mem_mul h₁ h₂
  have ho : aff (coords (F i)) ≤ U.map L := by
    refine aff_le ?_ ?_
    · exact one_le.mpr ⟨1,one_le.mp (unitA.trans (le_trans le_sup_left hw)),rfl⟩
    intro l
    exact ⟨_,⟨h i hi l,hx l⟩,funext fun x =>
      congrArg (coords (F i) l) (Function.update_self ..)⟩
  have hd : dim (plus (A I s) (a*b)) + cubicRank (F i) ≤ dim U :=
    (Nat.add_le_add_left (finrank_mono (Submodule.map_mono ho)) _).trans (projection_gain L hw lo)
  rw [dim_new hq] at hd
  have ht : dim (W.map D) + dim U ≤ dim R + dim W :=
    (balance D (show U ≤ W from inf_le_left)).trans (Nat.add_le_add_right
      (finrank_mono (show U.map D ≤ R from map_le_iff_le_comap.mpr inf_le_right)) _)
  have hy : dim R ≤ dim (W.map D) := finrank_mono he
  change dim (W.map D) - dim R + _ ≤ dim W - dim (A I s)
  omega

omit [DecidableEq ι] in
theorem unequal_bound {F : ∀ i, Word (I i) → Word (O i)}
    (p : Program (A I s) t W) (h : Solves s F W) (hr : ∀ i ∈ s, 0 < cubicRank (F i)) :
    debt s W ≤ t ∧ ∑ i ∈ s, (cubicRank (F i) + 1) ≤ debt s W := by
  refine ⟨Nat.sub_le_iff_le_add'.mpr p.cost,?_⟩
  induction s using Finset.strongInductionOn generalizing W with
  | _ s ih =>
    by_cases he : s.Nonempty
    · have hn : ¬ W ≤ A I s := by
        intro hw
        obtain ⟨i,hi⟩ := he
        have hh := (see_output hi p.le h).trans ((Submodule.map_mono hw).trans (low_slice hi))
        have hz : residue (F i) = ⊥ := eq_bot_iff.mpr (map_le_iff_le_comap.mpr
          fun _ ha => show (vars (I i)^2).mkQ _ ∈ (⊥ : Submodule B _) from
            (Submodule.Quotient.mk_eq_zero _).mpr (hh ha))
        have := hr i hi
        rw [cubicRank,hz,finrank_bot] at this
        omega
      obtain ⟨i,hi,_,_,_,_,_,_,_,_,_,_,_,q,hq,hd⟩ := affine_elimination p h hn
      have hh := ih _ (erase_ssubset hi) q hq (fun _ hj => hr _ (mem_erase.mp hj).2)
      rw [← sum_erase_add _ _ hi]
      exact (Nat.add_le_add_right hh _).trans hd
    simp [not_nonempty_iff_eq_empty.mp he]

end RhoFloor.Track91
