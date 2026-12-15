module
public import RhoFloor.Frontier.Track91Blocks

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

theorem split_rank {X Y : Type} [Fintype X] [AddCommGroup Y] [Module B Y]
    (D : Word X →ₗ[B] Y) (U : Space X) :
    finrank B (U.map D) + dim (U ⊓ D.ker) = dim U := by
  have h := (D.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,range_subtype,LinearMap.ker_comp] at h
  unfold dim
  rw [← (D.ker.submoduleOfEquivInf U).finrank_eq]
  exact h

theorem balance {X Y : Type} [Fintype X] [AddCommGroup Y] [Module B Y]
    (D : Word X →ₗ[B] Y) {U V : Space X} (h : U ≤ V) :
    finrank B (V.map D) + dim U ≤ finrank B (U.map D) + dim V := by
  have h' : dim (U ⊓ D.ker) ≤ dim (V ⊓ D.ker) := finrank_mono (inf_le_inf_right _ h)
  have := split_rank D U
  have := split_rank D V
  omega

variable {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {P W : Space (Grid I)} {f g : Word (Grid I)} {i : ι}
open scoped Classical
variable [DecidableEq ι] [Fintype ι] [∀ i, Fintype (I i)]

omit [DecidableEq ι] in
theorem historical_rank (s : Finset ι) (W : Space (Grid I)) :
    mu s W + dim (W ⊓ J I s) = dim W ∧
    mu s W + dim (J I s) = dim (W ⊔ J I s) := by
  have h := split_rank (J I s).mkQ W
  rw [ker_mkQ] at h
  have e := finrank_sup_add_finrank_inf_eq W (J I s)
  exact ⟨h,by unfold mu dim at *; omega⟩

omit [DecidableEq ι] in
theorem unmixed_iff : mu s W = 0 ↔ W ≤ J I s := by
  have h := (historical_rank s W).1
  constructor
  · intro e
    have he : W ⊓ J I s = W := eq_of_le_of_finrank_le inf_le_left (by rw [e,zero_add] at h; exact h.ge)
    exact he ▸ (show W ⊓ J I s ≤ J I s from inf_le_right)
  intro e
  rw [inf_eq_left.mpr e] at h
  omega

theorem input_loss (s : Finset ι) (i : ι) :
    dim (A I s) + 1 ≤ dim (A I (s.erase i)) + dim (vars (I i)) := by
  let U := A I (s.erase i)
  let L := (vars (I i)).map (liftAt I i)
  have h : A I s ≤ U ⊔ L := by
    apply bank_le (unitA.trans le_sup_left)
    intro j hj a ha
    by_cases e : j = i
    · subst j; exact mem_sup_right (mem_map_of_mem ha)
    exact mem_sup_left (bank_mem (mem_erase.mpr ⟨e,hj⟩) ha)
  have ho : (1 : Space (Grid I)) ≤ U ⊓ L :=
    le_inf unitA (one_le.mpr ⟨1,one_le.mp (aff_one _),rfl⟩)
  have e := finrank_sup_add_finrank_inf_eq U L
  have hd := finrank_mono ho
  rw [show finrank B (1 : Space (Grid I)) = 1 from dim_one] at hd
  exact (Nat.add_le_add (finrank_mono h) hd).trans (e.le.trans
    (Nat.add_le_add_left (finrank_map_le _ _) _))

theorem projection_gain {X Y : Type} [Fintype X] [Fintype Y] {U V : Space X}
    {S : Space Y} (D : Word X →ₗ[B] Word Y) (hu : U ≤ V)
    (h : U.map D ≤ S) : dim U + finrank B ((V.map D).map S.mkQ) ≤ dim V := by
  have he : U ≤ V ⊓ (S.mkQ.comp D).ker := le_inf hu (fun _ hx =>
    (Submodule.Quotient.mk_eq_zero S).mpr (h (mem_map_of_mem hx)))
  rw [add_comm,← Submodule.map_comp]
  exact (Nat.add_le_add_left (finrank_mono he) _).trans (split_rank _ _).le

omit [Fintype ι] [∀ i, Fintype (I i)] in
theorem survives {F : ∀ i, Word (I i) → Word (O i)}
    (hw : Solves s F W) (i : ι) (v : Grid I → Word (I i)) :
    Solves (s.erase i) F (W.map (pull (fun x => Function.update x i (v x)))) := by
  intro j hj k
  exact ⟨_,hw _ (mem_erase.mp hj).2 k,funext fun x =>
    congrArg (coords (F j) k) (Function.update_of_ne (mem_erase.mp hj).1 _ x)⟩

omit [Fintype ι] [∀ i, Fintype (I i)] in
theorem restore (i : ι) (p : Program (A I s) t P) (hp : P ≤ J I s)
    {a : Word (Grid I)} (ha : a ∈ P) :
    liftAt I i (pull (injectAt I i) a) ∈ P := by
  have he : liftAt I i (pull (injectAt I i) a) =
      a + pull (clearAt I i) a + (fun _ => a 0) := by
    ext x
    change a (injectAt I i (x i)) = a x + a (clearAt I i x) + a 0
    have h := rectangle (hp ha) i x (x i)
    rw [Function.update_eq_self] at h
    rw [h,add_assoc,twice,add_zero]
  rw [he]
  exact add_mem (add_mem ha (prefix_split p hp i (mem_map_of_mem ha))) (con (unitA.trans p.le) _)

omit [Fintype ι] [∀ i, Fintype (I i)] in
theorem local_replay (hi : i ∈ s) (p : Program (A I s) t P) (hp : P ≤ J I s) :
    Program (vars (I i)) t (P.map (pull (injectAt I i))) ∧
    Program (A I (s.erase i)) t (P.map (pull (clearAt I i))) ∧
    P = P.map (pull (clearAt I i)) ⊔ (P.map (pull (injectAt I i))).map (liftAt I i) ∧
    (P.map (pull (clearAt I i))).map (pull (injectAt I i)) = 1 := by
  have q := precompose p (injectAt I i)
  have r := precompose p (clearAt I i)
  change Program ((A I s).map (pull (injectAt I i))) _ _ at q
  change Program ((A I s).map (pull (clearAt I i))) _ _ at r
  rw [A,project_bank hi (aff_one _)] at q
  rw [A,clear_bank] at r
  refine ⟨q,r,le_antisymm ?_ (sup_le (prefix_split p hp i) ?_),le_antisymm ?_ ?_⟩
  · intro a ha
    have h : a = pull (clearAt I i) a +
        (liftAt I i (pull (injectAt I i) a) + (fun _ => a 0)) :=
      funext (split_block (hp ha) i)
    rw [h]
    exact add_mem (mem_sup_left (mem_map_of_mem ha))
      (add_mem (mem_sup_right (mem_map_of_mem (mem_map_of_mem ha)))
        (mem_sup_left (con (unitA.trans r.le) _)))
  · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact restore i p hp ha
  · rintro _ ⟨_,⟨a,_,rfl⟩,rfl⟩
    change (fun w => a (Function.update (Function.update (0 : Grid I) i w) i 0)) ∈ _
    simp only [Function.update_idem,show Function.update (0 : Grid I) i 0 = 0 from
      Function.update_eq_self i 0]
    exact con le_rfl _
  exact one_le.mpr ⟨1,one_le.mp (unitA.trans r.le),rfl⟩

theorem local_charge {F : ∀ i, Word (I i) → Word (O i)} {c : ℕ}
    (hi : i ∈ s) (p : Program (A I s) t W) (hp : W ≤ J I s)
    (h : Solves s F W) (hc : Exact (F i) c) :
    debt (s.erase i) (W.map (pull (clearAt I i))) + c ≤ debt s W := by
  obtain ⟨q,r,_,e⟩ := local_replay hi p hp
  let D := pull (injectAt I i)
  have hv : aff (coords (F i)) ≤ W.map D :=
    aff_le ((aff_one _).trans q.le) fun k =>
      ⟨_,h i hi k,funext fun x => congrArg (coords (F i) k) (Function.update_self ..)⟩
  obtain ⟨j,hj,ej⟩ := q.compact
  have hl := hc.2 j ⟨_,hj,hv⟩
  have hb := balance D (prefix_split p hp i)
  change dim (W.map (pull (injectAt I i))) + _ ≤ dim
    ((W.map (pull (clearAt I i))).map (pull (injectAt I i))) + _ at hb
  rw [e,dim_one] at hb
  have he := input_loss (I := I) s i
  have hr : dim (A I (s.erase i)) ≤ dim (W.map (pull (clearAt I i))) := finrank_mono r.le
  unfold debt
  omega

theorem unmixed_bound {F : ∀ i, Word (I i) → Word (O i)} {c : ℕ}
    (p : Program (A I s) t W) (hp : mu s W = 0) (h : Solves s F W)
    (hc : ∀ i ∈ s, Exact (F i) c) : s.card*c ≤ debt s W := by
  induction s using Finset.strongInductionOn generalizing W with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi⟩ := hn
      have hw := unmixed_iff.mp hp
      have hr := (local_replay hi p hw).2.1
      have hz : W.map (pull (clearAt I i)) ≤ J I (s.erase i) := by
        have hh := Submodule.map_mono (f := pull (clearAt I i)) hw
        rw [J,clear_bank] at hh
        exact hh
      have hh := ih _ (erase_ssubset hi) hr (unmixed_iff.mpr hz)
        (survives h i (fun _ => 0)) (fun _ hj => hc _ (mem_erase.mp hj).2)
      have he := card_erase_add_one hi
      calc
        _ = ((s.erase i).card+1)*c := by rw [he]
        _ ≤ _ := by
          rw [Nat.succ_mul]
          exact (Nat.add_le_add_right hh c).trans (local_charge hi p hw h (hc i hi))
    simp [not_nonempty_iff_eq_empty.mp hn]

end RhoFloor.Track91
