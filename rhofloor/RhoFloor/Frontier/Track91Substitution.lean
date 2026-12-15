module
public import RhoFloor.Frontier.Track91Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

open scoped Classical
variable {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {P W : Space (Grid I)} {f g : Word (Grid I)} {i : ι}
variable [DecidableEq ι]
omit [DecidableEq ι] in
theorem first_exit {U : Space (Grid I)} (h : A I s ≤ U)
    (p : Program (A I s) t W) (n : ¬ W ≤ U) :
    ∃ j P, Program (A I s) j P ∧ P ≤ U ∧ P ≤ W ∧
      ∃ a ∈ P, ∃ b ∈ P, a*b ∈ W ∧ a*b ∉ U := by
  induction p with
  | start => exact (n h).elim
  | @gate j P a b q ha hb ih =>
    by_cases hp : P ≤ U
    · exact ⟨j,P,q,hp,le_sup_left,a,ha,b,hb,new_mem _ _,fun hh => n (plus_le hp hh)⟩
    obtain ⟨l,Q,r,hq,he,u,hu,v,hv,hw,hn⟩ := ih hp
    exact ⟨l,Q,r,hq,he.trans le_sup_left,u,hu,v,hv,mem_sup_left hw,hn⟩

theorem varying [Fintype ι] (hf : f ∈ J I s) (hn : f ≠ (fun _ => f 0)) :
    ∃ i ∈ s, ∃ v, f (injectAt I i v) + f 0 = 1 := by
  by_contra! h
  have eq (x : Grid I) (i : ι) : f x = f (clearAt I i x) := by
    by_cases hi : i ∈ s
    · rw [split_block hf i x,(bit _).resolve_right (h i hi _),add_zero]
    exact (outside hf hi x 0).symm
  have hh (r : Finset ι) (x : Grid I) (hx : ∀ i ∉ r, x i = 0) : f x = f 0 := by
    induction r using Finset.induction_on generalizing x with
    | empty => rw [show x = 0 from funext fun i => hx i (notMem_empty _)]
    | insert i r _ ih =>
      rw [eq x i]; apply ih
      intro j hj
      by_cases e : j = i
      · subst j; exact Function.update_self ..
      rw [clearAt,Function.update_of_ne e,hx j (by simp [e,hj])]
  exact hn (funext fun x => hh univ x (by simp))

def replaceBit (i : ι) (v : Word (I i)) (u : Word (Grid I)) (x : Grid I) :=
  Function.update x i (u x • v)

theorem fix_other (i : ι) (v : Word (I i)) (u : Word (Grid I))
    (a : Word (Grid I)) :
    pull (replaceBit i v u) (pull (clearAt I i) a) = pull (clearAt I i) a := by
  ext x
  exact congrArg a (Function.update_idem ..)

theorem change_bank {V : ∀ i, Space (Word (I i))} {u : Word (Grid I)}
    (v : Word (I i)) (ho : bank (s.erase i) V ≤ P) (hu : u ∈ P) :
    (bank s V).map (pull (replaceBit i v u)) ≤ P := by
  have he := le_trans (show 1 ≤ bank (s.erase i) V from le_sup_left) ho
  refine map_le_iff_le_comap.mpr (bank_le (one_le.mpr (show (1 : Word (Grid I)) ∈ P from
    one_le.mp he)) ?_)
  intro j hj a ha
  change (fun x : Grid I => a (Function.update x i (u x • v) j)) ∈ P
  by_cases h : j = i
  · subst j; simp only [Function.update_self]
    exact unary he hu (fun z => a (z • v))
  simp only [Function.update_of_ne h]
  exact ho (bank_mem (mem_erase.mpr ⟨h,hj⟩) ha)

/-- Nonlinear choices are made from the surviving prefix. The full substituted program
may then be chained onto it, with no enlargement of its final signal space. -/
theorem replay (hi : i ∈ s) (v : Word (I i)) (p : Program (A I s) t W)
    {j : ℕ} (q : Program (A I s) j P) (hp : P ≤ J I s) (hw : P ≤ W)
    {u : Word (Grid I)} (hu : u ∈ P.map (pull (clearAt I i))) :
    Program (A I (s.erase i)) (j+t) (W.map (pull (replaceBit i v u))) ∧
    (J I s).map (pull (replaceBit i v u)) ≤ J I (s.erase i) := by
  let D := pull (replaceBit i v u)
  let R := P.map (pull (clearAt I i))
  have hr := (local_replay hi q hp).2.1
  have e : R ≤ W.map D := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,hw (prefix_split q hp i (mem_map_of_mem ha)),fix_other _ _ _ _⟩
  have hh : (A I s).map D ≤ R := change_bank v hr.le hu
  have w := chain hr (precompose p (replaceBit i v u)) hh
  change Program _ _ (R ⊔ W.map D) at w
  rw [sup_eq_right.mpr e] at w
  have h := Submodule.map_mono (f := pull (clearAt I i)) hp
  rw [J,clear_bank] at h
  exact ⟨w,change_bank v le_rfl (h hu)⟩

theorem kill_factor (hf : f ∈ J I s) {v : Word (I i)}
    (hv : f (injectAt I i v) + f 0 = 1) (g : Word (Grid I)) :
    pull (replaceBit i v (pull (clearAt I i) f)) (f*g) = 0 := by
  ext x
  let y := clearAt I i x
  change f (Function.update x i (f y • v)) * g _ = 0
  have h := rectangle hf i x (f y • v)
  change _ + f y = _ at h
  suffices f (Function.update x i (f y • v)) = 0 by rw [this,zero_mul]
  rcases bit (f y) with e|e
  · rw [e,zero_smul]; exact e
  rw [e,one_smul,hv] at h
  rw [e,one_smul]
  exact add_right_cancel (h.trans (zero_add _).symm)

variable [Fintype ι] [∀ i, Fintype (I i)]

theorem drop_mu {D : Word (Grid I) →ₗ[B] Word (Grid I)}
    (hd : (J I s).map D ≤ J I (s.erase i)) (hf : f ∈ W) (hn : f ∉ J I s)
    (hz : D f = 0) : mu (s.erase i) (W.map D) + 1 ≤ mu s W := by
  let U := W ⊓ J I s
  have he := balance D (show plus U f ≤ W from plus_le inf_le_left hf)
  rw [dim_new (show f ∉ U from fun h => hn h.2),plus,Submodule.map_sup,Submodule.map_span,
    Set.image_singleton,hz,span_zero_singleton,_root_.sup_bot_eq] at he
  have hu := finrank_mono (show U.map D ≤ W.map D ⊓ J I (s.erase i) from
    le_inf (Submodule.map_mono inf_le_left) ((Submodule.map_mono inf_le_right).trans hd))
  have := (historical_rank s W).1
  have := (historical_rank (s.erase i) (W.map D)).1
  unfold U dim at *
  omega

theorem mixed_charge {F : ∀ i, Word (I i) → Word (O i)}
    (hi : i ∈ s) (v : Word (I i)) {j : ℕ} (p : Program (A I s) j P)
    (hp : P ≤ J I s) (hw : P ≤ W) (h : Solves s F W)
    {u : Word (Grid I)} (hu : u ∈ P.map (pull (clearAt I i)))
    (hf : f ∈ W) (hn : f ∉ J I s) (hz : pull (replaceBit i v u) f = 0) :
    debt (s.erase i) (W.map (pull (replaceBit i v u))) + rho (F i) + 1 ≤ debt s W := by
  let R := P.map (pull (clearAt I i))
  let D := pull (replaceBit i v u)
  let L := pull (injectAt I i)
  let V := vars (I i) ⊔ aff (coords (F i))
  let U := R ⊔ V.map (liftAt I i)
  obtain ⟨_,r,_,e⟩ := local_replay hi p hp
  have hR := prefix_split p hp i
  have hU : U ≤ W := by
    apply sup_le (hR.trans hw)
    rw [show V = _ from rfl,Submodule.map_sup]
    apply sup_le (map_le_iff_le_comap.mpr fun _ ha => hw (p.le (bank_mem hi ha)))
    exact map_le_iff_le_comap.mpr (aff_le
      (one_le.mpr (show (1 : Word (Grid I)) ∈ W from one_le.mp (unitA.trans (p.le.trans hw))))
      (h i hi))
  have hs : U ≤ J I s := sup_le (hR.trans hp) (map_le_iff_le_comap.mpr fun _ _ =>
    bank_mem hi mem_top)
  have ht : (plus U f).map D ≤ R := by
    apply map_le_iff_le_comap.mpr
    refine plus_le ?_ ?_
    case refine_2 => change D f ∈ R; rw [show D f = 0 from hz]; exact zero_mem _
    apply sup_le
    · rintro _ ⟨a,ha,rfl⟩
      exact show D (pull (clearAt I i) a) ∈ R by
        rw [show D _ = _ from fix_other i v u a]; exact mem_map_of_mem ha
    rintro _ ⟨a,_,rfl⟩
    change (fun x : Grid I => a (Function.update x i (u x • v) i)) ∈ R
    simp only [Function.update_self]
    exact unary (unitA.trans r.le) hu (fun z => a (z • v))
  have hv : V ≤ U.map L := fun a ha =>
    ⟨_,mem_sup_right (mem_map_of_mem ha),funext fun x => congrArg a (Function.update_self ..)⟩
  have hd := balance L (show R ≤ U from le_sup_left)
  change dim (U.map L) + dim R ≤ dim (R.map L) + dim U at hd
  rw [show R.map L = 1 from e,dim_one] at hd
  have hk := balance D (show plus U f ≤ W from plus_le hU hf)
  rw [dim_new (show f ∉ U from fun h => hn (hs h))] at hk
  have hr : rho (F i) + dim (vars (I i)) ≤ dim V := by
    have hh := split_rank (vars (I i)).mkQ (aff (coords (F i)))
    rw [ker_mkQ] at hh
    have hed := finrank_sup_add_finrank_inf_eq (vars (I i)) (aff (coords (F i)))
    rw [inf_comm] at hed
    unfold V rho dim at *
    omega
  have hx : dim V ≤ dim (U.map L) := finrank_mono hv
  have hy : dim ((plus U f).map D) ≤ dim R := finrank_mono ht
  have hw' : dim (A I (s.erase i)) ≤ dim (W.map D) := by
    apply finrank_mono
    refine r.le.trans ?_
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,hw (hR (mem_map_of_mem ha)),fix_other _ _ _ _⟩
  have := input_loss (I := I) s i
  have hb : dim (W.map D) + (dim U + 1) ≤ dim R + dim W :=
    hk.trans (Nat.add_le_add_right hy _)
  change dim (W.map D) - dim (A I (s.erase i)) + rho (F i) + 1 ≤ dim W - dim (A I s)
  omega

end RhoFloor.Track91
