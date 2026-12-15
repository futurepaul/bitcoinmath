module

public import RhoFloor.Frontier.Track80Fibers

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule Module

variable {n m k d : ℕ} {V S : Bank n} {a f : Signal n} {t : Kind}

theorem dim_A : dim (A n) = n+1 := by
  simpa using aff_dim (F := (id : Cube n → Cube n)) Function.surjective_id

theorem grow (h : dim V + d ≤ dim S) (hV : V ≤ S) :
    ∃ W, V ≤ W ∧ W ≤ S ∧ dim W = dim V + d := by
  induction d with
  | zero => exact ⟨V,le_rfl,hV,rfl⟩
  | succ d ih =>
    obtain ⟨W,l,r,e⟩ := ih (by omega)
    obtain ⟨q,hq,hne⟩ := IsConcreteLE.not_le_iff_exists.mp
      (show ¬ S ≤ W from fun h' => by have : dim S ≤ dim W := finrank_mono h'; omega)
    exact ⟨plus W q,l.trans le_sup_left,plus_le r hq,by rw [dim_new hne,e]; omega⟩

theorem generate (ho : 1 ≤ V) (hv : V ≤ A n) (hd : dim V = k+1) : Tests t k V := by
  induction k generalizing V with
  | zero =>
    rw [← eq_of_le_of_finrank_eq ho ((dim_one).trans hd.symm)]
    exact .start
  | succ k ih =>
    obtain ⟨W,hw,hv',e⟩ := grow (d := k) (by rw [dim_one,hd]; omega) ho
    rw [dim_one] at e
    obtain ⟨q,hq,hne⟩ := IsConcreteLE.not_le_iff_exists.mp
      (show ¬ V ≤ W from fun h' => by have : dim V ≤ dim W := finrank_mono h'; omega)
    have eq : plus W q = V := eq_of_le_of_finrank_eq (plus_le hv' hq)
      (by change dim (plus W q) = dim V; rw [dim_new hne,e,hd]; omega)
    rw [← eq]
    exact .step (ih hw (hv'.trans hv) (by omega)) (legal_affine (hv hq))

theorem Tests.bounds (h : Tests t k V) : 1 ≤ V ∧ dim V ≤ k+1 := by
  induction h with
  | start => exact ⟨le_rfl,(dim_one).le⟩
  | @step j W q _ _ ih => exact ⟨ih.1.trans le_sup_left,(dim_plus W q).trans (by omega)⟩

theorem Tests.affine (h : Tests .linear k V) : V ≤ A n := by
  induction h with
  | start => exact unitA
  | step _ h ih => exact plus_le ih h

theorem interpolate (h : dim (A n) ≤ dim V + d) (hv : V ≤ A n) (f : Signal n) :
    f ∈ flat V (A n ^ d) := by
  induction d generalizing V with
  | zero =>
    have eq := eq_of_le_of_finrank_eq hv (le_antisymm (finrank_mono hv) (by omega))
    rw [pow_zero,eq]
    intro x
    exact ⟨_,const_mem (f x) le_rfl,fun y hy =>
      congrArg f (show y = x from funext fun i => (hy _ (coordinate i)).symm)⟩
  | succ d ih =>
    by_cases he : A n ≤ V
    · exact raise_flat (pow_up unitA (Nat.le_succ d))
        (ih (by have : dim (A n) ≤ dim V := finrank_mono he; omega) hv)
    obtain ⟨a,ha,hne⟩ := IsConcreteLE.not_le_iff_exists.mp he
    exact descend (ih (V := plus V a) (by rw [dim_new hne]; omega) (plus_le hv ha))
      (global_flat (by rw [pow_one]; exact ha))

def Fits (t : Kind) (f : Signal n) (k : ℕ) := ∃ V, Tests t k V ∧ f ∈ flat V (Q n)
def waist (t : Kind) (f : Signal n) := sInf {k | Fits t f k}
abbrev waist_quad := @waist n .linear
abbrev waist_SR1 := @waist n .sr
abbrev waist_tri := @waist n .tri

theorem ceiling_fit (t : Kind) (f : Signal n) : Fits t f (n-2) := by
  obtain ⟨V,ho,hv,hd⟩ := grow (d := n-2) (by rw [dim_one, dim_A]; omega) (@unitA n)
  rw [dim_one] at hd
  exact ⟨V,generate ho hv (by omega),interpolate (by rw [dim_A]; omega) hv f⟩

theorem waist_le (h : Tests t k V) (hf : f ∈ flat V (Q n)) : waist t f ≤ k :=
  Nat.sInf_le (s := {j | Fits t f j}) ⟨V,h,hf⟩

theorem waist_spec (t : Kind) (f : Signal n) : Fits t f (waist t f) :=
  Nat.sInf_mem (s := {j | Fits t f j}) ⟨_,ceiling_fit t f⟩

theorem universal_ceiling (t : Kind) (f : Signal n) : waist t f ≤ n-2 :=
  Nat.sInf_le (s := {j | Fits t f j}) (ceiling_fit t f)

theorem hierarchy (f : Signal n) :
    waist_tri f ≤ waist .quad f ∧ waist .quad f ≤ waist_SR1 f ∧ waist_SR1 f ≤ waist_quad f := by
  have mono (s t : Kind) (h : ∀ (V : Bank n) a, legal V a t → legal V a s) :
      waist s f ≤ waist t f := by
    obtain ⟨V,hV,hf⟩ := waist_spec t f
    apply waist_le _ hf
    clear hf
    generalize waist t f = j at hV ⊢
    induction hV with
    | start => exact .start
    | step _ ha ih => exact .step ih (h _ _ ha)
  exact ⟨mono _ _ (fun _ _ h => global_flat h),mono _ _ (fun _ _ h => sr_quad h),
    mono _ _ (fun _ _ h => sr_affine h)⟩

/-- At a prescribed linear budget we can take independent tests, constants included. -/
theorem full_tests (h : waist_quad f ≤ k) (hk : k ≤ n) :
    ∃ V, Tests .linear k V ∧ dim V = k+1 ∧ f ∈ flat V (Q n) := by
  obtain ⟨U,hu,hf⟩ := waist_spec .linear f
  obtain ⟨ho,hd⟩ := hu.bounds
  change waist .linear f ≤ k at h
  obtain ⟨V,l,r,e⟩ := grow (d := k+1-dim U) (by rw [dim_A]; omega) hu.affine
  exact ⟨V,generate (ho.trans l) r (by omega),by omega,refine_flat l hf⟩

def Pull (e : Cube m → Cube n) : Signal n →ₗ[B] Signal m where
  toFun p := p ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Substitution (e : Cube m → Cube n) := ∀ p ∈ A n, p ∘ e ∈ A m

variable {e : Cube m → Cube n}

theorem subst_of_coords (h : ∀ i, X i ∘ e ∈ A m) : Substitution e := by
  have inc : A n ≤ comap (Pull e) (A m) :=
    aff_le (one_le.mpr (show (1 : Signal m) ∈ A m from one_le.mp unitA)) h
  exact fun _ hp => inc hp

theorem pullQ (h : Substitution e) (hf : f ∈ Q n) : f ∘ e ∈ Q m := by
  rw [Q,sq] at hf
  exact Submodule.mul_induction_on (C := fun f => f ∘ e ∈ Q m) hf
    (fun _ ha _ hb => prodQ (h _ ha) (h _ hb)) (fun _ _ ha hb => add_mem ha hb)

theorem pullFlat (h : Substitution e) (hf : f ∈ flat V (Q n)) :
    f ∘ e ∈ flat (V.map (Pull e)) (Q m) := by
  intro x
  obtain ⟨p,hp,ep⟩ := hf (e x)
  exact ⟨_,pullQ h hp,fun y hy => ep (e y) (fun q hq => hy _ ⟨q,hq,rfl⟩)⟩

theorem pull_waist (h : Substitution e) (t : Kind) (f : Signal n) :
    waist t (f ∘ e) ≤ waist t f := by
  obtain ⟨V,hV,hf⟩ := waist_spec t f
  apply waist_le _ (pullFlat h hf)
  clear hf
  generalize waist t f = j at hV ⊢
  induction hV with
  | start =>
    rw [one_eq_span,map_span, Set.image_singleton,show Pull e 1 = 1 from rfl,← one_eq_span]
    exact .start
  | @step j V a _ ha ih =>
    rw [plus,Submodule.map_sup,map_span,Set.image_singleton]
    refine Tests.step ih ?_
    cases t
    · exact h _ ha
    · obtain ⟨u,hu,v,hv,l,hl,rfl⟩ := ha
      exact ⟨_,h _ hu,_,h _ hv,_,h _ hl,rfl⟩
    · exact pullQ (e := e) (f := a) h ha
    · exact pullFlat h ha

theorem retract_waist {r : Cube n → Cube m} (he : Substitution e) (hr : Substitution r)
    (h : Function.RightInverse r e) (t : Kind) (f : Signal n) :
    waist t (f ∘ e) = waist t f := by
  refine le_antisymm (pull_waist he t f) ?_
  simpa only [Function.comp_assoc,h.comp_eq_id,Function.comp_id] using pull_waist hr t (f ∘ e)

theorem shift_quad (t : Kind) (f : Signal n) (ha : a ∈ Q n) :
    waist t (f+a) = waist t f := by
  have step (g : Signal n) : waist t (g+a) ≤ waist t g := by
    obtain ⟨V,hV,hg⟩ := waist_spec t g
    exact waist_le hV (add_mem hg (global_flat ha))
  exact le_antisymm (step f) (by simpa [add_assoc] using step (f+a))

theorem shift_affine (t : Kind) (f : Signal n) (ha : a ∈ A n) :
    waist t (f+a) = waist t f := shift_quad t f (aq ha)

theorem subst_linear (L : Cube m →ₗ[B] Cube n) : Substitution ⇑L :=
  subst_of_coords fun i => mem_sup_right (linear_coord ((LinearMap.proj i).comp L))

theorem change_basis (t : Kind) (f : Signal n) (L : Cube n ≃ₗ[B] Cube n) :
    waist t (f ∘ L) = waist t f :=
  retract_waist (subst_linear L.toLinearMap) (subst_linear L.symm.toLinearMap)
    L.apply_symm_apply t f

theorem translate (t : Kind) (f : Signal n) (v : Cube n) :
    waist t (f ∘ (· + v)) = waist t f := by
  have h : Substitution (· + v) := subst_of_coords fun i =>
    add_mem (coordinate i) (const_mem (v i) unitA)
  exact retract_waist h h (fun x => by simp [add_assoc]) t f

theorem stabilize (t : Kind) (f : Signal n) :
    waist t (f ∘ (fun x : Cube (n+1) => fun i => x i.succ)) = waist t f := by
  let r : Cube n → Cube (n+1) := fun x => Fin.cons 0 x
  refine retract_waist (subst_of_coords fun i => coordinate i.succ) (r := r)
    (subst_of_coords ?_) (fun x => by ext i; simp [r]) t f
  intro i
  cases i using Fin.cases with
  | zero => simp [X,coords,Function.comp_def,r]; exact zero_mem _
  | succ i => simp [X,coords,Function.comp_def,r]; exact coordinate i

end RhoFloor.Track80
