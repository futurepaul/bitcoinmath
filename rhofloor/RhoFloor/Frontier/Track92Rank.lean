module
public import RhoFloor.Frontier.Track92Linear

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Track76 LinearMap Module Fintype

variable {K : Type} [Field K] {P : Board} {B M : ℕ}
  (R : Routing P B M K)

abbrev Slots (P : Board) (B M : ℕ) := (P.Wire × Fin M) ⊕ (P.Item × Fin B)

def observe (s : Set (Site P)) : Input P B K →ₗ[K] (Slots P B M → K) := by
  classical
  exact LinearMap.pi fun j => Sum.elim
    (fun e => if Sum.inl e.1 ∈ s then (proj e).comp R.edge else 0)
    (fun i => if Sum.inr i.1 ∈ s then proj i else 0) j

def score (s : Set (Site P)) : ℝ := finrank K (observe R s).range

theorem silence (s : Set (Site P)) (x : Input P B K) :
    x ∈ LinearMap.ker (observe R s) ↔
      (∀ e, Sum.inl e.1 ∈ s → R.edge x e = 0) ∧
      ∀ i, Sum.inr i.1 ∈ s → x i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨fun e he => by simpa [observe,he] using congrFun h (.inl e),
      fun i hi => by simpa [observe,hi] using congrFun h (.inr i)⟩
  rintro ⟨a,b⟩
  funext j
  cases j with
  | inl e => by_cases h : Sum.inl e.1 ∈ s <;> simp [observe,h,a]
  | inr i => by_cases h : Sum.inr i.1 ∈ s <;> simp [observe,h,b]

private theorem antitone {s t : Set (Site P)} (h : s ⊆ t) :
    LinearMap.ker (observe R t) ≤ LinearMap.ker (observe R s) := by
  intro x hx
  rw [silence] at *
  exact ⟨fun e he => hx.1 e (h he),fun i hi => hx.2 i (h hi)⟩

theorem score_poly : Poly (score R) where
  zero := by
    have h : observe R ∅ = 0 := by ext x (e|i) <;> simp [observe]
    simp [score,h]
  mono := by
    intro a b h
    have := Submodule.finrank_mono (antitone R h)
    have := (observe R a).finrank_range_add_finrank_ker
    have := (observe R b).finrank_range_add_finrank_ker
    unfold score
    exact_mod_cast (show finrank K (observe R a).range ≤ finrank K (observe R b).range by omega)
  sub := by
    intro a b
    have join : LinearMap.ker (observe R a) ⊓ LinearMap.ker (observe R b) ≤
        LinearMap.ker (observe R (a ∪ b)) := by
      rintro x ⟨ha,hb⟩
      replace ha := (silence R a x).mp ha
      replace hb := (silence R b x).mp hb
      rw [silence]
      exact ⟨fun e h => h.elim (ha.1 e) (hb.1 e),fun i h => h.elim (ha.2 i) (hb.2 i)⟩
    have meet : LinearMap.ker (observe R a) ⊔ LinearMap.ker (observe R b) ≤
        LinearMap.ker (observe R (a ∩ b)) :=
      sup_le (antitone R Set.inter_subset_left) (antitone R Set.inter_subset_right)
    have := Submodule.finrank_mono join
    have := Submodule.finrank_mono meet
    have := (LinearMap.ker (observe R a)).finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (observe R b))
    have := (observe R a).finrank_range_add_finrank_ker
    have := (observe R b).finrank_range_add_finrank_ker
    have := (observe R (a ∪ b)).finrank_range_add_finrank_ker
    have := (observe R (a ∩ b)).finrank_range_add_finrank_ker
    unfold score
    norm_cast
    omega

private theorem count_inputs (p : P.Item → Prop) [DecidablePred p] :
    score R (msgs P p) = (card {i // p i} : ℝ) * B := by
  let f : Input P B K →ₗ[K] ({i // p i} × Fin B → K) :=
    LinearMap.pi fun j => proj (j.1.val,j.2)
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(fun i => if hi : p i.1 then y (⟨i.1,hi⟩,i.2) else 0),?_⟩
    funext j
    simp [f,j.1.property]
  have hk : LinearMap.ker (observe R (msgs P p)) = LinearMap.ker f := by
    ext x
    rw [silence,LinearMap.mem_ker]
    exact ⟨fun h => funext fun i => h.2 (i.1.val,i.2) i.1.property,
      fun h => ⟨fun _ hi => False.elim hi,fun i hi => congrFun h (⟨i.1,hi⟩,i.2)⟩⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,finrank_pi,card_prod,card_fin,← hk] at h
  have := (observe R (msgs P p)).finrank_range_add_finrank_ker
  unfold score
  norm_cast
  omega

private theorem single_cap (e : P.Wire) : score R {Sum.inl e} ≤ M := by
  let f : Input P B K →ₗ[K] (Fin M → K) := LinearMap.pi fun i => (proj (e,i)).comp R.edge
  have hk : LinearMap.ker f ≤ LinearMap.ker (observe R {Sum.inl e}) := by
    intro x hx
    rw [silence]
    refine ⟨?_,by simp⟩
    rintro ⟨j,i⟩ h
    simp at h
    subst j
    exact congrFun (LinearMap.mem_ker.mp hx) i
  have := Submodule.finrank_mono hk
  have h := f.range.finrank_le
  rw [finrank_pi,card_fin] at h
  have := f.finrank_range_add_finrank_ker
  have := (observe R {Sum.inl e}).finrank_range_add_finrank_ker
  unfold score
  norm_cast
  omega

private theorem charge {n : ℕ} (g : ℕ → Fin n) {ι : Type} [Fintype ι]
    (cuts : ι → Set (Site P)) (a b : ι → Fin n)
    (cover : ∀ e : P.Wire, g (P.edges.get e).1 ≠ g (P.edges.get e).2 →
      ∃ j, Sum.inl e ∈ cuts j ∧
        ((a j = g (P.edges.get e).1 ∧ b j = g (P.edges.get e).2) ∨
          (b j = g (P.edges.get e).1 ∧ a j = g (P.edges.get e).2))) :
    (∑ j, score R (block P g j)) ≤ (P.pairs.length : ℝ) * B + ∑ i, score R (cuts i) := by
  let V := fun j => (observe R (block P g j)).range
  let f : (Fin n → Input P B K) →ₗ[K] (∀ j, V j) :=
    LinearMap.pi fun j => (observe R (block P g j)).rangeRestrict.comp (proj j)
  let d : (Fin n → Input P B K) →ₗ[K] (∀ i, (observe R (cuts i)).range) :=
    LinearMap.pi fun i => (observe R (cuts i)).rangeRestrict.comp ((proj (a i) : (Fin n → Input P B K) →ₗ[K] Input P B K) - proj (b i))
  let diag : Input P B K →ₗ[K] (Fin n → Input P B K) := LinearMap.pi fun _ => LinearMap.id
  have splice : LinearMap.ker d ≤ LinearMap.ker f ⊔ diag.range := by
    intro x hx
    have eq (e : P.Wire × Fin M) : R.edge (x (g (P.edges.get e.1).1)) e =
        R.edge (x (g (P.edges.get e.1).2)) e := by
      by_cases h : g (P.edges.get e.1).1 = g (P.edges.get e.1).2
      · rw [h]
      obtain ⟨j,hj,hg⟩ := cover _ h
      have hk : x (a j) - x (b j) ∈ LinearMap.ker (observe R (cuts j)) :=
        LinearMap.mem_ker.mpr (congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hx) j))
      have ht := ((silence _ _ _).mp hk).1 e hj
      rw [map_sub,Pi.sub_apply,sub_eq_zero] at ht
      rcases hg with ⟨l,r⟩|⟨l,r⟩
      · rwa [← l,← r]
      rw [← l,← r,ht]
    obtain ⟨y,he,hi⟩ := R.splice n g x eq
    refine Submodule.mem_sup.mpr ⟨x - diag y,?_,diag y,⟨y,rfl⟩,sub_add_cancel _ _⟩
    apply LinearMap.mem_ker.mpr
    funext j
    apply Subtype.ext
    change observe R (block P g j) (x j - y) = 0
    rw [← LinearMap.mem_ker,silence]
    constructor
    · intro e h
      change (decide (g (P.edges.get e.1).1 = j) || decide (g (P.edges.get e.1).2 = j)) = true at h
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      rw [map_sub,Pi.sub_apply,sub_eq_zero,he]
      rcases h with rfl|rfl
      · rfl
      exact (eq e).symm
    intro i h
    change (decide (g (P.pairs.get i.1).1 = j) || decide (g (P.pairs.get i.1).2 = j)) = true at h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rw [Pi.sub_apply,sub_eq_zero]
    rcases h with rfl|rfl
    · exact (hi i).1.symm
    exact (hi i).2.symm
  have onto : Function.Surjective f := by
    intro y
    choose x hx using fun j => (y j).property
    exact ⟨x,funext fun j => Subtype.ext (hx j)⟩
  have hf := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi_fintype] at hf
  have hd := d.range.finrank_le
  rw [finrank_pi_fintype] at hd
  have ht := diag.finrank_range_le
  rw [show finrank K (Input P B K) = P.pairs.length * B by
    unfold Input; rw [finrank_pi,card_prod,card_fin,card_fin]] at ht
  have := Submodule.finrank_mono splice
  have := (LinearMap.ker f).finrank_sup_add_finrank_inf_eq diag.range
  have := d.finrank_range_add_finrank_ker
  unfold V at hf
  unfold score
  norm_cast
  omega

theorem routing_history : History P B M (score R) := by
  have total : score R Set.univ = P.pairs.length * (B : ℝ) := by
    have h : LinearMap.ker (observe R Set.univ) = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      exact funext fun i => ((silence _ _ _).mp hx).2 i trivial
    have z := (observe R Set.univ).finrank_range_add_finrank_ker
    unfold Input at z
    rw [h,finrank_bot,add_zero,finrank_pi,card_prod,card_fin,card_fin] at z
    unfold score
    exact_mod_cast z
  refine { score_poly R with total := total, independent := count_inputs R, capacity := single_cap R, binary := ?_, partition := ?_ }
  · intro s
    let g := fun i => if s i then (0 : Fin 2) else 1
    have c := charge R g (fun _ : Fin 1 => border P s) (fun _ => 0) (fun _ => 1)
      (by
        intro e h
        refine ⟨0,?_,?_⟩ <;> change _ at h
        · change s _ ≠ s _
          exact fun eq => h (by simp only [g,eq])
        · unfold g at *
          cases h₁ : s (P.edges.get e).1 <;> cases h₂ : s (P.edges.get e).2 <;>
            simp only [h₁,h₂] at h <;> simp_all only [Bool.false_eq_true,ite_false,
              ite_true,ne_eq,not_true_eq_false,true_and,or_true,true_or])
    have l : (fun i => decide (g i = 0)) = s := by funext i; unfold g; cases s i <;> decide
    have r : (fun i => decide (g i = 1)) = (fun i => !s i) := by
      funext i; unfold g; cases s i <;> decide
    rw [Fin.sum_univ_two,Fin.sum_univ_one] at c
    unfold block at c
    rw [l,r] at c
    rwa [total]
  · intro n g
    let cut := fun e : P.Wire => if g (P.edges.get e).1 ≠ g (P.edges.get e).2
      then ({Sum.inl e} : Set (Site P)) else ∅
    have ht := charge R g cut (fun e => g (P.edges.get e).1) (fun e => g (P.edges.get e).2)
      (fun e he => ⟨e,by unfold cut; rw [ite_eq_left he]; exact rfl,.inl ⟨rfl,rfl⟩⟩)
    rw [total]
    refine ht.trans (le_of_eq (congrArg (fun x => (P.pairs.length : ℝ) * B + x) ?_))
    unfold price
    apply Finset.sum_congr rfl
    intro e _
    unfold cut
    split
    · rfl
    exact (score_poly R).zero

theorem linear_history {A : ℕ → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (P.ports B M).LinearND A K) : ∃ h, History P B M h := by
  obtain ⟨r⟩ := linear_routing C
  exact ⟨_,routing_history r⟩

end RhoFloor.Track92
