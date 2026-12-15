module

public import RhoFloor.Frontier.Track80Waist

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule Module Finset

variable {n k : ℕ} {V : Bank n} {a f : Signal n}

theorem affine_parts (h : a ∈ A n) :
    ∃ L : Cube n →ₗ[B] B, ∃ c, ∀ x, a x = L x + c := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp h
  obtain ⟨u,hu⟩ := (mem_span_range_iff_exists_fun B).mp hq
  refine ⟨∑ i, u i • LinearMap.proj i,p 0,fun x => ?_⟩
  rw [Pi.add_apply,← hu,add_comm]
  unfold Signal Word
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply, X, coords,id_eq]
  rcases const_cases hp with rfl|rfl <;> rfl

theorem to_projection (h : Tests .linear k V) :
    ∃ L : Cube n →ₗ[B] Cube k, ∀ x y, Same V x y ↔ L x = L y := by
  induction h with
  | start => exact ⟨0,fun x y => iff_of_true (same_one x y) rfl⟩
  | @step k V a _ ha ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨q,c,eq⟩ := affine_parts ha
    let T : Cube n →ₗ[B] Cube (k+1) :=
      { toFun := fun x => Fin.cons (q x) (L x)
        map_add' := by
          intro x y; ext i; cases i using Fin.cases <;> simp
        map_smul' := by
          intro c x; ext i; cases i using Fin.cases <;> simp }
    refine ⟨T,fun x y => ?_⟩
    rw [same_plus,hL,eq,eq,add_left_inj]
    constructor
    · rintro ⟨e,d⟩
      change (Fin.cons (q x) (L x) : Cube (k+1)) = (Fin.cons (q y) (L y) : Cube (k+1))
      rw [e,d]
    intro e
    exact ⟨funext fun i => by simpa [T] using congrFun e i.succ,
      by simpa [T] using congrFun e 0⟩

theorem from_projection (L : Cube n →ₗ[B] Cube k) :
    ∃ V, Tests .linear k V ∧ ∀ x y, Same V x y ↔ L x = L y := by
  induction k with
  | zero => exact ⟨1,.start,fun x y => iff_of_true (same_one x y) (Subsingleton.elim ..)⟩
  | succ k ih =>
    let R : Cube n →ₗ[B] Cube k := LinearMap.pi fun i => (LinearMap.proj i.succ).comp L
    obtain ⟨V,hV,e⟩ := ih R
    refine ⟨_,hV.step (a := X 0 ∘ L) (subst_linear L _ (coordinate _)),fun x y => ?_⟩
    rw [same_plus,e]
    constructor
    · rintro ⟨h,h0⟩
      ext i; cases i using Fin.cases with
      | zero => exact h0
      | succ i => exact congrFun h i
    exact fun h => ⟨funext fun i => congrFun h i.succ,congrFun h 0⟩

theorem projection_iff (f : Signal n) (k : ℕ) :
    Fits .linear f k ↔ ∃ L : Cube n →ₗ[B] Cube k,
      ∀ c, ∃ p ∈ Q n, ∀ y, L y = c → f y = p y := by
  constructor
  · rintro ⟨V,hV,hf⟩
    obtain ⟨L,e⟩ := to_projection hV
    refine ⟨L,fun c => ?_⟩
    by_cases h : ∃ x, L x = c
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨p,hp,ep⟩ := hf x
      exact ⟨p,hp,fun y hy => ep y ((e x y).mpr hy.symm)⟩
    exact ⟨0,zero_mem _,fun y hy => (h ⟨y,hy⟩).elim⟩
  rintro ⟨L,hL⟩
  obtain ⟨V,hV,e⟩ := from_projection L
  refine ⟨V,hV,fun x => ?_⟩
  obtain ⟨p,hp,ep⟩ := hL (L x)
  exact ⟨p,hp,fun y hy => ep y ((e x y).mp hy).symm⟩

abbrev AND (n : ℕ) : Signal n := mon X univ

theorem and_degree {d : ℕ} (h : AND n ∈ A n ^ d) : n ≤ d := by
  by_contra! hd
  have z := low_sum h (by simpa using hd)
  have eq : ∀ x : Cube n, AND n x = if x = 1 then 1 else 0 := by
    intro x
    split
    · next e => simp [e,AND,mon,X,coords]
    · next e =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      rw [AND,mon_apply]
      exact prod_eq_zero (mem_univ i) ((bit (x i)).resolve_right hi)
  simp only [eq] at z
  simp at z

private theorem pair_tests (s : Finset (Fin n)) (h : s.card ≤ 2*k+2) :
    ∃ V, Tests .sr k V ∧ mon X s ∈ flat V (Q n) := by
  induction k generalizing s with
  | zero => exact ⟨_,.start,global_flat (mon_mem _ (by omega))⟩
  | succ k ih =>
    by_cases hs : s.card ≤ 2
    · obtain ⟨V,hV,hf⟩ := ih s (by omega)
      exact ⟨_,hV.step (a := 0) (sr_affine (zero_mem _)),refine_flat le_sup_left hf⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have e := card_erase_of_mem hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by omega)
    have d := card_erase_of_mem hj
    obtain ⟨V,hV,hf⟩ := ih ((s.erase i).erase j) (by omega)
    have sr : SR (X i * X j) :=
      ⟨_,coordinate i,_,coordinate j,0,zero_mem _,by simp⟩
    refine ⟨_,hV.step sr,?_⟩
    have eq : mon X s = (X i * X j) * mon X ((s.erase i).erase j) := by
      rw [mul_assoc,← mon_insert,insert_erase hj,← mon_insert,insert_erase hi]
    rw [eq]
    exact flat_scale (frozen (new_mem _ _)) (refine_flat le_sup_left hf)

theorem and_separation (n : ℕ) :
    waist_quad (AND n) = n-2 ∧ waist_SR1 (AND n) = (n-1)/2 ∧
    waist .quad (AND n) = (n-1)/2 ∧ waist_tri (AND n) = (n-1)/2 := by
  obtain ⟨V,hv,hf⟩ := waist_spec .linear (AND n)
  have l := and_degree (hv.linear_degree hf)
  have u := universal_ceiling .linear (AND n)
  obtain ⟨U,hu,hg⟩ := waist_spec .tri (AND n)
  have a := and_degree (hu.degree hg)
  obtain ⟨W,hw,hm⟩ := pair_tests (n := n) (k := (n-1)/2) univ (by simp; omega)
  have b : waist_SR1 (AND n) ≤ (n-1)/2 := waist_le hw hm
  have h := hierarchy (AND n)
  unfold waist_quad waist_tri waist_SR1 at *
  omega

abbrev MCle (f : Signal n) (s : ℕ) := Cheap (A n) s f

theorem and_mc_lower {s : ℕ} (h : MCle (AND n) s) : n-1 ≤ s := by
  obtain ⟨j,hj,P,hp,hf⟩ := h
  have := and_degree (hp.degree unitA hf)
  omega

end RhoFloor.Track80
