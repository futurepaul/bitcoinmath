module

public import RhoFloor.Frontier.Track93Rows

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Equiv Module
variable {n d : ℕ} {X : Finset (Cube n)} {P : Perm (Cube n)}

def interpolate (X : Finset (Cube n)) (d : ℕ) (u : Word X) :=
  ∑ i : X, u i • dual d i.val

theorem eval_interpolate (u : Word X) (i : X) (h : (support i.val).card ≤ d) :
    interpolate X d u i = u i := by
  simp only [interpolate,Finset.sum_apply]
  rw [sum_eq_single i]
  · simp [dual_value _ _ h]
  · intro j _ ne
    simp [dual_value _ _ h,show j.val ≠ i.val from fun e => ne (Subtype.ext e)]
  simp

/-- Rows and columns use the Boolean interval basis, restricted to positive supports. -/
def matrix (P : Perm (Cube n)) (X : Finset (Cube n)) (d : ℕ) : Word X →ₗ[B] Word X where
  toFun u i := moment (dual d i) (interpolate X d u ∘ P)
  map_add' u v := by
    have e : interpolate X d (u+v) = interpolate X d u + interpolate X d v := by
      simp [interpolate,add_smul,sum_add_distrib]
    ext i
    rw [e,show (interpolate X d u + interpolate X d v) ∘ P =
      interpolate X d u ∘ P + interpolate X d v ∘ P from rfl,map_add]
    rfl
  map_smul' c u := by
    rcases bit c with rfl|rfl
    · ext i
      simp [interpolate,Function.comp_def,Track67.moment]
    simp

theorem matrix_entry (gap : d+d < n) (wt : ∀ x ∈ X, (support x).card ≤ d)
    (fix : ∀ x ∉ X, P x = x) (u : Word X) (i : X) :
    matrix P X d u i = interpolate X d u i + interpolate X d u (P i) := by
  have h : interpolate X d u ∈ Poly n d :=
    sum_mem fun j _ => smul_mem _ _ (dual_degree _)
  have e : moment (dual d i.val) (interpolate X d u) = 0 :=
    low_moment (dual_degree _) h (by rw [Fintype.card_fin]; exact gap)
  let g := interpolate X d u
  change moment (dual d i.val) (g ∘ P) = g i + g (P i)
  calc
    _ = moment (dual d i.val) g + moment (dual d i.val) (g ∘ P) := by rw [e,zero_add]
    _ = ∑ x, dual d i.val x * (g x + g (P x)) := by simp [moment,mul_add,sum_add_distrib]
    _ = _ := by
      rw [sum_eq_single i.val]
      · simp [dual_value _ _ (wt _ i.property)]
      · intro x _ hn
        by_cases hx : x ∈ X
        · simp [dual_value _ _ (wt _ hx),hn.symm]
        simp [fix x hx]
      simp

theorem cycle_const {L : List (Cube n)} (nd : L.Nodup) (g : Word (Cube n))
    (e : ∀ i ∈ L, g i = g (L.formPerm i)) :
    ∀ i ∈ L, ∀ j ∈ L, g i = g j := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L y _ =>
    have h := chain_value L y nd g fun i hi => e i (by simp [hi])
    exact fun i hi j hj => (h i hi).trans (h j hj).symm

theorem two_cycle_rank (gap : d+d < n) (wt : ∀ x ∈ X, (support x).card ≤ d)
    (fix : ∀ x ∉ X, P x = x) (g : Word (Cube n)) (L : B → List (Cube n))
    (nd : ∀ c, (L c).Nodup) (ne : ∀ c, L c ≠ [])
    (mem : ∀ c x, x ∈ L c ↔ x ∈ X ∧ g x = c)
    (step : ∀ c x, x ∈ L c → P x = (L c).formPerm x) :
    dim (LinearMap.range (matrix P X d)) + 2 = X.card := by
  choose a ha using fun c => List.exists_mem_of_ne_nil _ (ne c)
  let t (c) : X := ⟨a c,((mem c _).mp (ha c)).1⟩
  let D := matrix P X d
  let r : LinearMap.ker D →ₗ[B] Word B :=
    (LinearMap.funLeft B B t).comp (LinearMap.ker D).subtype
  have constant (u : LinearMap.ker D) (i : X) : u.val i = r u (g i) := by
    let f := interpolate X d u.val
    have h (c) (x) (hx : x ∈ L c) : f x = f ((L c).formPerm x) := by
      let j : X := ⟨x,((mem c _).mp hx).1⟩
      have eq := congrFun (LinearMap.mem_ker.mp u.property) j
      change matrix P X d u.val j = 0 at eq
      rw [matrix_entry gap wt fix] at eq
      rw [← step c x hx]
      exact add_right_cancel (eq.trans (twice (f (P x))).symm)
    have e := cycle_const (nd (g i)) f (h _) i ((mem _ _).mpr ⟨i.property,rfl⟩) _ (ha (g i))
    exact (eval_interpolate u.val i (wt _ i.property)).symm.trans
      (e.trans (eval_interpolate u.val (t (g i)) (wt _ (t _).property)))
  have bij : Function.Bijective r := by
    constructor
    · intro u v e
      exact Subtype.ext (funext fun i => (constant u i).trans ((congrFun e _).trans (constant v i).symm))
    intro w
    let u : Word X := fun i => w (g i)
    have ker : u ∈ LinearMap.ker D := by
      apply LinearMap.mem_ker.mpr
      ext i
      have hx := (mem (g i) i).mpr ⟨i.property,rfl⟩
      have hy := (mem (g i) (P i)).mp (by rw [step _ _ hx]; exact List.formPerm_apply_mem_of_mem hx)
      let j : X := ⟨P i,hy.1⟩
      change matrix P X d u i = 0
      rw [matrix_entry gap wt fix,eval_interpolate u i (wt _ i.property)]
      change u i + interpolate X d u j = 0
      rw [eval_interpolate u j (wt _ j.property)]
      change w (g i) + w (g (P i)) = 0
      rw [hy.2,twice]
    exact ⟨⟨u,ker⟩,funext fun c => congrArg w ((mem c _).mp (ha c)).2⟩
  have e := D.finrank_range_add_finrank_ker
  rw [(LinearEquiv.ofBijective r bij).finrank_eq,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_coe,ZMod.card] at e
  exact e

end RhoFloor.Track93
