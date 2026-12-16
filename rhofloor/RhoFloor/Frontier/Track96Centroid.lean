module

public import RhoFloor.Frontier.Track73Schedule
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace RhoFloor.Track96

open Finset
variable {I D : Type} [Fintype I] [DecidableEq I]

abbrev Eval (I D : Type) := D → (I → Bool) → Bool

/-- Induction principle for supplied binary trees. Unary gates use a dummy constant.
The description is shared by both children. -/
def Formula (w : I → ℕ) (F : Eval I D) :=
  ∀ P : (I → ℕ) → Eval I D → Prop,
    (∀ i, P (Pi.single i 1) (fun _ x => x i)) →
    (∀ c : D → Bool, P 0 (fun d _ => c d)) →
    (∀ u v A B (g : Bool → Bool → Bool), P u A → P v B →
      P (u+v) (fun d x => g (A d x) (B d x))) → P w F

def Reads (w : I → ℕ) (F : Eval I D) :=
  ∀ d x y, (∀ i, w i ≠ 0 → x i = y i) → F d x = F d y

def SplitAt (b : ℕ) (w : I → ℕ) (F : Eval I D) :=
  ∃ (u v e : I → ℕ) (U V : Eval I D) (H : Bool → Eval I D) (g : Bool → Bool → Bool),
    w = u+v+e ∧ (∑ i, u i) ≤ b ∧ (∑ i, v i) ≤ b ∧ b < (∑ i, (u+v) i) ∧
    Reads u U ∧ Reads v V ∧ (∀ z, Reads e (H z)) ∧
    ∀ d x, F d x = H (g (U d x) (V d x)) d x

omit [Fintype I] [DecidableEq I] in
private theorem combine_reads {u v : I → ℕ} {A B : Eval I D} (ha : Reads u A)
    (hb : Reads v B) (g : Bool → Bool → Bool) :
    Reads (u+v) (fun d x => g (A d x) (B d x)) := by
  intro d x y h
  simp only [Pi.add_apply] at h
  dsimp only
  rw [ha d x y (fun i hi => h i (by omega)),hb d x y (fun i hi => h i (by omega))]

omit [DecidableEq I] in
private theorem lift_split {b : ℕ} {u v : I → ℕ} {A B : Eval I D}
    (ha : SplitAt b u A) (hb : Reads v B) (g : Bool → Bool → Bool) :
    SplitAt b (u+v) (fun d x => g (A d x) (B d x)) := by
  obtain ⟨r,s,e,U,V,H,k,rfl,h₁,h₂,h₃,hU,hV,hH,h⟩ := ha
  exact ⟨r,s,e+v,U,V,fun z d x => g (H z d x) (B d x),k,add_assoc ..,
    h₁,h₂,h₃,hU,hV,fun z => combine_reads (hH z) hb g,by intro d x; dsimp only; rw [h d x]⟩

theorem heavy_descent {w : I → ℕ} {F : Eval I D} (h : Formula w F) (b : ℕ) (hb : 1 ≤ b) :
    Reads w F ∧ (b < ∑ i, w i → SplitAt b w F) := by
  refine h (fun u A => Reads u A ∧ (b < ∑ i, u i → SplitAt b u A)) ?_ ?_ ?_
  · intro i
    exact ⟨fun _ _ _ eq => eq i (by simp),by simp [Pi.single_apply]; omega⟩
  · intro c
    exact ⟨fun _ _ _ _ => rfl,by simp⟩
  intro u v A B g ha hc
  refine ⟨combine_reads ha.1 hc.1 g,fun ht => ?_⟩
  by_cases hl : b < ∑ i, u i
  · exact lift_split (ha.2 hl) hc.1 g
  by_cases hr : b < ∑ i, v i
  · rw [add_comm u v]
    exact lift_split (hc.2 hr) ha.1 (fun x y => g y x)
  exact ⟨u,v,0,A,B,fun z _ _ => z,g,(add_zero _).symm,le_of_not_gt hl,le_of_not_gt hr,
    ht,ha.1,hc.1,fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩

theorem weighted_centroid {w : I → ℕ} {F : Eval I D} (h : Formula w F) (hp : 1 < ∑ i, w i) :
    let b := (∑ i, w i)/2
    ∃ (u v e : I → ℕ) (U V q slope : Eval I D) (g : Bool → Bool → Bool),
      w = u+v+e ∧ (∑ i, u i) ≤ b ∧ (∑ i, v i) ≤ b ∧ (∑ i, e i) ≤ b ∧
      Reads u U ∧ Reads v V ∧ Reads e q ∧ Reads e slope ∧
      ∀ d x, F d x = (q d x ^^ (slope d x && g (U d x) (V d x))) := by
  intro b
  obtain ⟨u,v,e,U,V,H,g,eq,hu,hv,hc,hU,hV,hH,hF⟩ :=
    (heavy_descent h b (by unfold b; omega)).2 (by unfold b; omega)
  refine ⟨u,v,e,U,V,H false,fun d x => H false d x ^^ H true d x,g,eq,hu,hv,?_,hU,hV,hH false,?_,?_⟩
  · have he : (∑ i, w i) = (∑ i, (u+v) i) + ∑ i, e i := by
      rw [eq]; simp only [Pi.add_apply,sum_add_distrib]
    unfold b at *
    omega
  · intro d x y he
    dsimp only
    rw [hH false d x y he,hH true d x y he]
  intro d x
  rw [hF]
  dsimp only
  cases g (U d x) (V d x) <;> cases H false d x <;> cases H true d x <;> rfl

def supportOf (w : I → ℕ) := univ.filter (fun i => w i ≠ 0)

theorem table_size (w : I → ℕ) :
    Fintype.card (↥(supportOf w) → Bool) ≤ 2^(∑ i, w i) := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = ∑ _i ∈ supportOf w, 1 := by simp
    _ ≤ ∑ i ∈ supportOf w, w i := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem tabulate {w : I → ℕ} {F : Eval I D} (h : Reads w F) (d : D) :
    ∃ T : (↥(supportOf w) → Bool) → Bool, ∀ x, F d x = T (fun i => x i) := by
  refine ⟨fun x => F d (fun i => if hi : i ∈ supportOf w then x ⟨i,hi⟩ else false),?_⟩
  intro x
  exact h d _ _ (fun i hi => by simp [supportOf,hi])

theorem four_tables (p u v e : ℕ) (hu : u ≤ p/2) (hv : v ≤ p/2) (he : e ≤ p/2) :
    2^u+2^v+2*2^e ≤ 4*2^(p/2) := by
  have mono := @Nat.pow_le_pow_right 2 (by decide)
  have h₁ := mono hu
  have h₂ := mono hv
  have h₃ := mono he
  omega
