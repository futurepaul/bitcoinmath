module

public import RhoFloor.Frontier.Track82Signals
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72 Polynomial
variable {A K : Type} [Field K] [Algebra B K] {S T : Space A}
variable {m d : ℕ} {u v : A → K} {p q : A → K[X]}

/-- The same AND budget is available on any pair of already computed words. -/
def Multiplier (K : Type) [Field K] [Algebra B K] (m : ℕ) :=
  ∀ (A : Type) (S : Space A), 1 ≤ S → ∀ u v : A → K, Signal S u → Signal S v →
    Build S m (fun T => Signal T (fun x => u x * v x))

theorem bank (M : Multiplier K m) (ho : 1 ≤ S) (a b : Fin d → A → K)
    (ha : ∀ i, Signal S (a i)) (hb : ∀ i, Signal S (b i)) :
    Build S (d*m) (fun T => ∀ i, Signal T (fun x => a i x * b i x)) := by
  induction d generalizing S with
  | zero => exact ⟨_,by rw [zero_mul]; exact .start,fun i => i.elim0⟩
  | succ d ih =>
    rw [Nat.succ_mul]
    apply (ih ho (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha _) (fun i => hb _)).bind
    intro T ht hs
    obtain ⟨R,r,hr⟩ := M _ T (ho.trans ht) _ _ ((ha 0).up ht) ((hb 0).up ht)
    exact ⟨_,r,fun i => Fin.cases hr (fun j => (hs j).up r.le) i⟩

theorem Signal.amap (h : Signal S u) (f : K →+ K) :
    Signal S (fun x => f (u x)) := by
  induction h with
  | bitwire g a hg =>
    convert Signal.bitwire g (f a) hg using 1
    funext x
    rcases bit (g x) with h|h <;> simp [h]
  | add _ _ ha hb => simp only [map_add]; exact .add ha hb

def PolyWord (S : Space A) (p : A → K[X]) :=
  ∀ f : K[X] →+ K, Signal S (fun x => f (p x))

theorem PolyWord.up (h : PolyWord S p) (l : S ≤ T) : PolyWord T p :=
  fun f => (h f).up l

theorem PolyWord.atPoint (h : PolyWord S p) (z : K) : Signal S (fun x => (p x).eval z) :=
  h (evalRingHom z).toAddMonoidHom

theorem PolyWord.transform (h : PolyWord S p) (g : K[X] →+ K[X]) :
    PolyWord S (fun x => g (p x)) := fun f => h (f.comp g)

theorem PolyWord.add (h : PolyWord S p) (g : PolyWord S q) :
    PolyWord S (fun x => p x + q x) := by
  intro f; simp only [map_add]; exact .add (h _) (g _)

theorem PolyWord.term (h : Signal S u) (r : K[X]) : PolyWord S (fun x => C (u x) * r) :=
  fun f => h.amap (f.comp ((LinearMap.mulRight K r).toAddMonoidHom.comp C.toAddMonoidHom))

omit [Algebra B K] in
theorem interpolation (z : Fin d ↪ K) (p : K[X]) (hp : p.natDegree < d) :
    p = ∑ i, C (p.eval (z i)) * Lagrange.basis univ z i := by
  have hh : p.degree < ↑(univ : Finset (Fin d)).card := by
    rw [card_univ,Fintype.card_fin]
    by_cases h : p = 0
    · simp [h]
    exact (natDegree_lt_iff_degree_lt h).mp hp
  exact (Lagrange.eq_interpolate z.injective.injOn hh).trans (Lagrange.interpolate_apply ..)

theorem interpolate_word (z : Fin d ↪ K) (h : ∀ x, (p x).natDegree < d)
    (g : ∀ i, Signal S (fun x => (p x).eval (z i))) : PolyWord S p := by
  intro f
  have eq (x : A) : f (p x) =
      ∑ i, f (C ((p x).eval (z i)) * Lagrange.basis univ z i) :=
    (congrArg f (interpolation z _ (h x))).trans (map_sum ..)
  simp_rw [eq]
  exact sigSum _ (a := fun i x => f (C ((p x).eval (z i)) * Lagrange.basis univ z i))
    (fun i _ => PolyWord.term (g i) _ _)

theorem poly_product [Fintype K] (M : Multiplier K m) (ho : 1 ≤ S)
    (hp : PolyWord S p) (hq : PolyWord S q) (hd : d ≤ Fintype.card K)
    (h : ∀ x, (p x*q x).natDegree < d) :
    Build S (d*m) (fun T => PolyWord T (fun x => p x*q x)) := by
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card K by simpa using hd)
  obtain ⟨T,r,hr⟩ := bank M ho _ _ (fun i => hp.atPoint (z i)) (fun i => hq.atPoint (z i))
  refine ⟨_,r,interpolate_word z h (fun i => ?_)⟩
  simp only [eval_mul]; exact hr i

theorem unit_product [Fintype K] (M : Multiplier K m) (ho : 1 ≤ S)
    (hp : PolyWord S p) (hq : PolyWord S q) (hd : d < Fintype.card K)
    (h : ∀ x, (p x*q x).natDegree ≤ d) (hz : ∀ x, (p x*q x).eval 0 = 1) :
    Build S (d*m) (fun T => PolyWord T (fun x => p x*q x)) := by
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d+1)) ≤ Fintype.card K by simpa using hd)
  let z : Fin (d+1) ↪ K := w.trans (Equiv.subRight (w 0)).toEmbedding
  obtain ⟨T,r,hr⟩ := bank M ho _ _ (fun i : Fin d => hp.atPoint (z i.succ))
    (fun i => hq.atPoint (z i.succ))
  refine ⟨_,r,interpolate_word z (fun x => Nat.lt_succ_of_le (h x)) ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [show z 0 = 0 from sub_self _]
    simp only [hz]
    exact sigConst (ho.trans r.le) _
  · simp only [eval_mul]; exact hr j

/-- Apply the transpose of multiplication by q to a moving linear functional. -/
def Functional (S : Space A) (d : ℕ) (l : A → K[X] →ₗ[K] K) :=
  ∀ p : K[X], p.natDegree < d → Signal S (fun x => l x p)

theorem transpose [Fintype K] (M : Multiplier K m) (ho : 1 ≤ S)
    (hq : PolyWord S q) (hd : 2*d ≤ Fintype.card K) (h : ∀ x, (q x).natDegree ≤ d)
    {l : A → K[X] →ₗ[K] K} (hl : Functional S (2*d) l) :
    Build S (2*d*m) (fun T => Functional T d
      (fun x => (l x).comp (LinearMap.mulRight K (q x)))) := by
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2*d)) ≤ Fintype.card K by simpa using hd)
  have hb (i : Fin (2*d)) : (Lagrange.basis univ z i).natDegree < 2*d := by
    have g := Lagrange.degree_basis z.injective.injOn (mem_univ i)
    rw [card_univ,Fintype.card_fin] at g
    rw [natDegree_eq_of_degree_eq_some g]
    have := i.isLt; omega
  obtain ⟨T,r,hr⟩ := bank M ho _ _ (fun i => hq.atPoint (z i)) (fun i => hl _ (hb i))
  refine ⟨_,r,fun a ha => ?_⟩
  have eq (x : A) : l x (a * q x) = ∑ i, a.eval (z i) *
      ((q x).eval (z i) * l x (Lagrange.basis univ z i)) := by
    rw [interpolation z (a*q x) (natDegree_mul_le.trans_lt (by have := h x; omega)),map_sum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,mul_assoc]
  change Signal T (fun x => l x (a*q x))
  simp_rw [eq]
  exact sigSum _ (a := fun i x => a.eval (z i) *
    ((q x).eval (z i) * l x (Lagrange.basis univ z i))) (fun i _ => (hr i).scale _)

end RhoFloor.Track82
