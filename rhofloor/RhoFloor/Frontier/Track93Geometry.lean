module

public import RhoFloor.Frontier.Track67Flags
public import RhoFloor.Frontier.Track67Cleanup

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n j k r : ℕ}

abbrev Poly (n d : ℕ) : Space (Cube n) := aff (coords id) ^ d
abbrev Masks (n : ℕ) := aff (coords (id : Cube n → Cube n))

/-- Equations use affine masks. Repetitions and dependent constraints are allowed. -/
def Flat (n k : ℕ) (w : Cube n) (U : Set (Cube n)) : Prop :=
  ∃ A : List (Word (Cube n)), A.length ≤ k ∧ (∀ a ∈ A, a ∈ Masks n) ∧
    ∀ x, x ∈ U ↔ ∀ a ∈ A, a x = a w

theorem product_degree {P : Space (Cube n)} (p : Program (Masks n) j P) (b : ℕ) :
    P ^ b ≤ Poly n (b+j) := by
  rw [Nat.add_comm]
  exact p.power (aff_one _) _

private theorem restrict_gates {P : Space (Cube n)} (p : Program (Masks n) j P)
    (w : Cube n) :
    ∃ A : List (Word (Cube n)), A.length ≤ j ∧ (∀ a ∈ A, a ∈ Masks n) ∧
      ∀ h ∈ P, ∃ b ∈ Masks n, ∀ x, (∀ a ∈ A, a x = a w) → h x = b x := by
  induction p with
  | start => exact ⟨[],le_rfl,by simp,fun h hh => ⟨h,hh,fun _ _ => rfl⟩⟩
  | @gate i P u v _ hu hv ih =>
    obtain ⟨A,hA,ha,rep⟩ := ih
    obtain ⟨a,am,ea⟩ := rep u hu
    obtain ⟨b,bm,eb⟩ := rep v hv
    refine ⟨a::A,by simpa using hA,by simp [am]; exact ha,?_⟩
    intro h hh
    rcases cases_plus hh with hh | ⟨g,hg,rfl⟩
    · obtain ⟨c,hc,ec⟩ := rep h hh
      exact ⟨c,hc,fun x hx => ec x fun l hl => hx l (List.mem_cons_of_mem _ hl)⟩
    obtain ⟨c,hc,ec⟩ := rep g hg
    refine ⟨c + a w • b,add_mem hc (smul_mem _ _ bm),?_⟩
    intro x hx
    have ex : ∀ l ∈ A, l x = l w := fun l hl => hx l (List.mem_cons_of_mem _ hl)
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,ec x ex,ea x ex,
      eb x ex,hx a List.mem_cons_self]

theorem cheap_flat {h : Word (Cube n)} (hc : Cheap (Masks n) k h) (w : Cube n) :
    ∃ U, Flat n (k+1) w U ∧ ∀ x ∈ U, h x = h w := by
  obtain ⟨j,hj,P,hp,hh⟩ := hc
  obtain ⟨A,hA,ha,rep⟩ := restrict_gates hp w
  obtain ⟨b,hb,eb⟩ := rep h hh
  refine ⟨{x | ∀ a ∈ b::A, a x = a w},⟨b::A,by simp; omega,by simp [hb]; exact ha,fun _ => Iff.rfl⟩,?_⟩
  intro x hx
  exact (eb x fun l hl => hx l (List.mem_cons_of_mem _ hl)).trans
    ((hx b List.mem_cons_self).trans (eb w fun _ _ => rfl).symm)

theorem cheap_degree {h : Word (Cube n)} (hc : Cheap (Masks n) k h) :
    h ∈ Poly n (k+1) := by
  obtain ⟨j,hj,P,hp,hh⟩ := hc
  exact pow_up (aff_one _) (Nat.add_le_add_right hj 1) (hp.degree (aff_one _) hh)

def Detects (P : Equiv.Perm (Cube n)) (r k : ℕ) : Prop :=
  ∀ h, Cheap (Masks n) k h → (∀ f ∈ Poly n r, moment f (h ∘ P) = 0) →
    ∀ x y, h x = h y

theorem detector_separates {P : Equiv.Perm (Cube n)} (hr : r+1 < n)
    (h : Detects P r k) : Separated P (n-r-2) k := by
  intro g hx hy
  obtain ⟨j,hj,S,hp,hg⟩ := hy
  have pull := hp.pull P.symm
  rw [pull_aff,show (P : Cube n → Cube n) ∘ P.symm = id from funext P.apply_symm_apply] at pull
  have eq : (g ∘ P.symm) ∘ P = g := by ext x; simp
  have c := h (g ∘ P.symm) ⟨_,hj,_,pull,⟨_,hg,rfl⟩⟩ (by
    intro f hf
    rw [eq]
    exact low_moment hf (cheap_degree hx) (by rw [Fintype.card_fin]; omega))
  have ec (x : Cube n) : g x = g 0 := by simpa using c (P x) (P 0)
  rw [one_eq_span]
  exact mem_span_singleton.mpr ⟨g 0,funext fun x => by simp [ec x]⟩

theorem detector_price {P : Equiv.Perm (Cube n)} (hr : r+1 < n)
    (h : Detects P r k) : 2*n+k-r-2 ≤ Tclean P := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec P
  have := (two_end (by omega) (detector_separates hr h) C hc).2
  omega

end RhoFloor.Track93
