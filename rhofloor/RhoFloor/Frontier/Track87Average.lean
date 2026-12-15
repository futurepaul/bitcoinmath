module

public import Mathlib.Data.Fintype.Perm
public import RhoFloor.Frontier.Track87Transmission

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Equiv Finset
open scoped Classical
variable {V E I J M Y : Type} {G : Pairs V E} {D : Pairs V I}

def preserves (G : Pairs V E) (g : Perm V) (e : Perm E) :=
  ∀ i, (g (G.l i) = G.l (e i) ∧ g (G.r i) = G.r (e i)) ∨
    (g (G.l i) = G.r (e i) ∧ g (G.r i) = G.l (e i))

def autos (G : Pairs V E) (D : Pairs V I) :=
  {g : Perm V | (∃ e, preserves G g e) ∧ (∃ d, preserves D g d)}

private theorem compose {g u : Perm V} {e a : Perm E} (hg : preserves G g e)
    (hu : preserves G u a) : preserves G (g*u) (e*a) := by
  intro i
  simp only [Perm.mul_apply]
  rcases hu i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> rcases hg (a i) with h|h <;> tauto

private theorem transport {g : Perm V} {e : Perm E} (hg : preserves G g e) (S : Set V) (u v : V) :
    profile G (g '' S) (g u) ≠ profile G (g '' S) (g v) ↔ profile G S u ≠ profile G S v := by
  rw [separated_cut,separated_cut]
  constructor
  · rintro ⟨A,hu,hv,h⟩
    refine ⟨g ⁻¹' A,hu,hv,fun i l r => ?_⟩
    have h₁ : g (G.l i) ∉ g '' S := by simpa using l
    have h₂ : g (G.r i) ∉ g '' S := by simpa using r
    simp only [Set.mem_preimage]
    rcases hg i with ⟨a,b⟩|⟨a,b⟩ <;> simp only [a,b] at h₁ h₂ ⊢
    · exact h _ h₁ h₂
    exact (h _ h₂ h₁).symm
  rintro ⟨A,hu,hv,h⟩
  refine ⟨g '' A,by simpa,by simpa,?_⟩
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  rcases hg i with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b] <;> simp only [Equiv.image_eq_preimage_symm,Set.mem_preimage,Equiv.symm_apply_apply]
  · exact h i
  exact fun x y => (h i y x).symm

private theorem reindex {g : Perm V} (hg : g ∈ autos G D) (S U : Set V) [Fintype I] :
    mass (demands G D (g '' S) ∩ demands G D (g '' U)) = mass (demands G D S ∩ demands G D U) := by
  obtain ⟨⟨e,he⟩,⟨d,hd⟩⟩ := hg
  unfold mass
  rw [← Equiv.sum_comp d]
  apply sum_congr rfl
  intro i _
  have h (A : Set V) : d i ∈ demands G D (g '' A) ↔ i ∈ demands G D A := by
    simp only [demands,Set.mem_ofPred_eq]
    rcases hd i with ⟨l,r⟩|⟨l,r⟩ <;> rw [← l,← r,transport he]
    exact ne_comm
  simp only [Set.mem_inter_iff,h]

variable [Fintype V]

def average (G : Pairs V E) (D : Pairs V I) (f : autos G D → ℝ) :=
  (∑ g, f g) / Fintype.card (autos G D)

private theorem avg_add (f h : autos G D → ℝ) :
    average G D (fun g => f g + h g) = average G D f + average G D h := by
  rw [average,average,average,sum_add_distrib,add_div]

private theorem avg_scalar (c : ℝ) : average G D (fun _ => c) = c := by
  let : Nonempty (autos G D) := ⟨1,⟨1,fun i => .inl ⟨rfl,rfl⟩⟩,⟨1,fun i => .inl ⟨rfl,rfl⟩⟩⟩
  simp only [average,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

private theorem avg_order {f h : autos G D → ℝ} (a : ∀ g, f g ≤ h g) :
    average G D f ≤ average G D h :=
  div_le_div_of_nonneg_right (sum_le_sum fun g _ => a g) (by positivity)

variable [Fintype I] {T : ℕ} {P : Protocol G D M Y T} {B : ℝ} (H : Information P B)

def sym (S : Set V) := average G D (fun g => entropy H (g.val '' S))

theorem sym_invariant {g : Perm V} (hg : g ∈ autos G D) (S : Set V) :
    sym H (g '' S) = sym H S := by
  let f (a : autos G D) : autos G D := ⟨a.val*g,by
    obtain ⟨⟨e,he⟩,⟨d,hd⟩⟩ := hg
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := a.property
    exact ⟨⟨_,compose hb he⟩,⟨_,compose hc hd⟩⟩⟩
  have inj : Function.Injective f := fun a b h =>
    Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  let u := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  unfold sym average
  rw [← Equiv.sum_comp u (fun a : autos G D => entropy H (a.val '' S))]
  simp only [Set.image_image]
  rfl

theorem sym_total : sym H Set.univ = Fintype.card I * B := by
  simp only [sym,Equiv.image_eq_preimage_symm,Set.preimage_univ,total_entropy,avg_scalar]

theorem sym_sub (S U : Set V) :
    sym H (S ∪ U) + sym H (S ∩ U) ≤ sym H S + sym H U := by
  unfold sym
  rw [← avg_add,← avg_add]
  apply avg_order
  intro g
  rw [Set.image_union,Set.image_inter g.val.injective]
  exact (entropy_shannon H _ _).1

theorem sym_common (S U : Set V) :
    sym H (S ∪ U) + mass (demands G D S ∩ demands G D U) * B ≤ sym H S + sym H U := by
  unfold sym
  rw [← avg_scalar (G := G) (D := D) (mass _ * B),← avg_add,← avg_add]
  apply avg_order
  intro g
  rw [Set.image_union,← reindex g.property]
  exact (entropy_shannon H _ _).2

variable [Fintype E] [Fintype J]

theorem sym_partition (p : V → J) :
    ∑ j, sym H {v | p v = j} ≤ sym H Set.univ + crossing G p := by
  have h (g : autos G D) :
      ∑ j, entropy H (g.val '' {v | p v = j}) ≤ entropy H (g.val '' Set.univ) + crossing G p := by
    have he : crossing G (p ∘ g.val.symm) = crossing G p := by
      obtain ⟨e,he⟩ := g.property.1
      unfold crossing
      rw [← Equiv.sum_comp e]
      apply sum_congr rfl
      intro i _
      rcases he i with ⟨l,r⟩|⟨l,r⟩ <;> simp [← l,← r,ne_comm]
    have eq (j) : g.val '' {v | p v = j} = {v | (p ∘ g.val.symm) v = j} := by
      ext v; simp [Equiv.image_eq_preimage_symm]
    simp only [eq,Set.image_univ_of_surjective g.val.surjective,← he]
    exact partition_capacity H _
  have a := avg_order h
  rw [avg_add,avg_scalar] at a
  unfold sym average
  simp only [div_eq_mul_inv,← sum_mul] at a ⊢
  rw [sum_comm]
  exact a

end RhoFloor.Track87
