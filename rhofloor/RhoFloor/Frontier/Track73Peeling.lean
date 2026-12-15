module

public import RhoFloor.Frontier.Track73Gershgorin
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace RhoFloor.Track73
open Finset

abbrev Cube (α : Type) := α → Bool

variable {α ι J : Type}

def triple (x y z : Cube α) : Cube α := fun i => x i ^^ y i ^^ z i

/-- Closure under ternary XOR describes affine flats, including the empty flat. -/
def Flat (S : Finset (Cube α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, triple x y z ∈ S

def UAC (f : Cube α → Bool) : Prop :=
  ∀ S : Finset (Cube α), S.Nonempty → Flat S →
    ∃ b : Bool, ∃ A : Finset (Cube α), A ⊂ S ∧ Flat A ∧ ∀ x ∈ S, f x = b → x ∈ A

theorem half_flat {A S : Finset (Cube α)} (ha : Flat A) (hs : Flat S)
    (hlt : A ⊂ S) : 2 * A.card ≤ S.card := by
  classical
  by_cases he : A.Nonempty
  · obtain ⟨a,ha'⟩ := he
    obtain ⟨s,hs',hn⟩ := exists_of_ssubset hlt
    let g := triple s a
    have inv (x) : g (g x) = x := by
      funext i; simp only [g,triple]; cases s i <;> cases a i <;> cases x i <;> rfl
    have sub : A.image g ⊆ S \ A := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      refine mem_sdiff.mpr ⟨hs _ hs' _ (hlt.1 ha') _ (hlt.1 hy),fun h => hn ?_⟩
      have eq : triple (g y) a y = s := by
        funext i; simp only [g,triple]; cases s i <;> cases a i <;> cases y i <;> rfl
      exact eq ▸ ha _ h _ ha' _ hy
    have h := card_le_card sub
    rw [card_image_of_injective _ (Function.LeftInverse.injective inv),card_sdiff_of_subset hlt.1] at h
    omega
  simp [not_nonempty_iff_eq_empty.mp he]

theorem pull_triple (p : Cube ι → Cube α)
    (hp : ∀ x y z, p (triple x y z) = triple (p x) (p y) (p z))
    {f : Cube α → Bool} (h : UAC f) : UAC (fun x => f (p x)) := by
  classical
  intro S he hs
  have ht : Flat (S.image p) := by
    intro a ha b hb c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    rw [← hp]
    exact mem_image_of_mem p (hs _ hx _ hy _ hz)
  obtain ⟨b,A,ha,hA,hb⟩ := h _ (he.image p) ht
  refine ⟨b,S.filter (fun x => p x ∈ A),⟨filter_subset _ _,?_⟩,?_,?_⟩
  · intro sub
    apply ha.2
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (sub hy)).2
  · intro x hx y hy z hz
    obtain ⟨sx,ax⟩ := mem_filter.mp hx
    obtain ⟨sy,ay⟩ := mem_filter.mp hy
    obtain ⟨sz,az⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hs _ sx _ sy _ sz,by rw [hp]; exact hA _ ax _ ay _ az⟩
  exact fun x hx hfx => mem_filter.mpr ⟨hx,hb _ (mem_image_of_mem p hx) hfx⟩

theorem pull_flat (w : α → ι) {f : Cube α → Bool} (h : UAC f) :
    UAC (fun x => f (x ∘ w)) :=
  pull_triple (fun x => x ∘ w) (fun _ _ _ => rfl) h

theorem peel (g : J → Cube ι → Bool) (hg : ∀ j, UAC (g j))
    (I : Finset J) (S : Finset (Cube ι)) (hs : Flat S) (hn : S.card < 2^I.card) :
    ∃ y : J → Bool, ∀ x ∈ S, ∃ j ∈ I, g j x ≠ y j := by
  classical
  induction I using Finset.induction_on generalizing S with
  | empty =>
    simp only [card_empty,pow_zero,Nat.lt_one_iff,card_eq_zero] at hn
    exact ⟨fun _ => false,by simp [hn]⟩
  | @insert i I hi ih =>
    by_cases he : S.Nonempty
    · obtain ⟨b,A,ha,hA,hb⟩ := hg i S he hs
      rw [card_insert_of_notMem hi,pow_succ] at hn
      obtain ⟨y,hy⟩ := ih A hA (by have := half_flat hA hs ha; omega)
      refine ⟨Function.update y i b,fun x hx => ?_⟩
      by_cases h : g i x = b
      · obtain ⟨j,hj,hne⟩ := hy x (hb x hx h)
        refine ⟨j,mem_insert_of_mem hj,?_⟩
        rwa [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact ⟨i,mem_insert_self ..,by simpa using h⟩
    exact ⟨fun _ => false, by simp [not_nonempty_iff_eq_empty.mp he]⟩

variable [Fintype ι] [Fintype J]

theorem uac_avoid (f : J → Cube α → Bool) (w : J → α → ι) (hf : ∀ j, UAC (f j))
    (hn : Fintype.card ι + 1 ≤ Fintype.card J) :
    Avoid (fun (x : Cube ι) i => f i (x ∘ w i)) := by
  classical
  obtain ⟨y,hy⟩ := peel _ (fun j => pull_flat (w j) (hf j)) univ univ
    (by intro _ _ _ _ _ _; exact mem_univ _) (by
      simp only [card_univ,Cube,Fintype.card_fun,Fintype.card_bool]
      exact Nat.pow_lt_pow_right (by decide) hn)
  refine ⟨y,fun x hx => ?_⟩
  obtain ⟨j,_,hj⟩ := hy x (mem_univ x)
  exact hj (congrFun hx j)

theorem mixed_avoid (f : J → Cube α → Bool) (w : J → α → ι)
    (hf : ∀ j, UAC (f j) ∨ PTF 19 (f j))
    (hn : 19495 * Fintype.card ι + 19494 ≤ Fintype.card J) :
    Avoid (fun (x : Cube ι) i => f i (x ∘ w i)) := by
  classical
  let A := univ.filter fun j => UAC (f j)
  by_cases h : Fintype.card ι + 1 ≤ A.card
  · apply project_avoid _ (fun j : A => j.val) Subtype.val_injective
    exact uac_avoid (fun j : A => f j) (fun j => w j)
      (fun j => (mem_filter.mp j.property).2) (by rwa [Fintype.card_coe])
  apply project_avoid _ (fun j : ↥(Aᶜ) => j.val) Subtype.val_injective
  refine gershgorin_avoid (L := 19) (by decide) (fun j : ↥(Aᶜ) => f j)
    (fun j => w j) (fun j => (hf j).resolve_left ?_) ?_
  · exact fun hu => (mem_compl.mp j.property) (mem_filter.mpr ⟨mem_univ _,hu⟩)
  rw [Fintype.card_coe,card_compl]
  omega
