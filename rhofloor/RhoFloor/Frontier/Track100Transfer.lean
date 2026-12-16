module

public import RhoFloor.Frontier.Track67Cleanup
public import RhoFloor.Frontier.Track100ShortKey

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

variable {n s d : ℕ}

def detectsPair (P : Equiv.Perm (Cube n)) (s d : ℕ) :=
  ∀ f, Cheap (aff (coords P)) (n-1-d) f → f ∉ (1 : Space (Cube n)) →
    ∀ g, Cheap (inputs n) s g → ∃ x, f x ≠ g x

theorem clean_transfer (P : Equiv.Perm (Cube n)) (hn : 0 < n)
    (detects : detectsPair P s d) : s+2*n-1-d ≤ Tclean P := by
  have sep : Separated P s (n-1-d) := by
    intro f a b
    by_contra h
    obtain ⟨x,e⟩ := detects f b h f a
    exact e rfl
  obtain ⟨C,hc,ht⟩ := Tclean_spec P
  have := (two_end hn sep C hc).2
  omega

theorem decoder_consequence {X Y : Type} (decode : X → Y) (family : Y → Equiv.Perm (Cube n))
    (mask : Y → Prop) (hn : 0 < n) (s d : ℕ)
    (cover : ∀ y, ¬ (mask y ∧ detectsPair (family y) s d) → ∃ x, decode x = y)
    (y : Y) (hole : ∀ x, decode x ≠ y) :
    mask y ∧ s+2*n-1-d ≤ Tclean (family y) := by
  obtain ⟨a,b⟩ := pad_decoder decode id Function.surjective_id mask _ cover y hole
  exact ⟨a,clean_transfer _ hn b⟩


private def edgeMap (x : Cube 4) (i : Fin 4) :=
  x i + if x (i+1) = 1 ∧ x (i+2) = 0 ∧ x (i+3) = 0 then 1 else 0

private theorem edge_inv : Function.Involutive edgeMap := by
  have test : ∀ a b c d : B, ∀ i : Fin 4,
      edgeMap (edgeMap ![a,b,c,d]) i = ![a,b,c,d] i := by decide +kernel
  intro x
  have e : x = ![x 0,x 1,x 2,x 3] := by ext i; fin_cases i <;> rfl
  rw [e]
  exact funext (test _ _ _ _)

private theorem edge_moment (i j : Fin 4) :
    moment (coords id i) (coords edgeMap j) = if i = j then 1 else 0 := by
  revert i j
  decide +kernel

theorem transfer_example :
    ∃ P : Equiv.Perm (Cube 4), detectsPair P 1 3 ∧ 5 ≤ Tclean P := by
  let P : Equiv.Perm (Cube 4) := ⟨edgeMap,edgeMap,edge_inv,edge_inv⟩
  have sep : detectsPair P 1 3 := by
    intro f hf non g hg
    by_contra! he
    rw [← funext he] at hg
    obtain ⟨j,hj,U,hU,hfU⟩ := hf
    have e : j = 0 := by omega
    subst j
    cases hU
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hfU
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun B).mp hb
    obtain ⟨t,le,V,hV,hfV⟩ := hg
    have zero (i : Fin 4) : c i = 0 := by
      have low : coords (id : Cube 4 → Cube 4) i ∈ inputs 4 ^ 1 := by rw [pow_one]; exact aff_mem _ _
      have small := low_moment low (hV.degree (aff_one _) hfV) (by rw [Fintype.card_fin]; omega)
      have van := low_moment low (show a ∈ inputs 4 ^ 0 by rwa [pow_zero]) (by simp)
      have eval (j : Fin 4) : moment (coords id i) (coords P j) = if i = j then 1 else 0 :=
        edge_moment i j
      simpa [← hc,map_add,van,map_sum,eval] using small
    apply non
    rw [← hc]
    simpa [zero] using ha
  exact ⟨P,sep,clean_transfer P (by decide) sep⟩

end RhoFloor.Track100
