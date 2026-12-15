module

public import RhoFloor.Frontier.Track88Static
public import RhoFloor.Frontier.Track88Width

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {n k l h : ℕ}

theorem route_tree {m : ℕ} {f : Cube m → F} (h : Tree k f l)
    {r : Cube n → Cube m} (hr : Aff r) : Tree k (f ∘ r) l := by
  induction k generalizing f l with
  | zero => exact ⟨(show Deg 2 f from h.1).comp hr,h.2⟩
  | succ k ih =>
    rcases h with ⟨hf,rfl⟩|⟨a,g,b,i,j,ha,hg,hb,rfl,e⟩
    · exact Or.inl ⟨hf.comp hr,rfl⟩
    exact Or.inr ⟨_,_,_,_,_,ha.comp hr,ih hg,ih hb,rfl,fun x => e (r x)⟩

theorem bit_leaves (n : ℕ) (f : Cube (n+1) → F) : ∃ l, Tree n f l := by
  induction n with
  | zero => exact ⟨1,(degree_cap f).mono (by decide),rfl⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih (f ∘ push 0)
    obtain ⟨j,hj⟩ := ih (f ∘ push 1)
    have hd : Aff (drop (n := n+1)) := fun u => ⟨drop u,fun _ => rfl⟩
    refine ⟨i+j,Or.inr ⟨_,_,_,_,_,Deg.coord 0,route_tree hi hd,route_tree hj hd,rfl,?_⟩⟩
    intro x
    have e : push (x 0) (drop x) = x := Fin.cons_self_tail _
    rcases bit (x 0) with h|h <;> simp [h] at e ⊢ <;> rw [e]

theorem adaptive_min {f : Cube (n+1) → F} (hf : Helpers h f) :
    ∃ l, Tree (min h n) f l ∧ l ≤ 2^(min h n) := by
  rcases le_total h n with hn|hn
  · rw [min_eq_left hn]
    exact adaptive_helpers hf id fun u => ⟨u,fun _ => rfl⟩
  · rw [min_eq_right hn]
    obtain ⟨l,hl⟩ := bit_leaves n f
    exact ⟨l,hl,(tree_budget hl).1⟩

theorem retained_sequence {X : Type} (query : X → Cube k) (a : Cube k)
    (realGate replacement : Fin h → X → Prop)
    (localEq : ∀ i x, query x = a → (∀ j < i, replacement j x) →
      (realGate i x ↔ replacement i x)) (x : X) :
    (query x = a ∧ ∀ i, realGate i x) ↔ (query x = a ∧ ∀ i, replacement i x) := by
  constructor
  · rintro ⟨hq,hg⟩
    refine ⟨hq,?_⟩
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih => exact (localEq i x hq ih).mp (hg i)
  · rintro ⟨hq,hg⟩
    exact ⟨hq,fun i => (localEq i x hq fun j _ => hg j).mpr (hg i)⟩

theorem extended_solver {p : Cube n → F} (hp : Helpers h p) (query : Cube n × Cube h → Cube k) :
    ∃ (Q : Fin (h+1) → Cube n × Cube h → F), (∀ i, Deg 2 (Q i)) ∧
      ∀ (R : Cube k → Fin (h+1) → Cube n × Cube h → Prop) [∀ a i z, Decidable (R a i z)],
      (∀ a i z, query z = a → (∀ j < i, R a j z) → (Q i z = 0 ↔ R a i z)) →
      (∑ a, (univ.filter fun z => query z = a ∧ ∀ i, R a i z).card) = sat univ p := by
  obtain ⟨Q,hq,he⟩ := tax_trace hp
  refine ⟨Q,hq,?_⟩
  intro R inst hr
  rw [← he]
  have eq (a : Cube k) : (univ.filter fun z => query z = a ∧ ∀ i, R a i z) =
      (univ.filter fun z => ∀ i, Q i z = 0).filter fun z => query z = a := by
    ext z
    simp only [mem_filter,mem_univ,true_and]
    exact (retained_sequence query a (fun i z => Q i z = 0) _ (hr a) z).symm.trans and_comm
  simp_rw [eq]
  exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _) |>.symm

end RhoFloor.Track88
