module

public import RhoFloor.Frontier.Track87Bias

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Track61 Finset Submodule Equiv
open Track58 (diff RM rm_succ)
open scoped Classical

variable {n d j k : ℕ} {f : Word (Cube n)}

def ones {X : Type} [Fintype X] (f : Word X) := univ.filter fun x => f x = 1

theorem ones_comp {X : Type} [Fintype X] (f : Word X) (e : Perm X) :
    ones (f ∘ e) = (ones f).map e.symm.toEmbedding := by
  ext x
  simp [ones]

theorem weight_floor (hf : f ∈ RM _ d) (hne : f ≠ 0) :
    2^n ≤ 2^d * (ones f).card := by
  by_cases h : f ∈ (1 : Space (Cube n))
  · obtain rfl := (const_cases h).resolve_left hne
    simp only [ones,Pi.one_apply,filter_true,card_univ,Track67.cube_card]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  induction d generalizing f with
  | zero =>
    exact (h (mem_one.mpr ⟨f 0,funext fun x => (hf Fin.elim0 x).symm⟩)).elim
  | succ d ih =>
    have ex : ∃ a, f a ≠ f 0 := by
      by_contra! e
      exact h (mem_one.mpr ⟨f 0,funext fun x => (e x).symm⟩)
    obtain ⟨a,ha⟩ := ex
    have hn : diff a f ≠ 0 := fun hz => ha (by
      simpa [Track58.diff_apply,sub_eq_zero] using congrFun hz 0)
    have hl : 2^n ≤ 2^d * (ones (diff a f)).card := by
      by_cases ht : diff a f ∈ (1 : Space (Cube n))
      · rw [(const_cases ht).resolve_left hn]
        simp only [ones,Pi.one_apply,filter_true,card_univ,Track67.cube_card]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      exact ih (rm_succ.mp hf a) hn ht
    let e := Equiv.addRight a
    have hs : ones (diff a f) ⊆ ones f ∪ ones (f ∘ e) := by
      intro x hx
      apply mem_union.mpr
      have hh := (show ∀ a b : B, b-a = 1 → a = 1 ∨ b = 1 by decide) (f x) (f (x+a)) (mem_filter.mp hx).2
      exact hh.imp (fun h => mem_filter.mpr ⟨mem_univ _,h⟩) (fun h => mem_filter.mpr ⟨mem_univ _,h⟩)
    have hh := (card_le_card hs).trans (card_union_le ..)
    rw [ones_comp,card_map,← two_mul] at hh
    rw [pow_succ,mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left _ hh)

theorem weight_interval (hf : f ∈ inputs n ^ d) (hn : d ≤ n)
    (hne : f ∉ (1 : Space (Cube n))) :
    2^(n-d) ≤ (ones f).card ∧ 2^(n-d) + (ones f).card ≤ 2^n := by
  have base (g : Word (Cube n)) (hg : g ∈ inputs n ^ d) (h : g ≠ 0) :
      2^(n-d) ≤ (ones g).card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^d)
    rw [← pow_add, Nat.add_sub_of_le hn]
    exact weight_floor (affine_products d (pow_mono (inputs_rm _) d hg)) h
  have h1 : 1 ≤ inputs n ^ d := by
    simpa using pow_up (aff_one (coords (id : Cube n → Cube n))) (Nat.zero_le d)
  have ht := base (1+f) (add_mem (one_le.mp h1) hf) (by
    intro e
    have : f = 1 := by funext x; exact (show ∀ a : B, 1+a = 0 → a = 1 by decide) _ (congrFun e x)
    exact hne (this.symm ▸ one_le.mp (le_refl (1 : Space (Cube n)))))
  have eq : ones (1+f) = (ones f)ᶜ := by
    ext x
    simp only [ones,mem_compl,mem_filter,mem_univ,true_and,Pi.add_apply,Pi.one_apply]
    exact (show ∀ a : B, 1+a = 1 ↔ ¬a = 1 by decide) _
  rw [eq,card_compl,Track67.cube_card] at ht
  have hc := (ones f).card_le_univ
  rw [Track67.cube_card] at hc
  exact ⟨base f hf (fun e => hne (e.symm ▸ zero_mem _)),by omega⟩

def pool (n k : ℕ) := (univ : Finset (Word (Cube n))).filter fun g =>
  Cheap (inputs n) k g ∧ g ∉ (1 : Space (Cube n))

theorem cheap_count (n k : ℕ) :
    (univ.filter fun f => Cheap (inputs n) k f).card ≤ 2^bits n 1 k := by
  let D := univ.filter fun f => Cheap (inputs n) k f
  have sub : D.image scalar ⊆ descriptions n 1 k := by
    rintro _ hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,P,p,hp⟩ := (mem_filter.mp hf).2
    exact covered ((mc_le ⟨_,p,aff_le ((aff_one _).trans p.le) (fun _ => hp)⟩).trans hi)
  have hi : Function.Injective (@scalar n) := fun _ _ h => funext fun x => congrFun (congrFun h x) 0
  have hh := card_le_card sub
  rw [card_image_of_injective _ hi] at hh
  exact hh.trans (shannon ..)

theorem pool_count (n k : ℕ) : (pool n k).card ≤ 2^bits n 1 k :=
  by
    apply le_trans _ (cheap_count n k)
    apply card_le_card
    intro g hg
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2.1⟩

theorem pool_weight (hk : k+1 ≤ n) (hg : f ∈ pool n k) :
    2^(n-(k+1)) ≤ (ones f).card ∧ 2^(n-(k+1)) + (ones f).card ≤ 2^n := by
  obtain ⟨⟨i,hi,P,p,hp⟩,hne⟩ := (mem_filter.mp hg).2
  exact weight_interval (pow_up (aff_one _) (Nat.succ_le_succ hi)
    (p.degree (aff_one _) hp)) hk hne

theorem output_pull (F : Perm (Cube n)) (hy : Cheap (aff (coords F)) k f)
    (hn : f ∉ (1 : Space (Cube n))) : ∃ g ∈ pool n k, g ∘ F = f := by
  obtain ⟨i,hi,P,p,hp⟩ := hy
  have q := p.pull F.symm
  rw [pull_aff,show ⇑F ∘ ⇑F.symm = id by funext x; simp] at q
  have eq : (f ∘ F.symm) ∘ F = f := by funext x; simp
  refine ⟨_,mem_filter.mpr ⟨mem_univ _,⟨i,hi,_,q,⟨_,hp,rfl⟩⟩,?_⟩,eq⟩
  intro hh
  obtain ⟨c,hc⟩ := mem_one.mp hh
  change _ = f ∘ F.symm at hc
  exact hn (mem_one.mpr ⟨c,by rw [← eq,← hc]; rfl⟩)

end RhoFloor.Track87
