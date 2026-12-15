module

public import RhoFloor.Frontier.Track90Graph

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {n s : ℕ}
abbrev Signal (n : ℕ) := Word (Cube n)
abbrev Network (n s : ℕ) := Fin s → Fin 2 → Signal n

def node (u : Network n s) (i : Fin s) := u i 0 * u i 1

def adjusted (u : Network n s) (x : Cube n) : PairSpace s := fun i b => u i b x

def shift (c : Signal n →ₗ[B] B) : Cube n := fun i => c (coords id i)

def consistent (u : Network n s) (x : Cube n) (c : Signal n →ₗ[B] B) : Prop :=
  ∀ i, (u i 0 x + c (u i 0)) * (u i 1 x + c (u i 1)) = node u i x + c (node u i)

def traceOK (u : Network n s) (W : Space (Cube n)) : Prop :=
  lin (node u) ≤ W ∧ (∀ i b, u i b ∈ W) ∧
  ∀ c : Signal n →ₗ[B] B, c 1 = 0 → ∀ x, consistent u x c →
    ∀ w ∈ W, w (x + shift c) = w x + c w

abbrev outputs (F : Equiv.Perm (Cube n)) := aff (coords F)

theorem collision_test {u : Network n s} {W : Space (Cube n)} {F : Equiv.Perm (Cube n)}
    (ht : traceOK u W) (hy : outputs F ≤ W) (hu : Function.Surjective (adjusted u))
    (c : Signal n →ₗ[B] B) (hc : outputs F ≤ LinearMap.ker c)
    (hs : ∀ i, c (node u i) ≠ 0 → ∃ b, c (u i b) ≠ 0) : W ≤ LinearMap.ker c := by
  have pair : ∀ (h : Cube 2) (r : B), (r ≠ 0 → ∃ b, h b ≠ 0) →
      ∃ v : Cube 2, (v 0 + h 0)*(v 1 + h 1) = v 0 * v 1 + r := by decide +kernel
  choose v hv using fun i => pair (fun b => c (u i b)) (c (node u i)) (hs i)
  obtain ⟨x,rfl⟩ := hu v
  have he := ht.2.2 c (hc (one_le.mp (aff_one _))) x hv
  have eq : x + shift c = x := by
    apply F.injective
    ext i
    have hi : c (coords F i) = 0 := hc (aff_mem _ i)
    simpa [hi,coords] using he _ (hy (aff_mem _ i))
  intro w hw
  have h := he w hw
  rw [eq] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm) : c w = 0)

private theorem pivots {X : Type} [Fintype X] (Y W : Space X) (g : Fin s → Word X)
    (hw : W = Y ⊔ lin g) (hd : dim W = dim Y + s) :
    ∃ c : Fin s → Word X →ₗ[B] B, (∀ j, Y ≤ LinearMap.ker (c j)) ∧
      ∀ j i, c j (g i) = if i = j then 1 else 0 := by
  have one (j : Fin s) : ∃ c : Word X →ₗ[B] B, Y ≤ LinearMap.ker c ∧
      ∀ i, c (g i) = if i = j then 1 else 0 := by
    let R := (univ : Finset (Fin s)).erase j
    let P := Y ⊔ lin (fun i : R => g i)
    have hm (i) (h : i ≠ j) : g i ∈ P :=
      mem_sup_right (lin_mem (fun i : R => g i) ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩⟩)
    have hn : g j ∉ P := by
      intro he
      have le : W ≤ P := by
        rw [hw]
        refine sup_le le_sup_left (span_le.mpr ?_)
        rintro _ ⟨i,rfl⟩
        by_cases h : i = j
        · exact h.symm ▸ he
        exact hm i h
      have h : dim W ≤ dim P := finrank_mono le
      have hu := cut_bound (P := Y) (Q := lin (fun i : R => g i)) bot_le bot_le
      have hl := lin_dim (fun i : R => g i)
      rw [Fintype.card_coe] at hl
      have hr : R.card < s := (card_lt_card (erase_ssubset (mem_univ j))).trans_eq (by simp)
      unfold P at h
      omega
    obtain ⟨c,hc,hp⟩ := Submodule.exists_le_ker_of_notMem hn
    refine ⟨c,le_trans le_sup_left hp,fun i => ?_⟩
    split
    · subst i; exact (bit _).resolve_left hc
    next h => exact hp (hm i h)
  choose c ha hb using one
  exact ⟨c,ha,hb⟩

def sourceOrder (edge : Fin s → Fin s → Prop) :=
  ∀ S : Finset (Fin s), S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, ¬edge i j

private theorem cycle (edge : Fin s → Fin s → Prop) (h : ¬sourceOrder edge) :
    ∃ S : Finset (Fin s), S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, edge i j ∧
      ∀ k ∈ S, k ≠ j → ¬edge i k := by
  classical
  let bad (S : Finset (Fin s)) := S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, edge i j
  let T := univ.filter bad
  have ht : T.Nonempty := by
    unfold sourceOrder at h
    push Not at h
    obtain ⟨S,hs,hb⟩ := h
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,hs,hb⟩⟩
  obtain ⟨S,hS,hl⟩ := exists_min_image T card ht
  obtain ⟨hs,hb⟩ := (mem_filter.mp hS).2
  have pick (j : S) : ∃ i : S, edge i j ∧ ∀ k ∈ S, k ≠ j.val → ¬edge i k := by
    have hm : ¬bad (S.erase j) := fun hh =>
      (card_lt_card (erase_ssubset j.property)).not_ge (hl _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    by_cases he : (S.erase j).Nonempty
    · have : ¬∀ i ∈ S.erase j, ∃ k ∈ S.erase j, edge i k := fun hh => hm ⟨he,hh⟩
      push Not at this
      obtain ⟨i,hi,h⟩ := this
      have his := (mem_erase.mp hi).2
      obtain ⟨k,hk,he'⟩ := hb i his
      have eq : k = j := by_contra fun hn => h _ (mem_erase.mpr ⟨hn,hk⟩) he'
      subst k
      exact ⟨⟨i,his⟩,he',fun k hk hn => h k (mem_erase.mpr ⟨hn,hk⟩)⟩
    obtain ⟨k,hk,hed⟩ := hb j j.property
    have eq : k = j := by_contra fun hn => he ⟨k,mem_erase.mpr ⟨hn,hk⟩⟩
    subst k
    exact ⟨j,hed,fun k hk hn => (he ⟨k,mem_erase.mpr ⟨hn,hk⟩⟩).elim⟩
  choose f hf hg using pick
  have hin : Function.Injective f := by
    intro a b e
    by_contra hn
    exact hg a b b.property (fun h => hn (Subtype.ext h.symm)) (e.symm ▸ hf b)
  refine ⟨S,hs,fun i hi => ?_⟩
  obtain ⟨j,he⟩ := Finite.surjective_of_injective hin ⟨i,hi⟩
  have a := hf j
  have b := hg j
  rw [he] at a b
  exact ⟨j,j.property,a,b⟩

theorem acyclic_inverse {u : Network n s} {W : Space (Cube n)} {F : Equiv.Perm (Cube n)}
    (ht : traceOK u W) (hy : outputs F ≤ W) (hu : Function.Surjective (adjusted u))
    (hd : dim W = dim (outputs F) + s) :
    W = outputs F ⊔ lin (node u) ∧
    (∃ c : Fin s → Signal n →ₗ[B] B, (∀ j, outputs F ≤ LinearMap.ker (c j)) ∧
      (∀ j i, c j (node u i) = if i = j then 1 else 0) ∧
      sourceOrder (fun i j => ∃ b, c j (u i b) ≠ 0)) ∧
    Cost (outputs F) W s := by
  classical
  have eq : W = outputs F ⊔ lin (node u) := by
    refine le_antisymm ?_ (sup_le hy ht.1)
    intro w hw
    by_contra hn
    obtain ⟨c,hc,hk⟩ := Submodule.exists_le_ker_of_notMem hn
    exact hc (collision_test ht hy hu c (le_trans le_sup_left hk)
      (fun i h => (h (hk (mem_sup_right (lin_mem _ i)))).elim) hw)
  obtain ⟨c,hc,he⟩ := pivots _ _ _ eq hd
  let edge := fun i j => ∃ b, c j (u i b) ≠ 0
  have ac : sourceOrder edge := by
    by_contra hn
    obtain ⟨S,hs,hh⟩ := cycle edge hn
    let d := ∑ j ∈ S, c j
    have hd' (i) : d (node u i) = if i ∈ S then 1 else 0 := by
      simp [d,LinearMap.sum_apply,he]
    have hk : outputs F ≤ LinearMap.ker d := by
      intro w hw
      change d w = 0
      exact (LinearMap.sum_apply ..).trans (sum_eq_zero fun j _ => hc j hw)
    have hw := collision_test ht hy hu d hk (by
      intro i hi
      have his : i ∈ S := by simpa [hd'] using hi
      obtain ⟨j,hj,⟨b,hb⟩,hj'⟩ := hh i his
      refine ⟨b,?_⟩
      rw [show d = _ from rfl,LinearMap.sum_apply,sum_eq_single_of_mem j hj]
      · exact hb
      intro k hks hkj
      exact of_not_not fun h => hj' k hks hkj ⟨b,h⟩)
    obtain ⟨i,hi⟩ := hs
    have hz : d (node u i) = 0 := hw (ht.1 (lin_mem _ i))
    simp [hd',hi] at hz
  refine ⟨eq,⟨c,hc,he,ac⟩,?_⟩
  have step (S : Finset (Fin s)) (P : Space (Cube n)) (j : ℕ)
      (hp : Program (outputs F) j P) (done : ∀ i ∉ S, node u i ∈ P) :
      Cost (outputs F) W (j+S.card) := by
    induction S using Finset.strongInductionOn generalizing P j with
    | _ S ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨i,hi,hn⟩ := ac S hs
        have ready (b) : u i b ∈ P := by
          have hw := ht.2.1 i b
          rw [eq] at hw
          obtain ⟨y,hy',v,hv,ev⟩ := mem_sup.mp hw
          obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hv
          rw [← ev]
          apply add_mem (hp.le hy')
          apply sum_mem
          intro k _
          by_cases hk : k ∈ S
          · have hz : c k (u i b) = 0 := of_not_not fun h => hn k hk ⟨b,h⟩
            have hky : c k y = 0 := hc k hy'
            rw [← ev,map_add,hky,map_sum] at hz
            have : a k = 0 := by simpa [map_smul,he] using hz
            simp [this]
          exact smul_mem _ _ (done _ hk)
        have h := ih (S.erase i) (erase_ssubset hi) _ _ (hp.gate (ready 0) (ready 1)) (by
          intro k hk
          by_cases h : k = i
          · subst k; exact new_mem _ _
          exact mem_sup_left (done _ (fun h' => hk (mem_erase.mpr ⟨h,h'⟩))))
        rwa [show j + 1 + (S.erase i).card = j + S.card by
          have := card_erase_add_one hi; omega] at h
      rw [not_nonempty_iff_eq_empty.mp hs,card_empty,add_zero,eq]
      refine ⟨P,hp,sup_le hp.le (span_le.mpr ?_)⟩
      rintro _ ⟨i,rfl⟩
      exact done i fun h => hs ⟨i,h⟩
  simpa using step univ _ _ .start (by simp)

end RhoFloor.Track90
