module

public import RhoFloor.Frontier.Track87Weight

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Equiv
open scoped Classical
variable {n k j : ℕ}

theorem ones_injective {X : Type} [Fintype X] : Function.Injective (@ones X _) := by
  intro f g he
  funext x
  have h : x ∈ ones f ↔ x ∈ ones g := by rw [he]
  simp [ones] at h
  exact (show ∀ a b : B, (a = 1 ↔ b = 1) → a = b by decide) _ _ h

theorem orbit_bound (g : Word (Cube n)) (bad : Word (Cube n) → Prop) :
    let Z := univ.filter fun F : Perm (Cube n) => bad (g ∘ F)
    let D := univ.filter fun f => bad f ∧ (ones f).card = (ones g).card
    Z.card * (2^n).choose (ones g).card ≤ D.card * Fintype.card (Perm (Cube n)) := by
  let Z := univ.filter fun F : Perm (Cube n) => bad (g ∘ F)
  let D := univ.filter fun f => bad f ∧ (ones f).card = (ones g).card
  let L := univ.powersetCard (α := Cube n) (ones g).card
  have aux (a : L) : ∃ e : Perm (Cube n), ones (g ∘ e) = a.val := by
    obtain ⟨e,he⟩ := Perm.exists_map_finset_eq (ones g) a.val (mem_powersetCard.mp a.property).2.symm
    exact ⟨e.symm,(ones_comp _ _).trans he⟩
  choose e he using aux
  have cov (F : Z) : g ∘ F.val ∈ D := mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp F.property).2,by rw [ones_comp,card_map]⟩
  let enc (x : Z × L) : D × Perm (Cube n) := (⟨_,cov x.1⟩,(e x.2)⁻¹ * x.1.val)
  have inj : Function.Injective enc := by
    rintro ⟨F,a⟩ ⟨G,b⟩ h
    have hp : (e a)⁻¹ * F.val = (e b)⁻¹ * G.val := congrArg Prod.snd h
    have hq (x) : g (F.val x) = g (G.val x) := congrArg (fun q => q.1.val x) h
    have eq : g ∘ e a = g ∘ e b := by
      funext x
      obtain ⟨x,rfl⟩ := ((e a)⁻¹ * F.val).surjective x
      change g (e a _) = g (e b _)
      conv_rhs => rw [hp]
      simpa using hq x
    have : a = b := Subtype.ext ((he a).symm.trans ((congrArg ones eq).trans (he b)))
    subst b
    exact Prod.ext (Subtype.ext (mul_left_cancel hp)) rfl
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
  unfold L at h
  rw [card_powersetCard,card_univ,Track67.cube_card] at h
  exact h

theorem avoid (bad : Word (Cube n) → Prop)
    (h : ∀ g ∈ pool n k, 2^bits n 1 k *
      (univ.filter fun f => bad f ∧ (ones f).card = (ones g).card).card <
        (2^n).choose (ones g).card) :
    ∃ F : Perm (Cube n), ∀ f, Cheap (aff (coords F)) k f → bad f → f ∈ (1 : Space (Cube n)) := by
  let Z (g : Word (Cube n)) := univ.filter fun F : Perm (Cube n) => bad (g ∘ F)
  have hh : ((pool n k).biUnion Z).card < (univ : Finset (Perm (Cube n))).card := by
    rw [card_univ]
    by_cases he : pool n k = ∅
    · simpa [he] using (Fintype.card_pos (α := Perm (Cube n)))
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^bits n 1 k))
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt
    rw [mul_sum]
    have hl : ∀ g ∈ pool n k, 2^bits n 1 k * (Z g).card < Fintype.card (Perm (Cube n)) := by
      intro g hg
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((2^n).choose (ones g).card))
      rw [mul_assoc,mul_comm (Fintype.card _)]
      apply (Nat.mul_le_mul_left _ (orbit_bound g bad)).trans_lt
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (h _ hg) Fintype.card_pos
    apply (sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr he) hl).trans_le
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (pool_count n k)
  obtain ⟨F,hF⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨F,fun f hy hb => ?_⟩
  by_contra hn
  obtain ⟨g,hg,rfl⟩ := output_pull F hy hn
  exact hF.2 (mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_univ _,hb⟩⟩)

private theorem choose_window {a b m : ℕ} (ha : a ≤ b) (hb : a+b ≤ m) :
    m.choose a ≤ m.choose b := by
  have step (i : ℕ) (hi : a ≤ i) (hj : i ≤ m/2) : m.choose a ≤ m.choose i := by
    induction hi with
    | refl => exact le_rfl
    | step hi ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : b ≤ m/2
  · exact step b ha h
  rw [← Nat.choose_symm (by omega : b ≤ m)]
  exact step _ (by omega) (by omega)

theorem phase_lower (hk : k+1 ≤ n)
    (h : 2^(bits n 1 k + bits n 1 j) < (2^n).choose (2^(n-(k+1)))) :
    ∃ F : Perm (Cube n), Separated F j k ∧ n+j+k ≤ Tclean F := by
  have step (g) (hg : g ∈ pool n k) := pool_weight hk hg
  obtain ⟨F,hF⟩ := avoid (k := k) (n := n) (Cheap (inputs n) j) (by
    intro g hg
    rw [pow_add] at h
    exact (Nat.mul_le_mul_left _ ((card_le_card
      (fun _ hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1⟩)).trans
      (cheap_count n j))).trans_lt (h.trans_le (choose_window (step g hg).1 (step g hg).2)))
  have hs : Separated F j k := fun f hx hy => hF f hy hx
  obtain ⟨C,hc,ht⟩ := Tclean_spec F
  exact ⟨F,hs,((two_end (by omega) hs C hc).2.trans ht.le)⟩

theorem balanced_lower (hn : 1 ≤ n) (h : n+1+bits n 1 j + n+1 ≤ 2^n) :
    ∃ F : Perm (Cube n), Separated F j 0 ∧ n+j ≤ Tclean F := by
  apply phase_lower (k := 0) hn
  have eq : 2^(n-(0+1)) = 2^n/2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ]
  rw [eq,show bits n 1 0 = n+1 by simp [bits]]
  have hh : 2^(2^n) ≤ (2^n+1)*(2^n).choose (2^n/2) := by
    rw [← Nat.sum_range_choose]
    exact (sum_le_sum fun i _ => Nat.choose_le_middle i (2^n)).trans
      (by simp [smul_eq_mul])
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^n+1))
  apply lt_of_lt_of_le _ hh
  have ht : 2^n+1 < 2^(n+1) := by
    rw [pow_succ]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hn; omega
  apply (Nat.mul_lt_mul_of_pos_right ht (by positivity)).trans_le
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem separated_endpoints :
    (∃ F : Perm (Cube 9), Separated F 14 0 ∧ 23 ≤ Tclean F ∧ 3*9-6 < 23) ∧
    (∃ F : Perm (Cube 16), Separated F 239 0 ∧ 255 ≤ Tclean F) := by
  obtain ⟨F,hf,ht⟩ := balanced_lower (n := 9) (j := 14) (by decide) (by decide)
  exact ⟨⟨F,hf,ht,by decide⟩,balanced_lower (n := 16) (j := 239) (by decide) (by decide)⟩

end RhoFloor.Track87
