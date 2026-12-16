module
public import RhoFloor.Frontier.Track111History

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

def weight {I : Type} [Fintype I] (x : I → Bool) :=
  Fintype.card {i // x i = true}

theorem same_weight_shuffle {I : Type} [Fintype I] (x y : I → Bool) (h : weight x = weight y) :
    ∃ σ : Equiv.Perm I, ∀ i, y (σ i) = x i := by
  let sx := Equiv.sumCompl (fun i => x i = true)
  let sy := Equiv.sumCompl (fun i => y i = true)
  have c := (Fintype.card_congr sx).trans (Fintype.card_congr sy).symm
  rw [Fintype.card_sum,Fintype.card_sum] at c
  unfold weight at h
  let e := Fintype.equivOfCardEq h
  let g := Fintype.equivOfCardEq (Nat.add_left_cancel (h ▸ c))
  let σ := sx.symm.trans ((Equiv.sumCongr e g).trans sy)
  refine ⟨σ,?_⟩
  intro i
  obtain ⟨a,rfl⟩ := sx.surjective i
  simp only [σ,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases a with
  | inl a => exact (e a).property.trans a.property.symm
  | inr a =>
    exact (Bool.eq_false_iff.mpr (g a).property).trans (Bool.eq_false_iff.mpr a.property).symm

theorem conditional_rank {X B : Type} [Fintype B] [DecidableEq B]
    (fiber : Finset X) (block : X → B) (ahead : Finset B) (b : B)
    (ordered : ∀ j ∈ ahead, (fiber.filter fun x => block x = b).card ≤
      (fiber.filter fun x => block x = j).card)
    (big : 2^48 ≤ ahead.card) :
    2^48 * (fiber.filter fun x => block x = b).card ≤ fiber.card := by
  have a := rank_loss ahead (fun j => (fiber.filter fun x => block x = j).card) b ordered big
  apply a.trans
  apply (sum_le_sum_of_subset (subset_univ ahead)).trans
  have e := sum_fiberwise fiber block (fun _ => (1:ℕ))
  simpa using e.le

theorem mass_telescope (T : ℕ) (mass exc : ℕ → ℕ)
    (init : mass 0 ≤ 2^(32*T)) (last : 0 < mass T)
    (step : ∀ i < T, mass (i+1)*2^(48*exc i) ≤ mass i) :
    3*(∑ i ∈ range T, exc i) ≤ 2*T := by
  apply history_budget T mass (fun i => ∑ j ∈ range i, exc j) init (by simp) last
  intro i hi
  rw [sum_range_succ,mul_add,pow_add,mul_comm _ (2^(48*exc i)),← mul_assoc]
  exact Nat.mul_le_mul_right _ (step i hi)

theorem code_bucket {T : ℕ} (e : Finset (Fin T)) (A : Fin T → Finset (Fin 64 → Bool))
    (ordinary : ∀ i ∉ e, (A i).card ≤ 65*2^48) :
    Fintype.card ((i : Fin T) → ↥(A i)) ≤ (2^64)^e.card * (2^55)^(T-e.card) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  rw [← prod_mul_prod_compl e]
  apply Nat.mul_le_mul
  · have z := prod_le_prod (s := e) fun i _ => card_le_univ (A i)
    simpa [Fintype.card_fun] using z
  have z := prod_le_prod (s := eᶜ) fun i hi =>
    (ordinary i (mem_compl.mp hi)).trans (rank_states T).1.le
  simpa [card_compl] using z

theorem small_history_machine {T : ℕ} (lang : Finset (Fin T → Fin 64 → Bool))
    (ordinary : Finset (Fin 64 → Bool)) (few : ordinary.card ≤ 65*2^48)
    (decode : ∀ x ∈ lang, ∃ e : Finset (Fin T), 3*e.card ≤ 2*T ∧
      ∀ i ∉ e, x i ∈ ordinary) :
    lang.card ≤ 2^(62*T) ∧ 32*(64*T-62*T) = 64*T := by
  classical
  let A := fun (e : Finset (Fin T)) i => if i ∈ e then univ else ordinary
  let bucket := fun e => univ.filter fun x : Fin T → Fin 64 → Bool => ∀ i, x i ∈ A e i
  apply history_language lang bucket
  · intro x hx
    obtain ⟨e,he,h⟩ := decode x hx
    refine ⟨e,he,mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩⟩
    by_cases hi : i ∈ e
    · simp [A,hi]
    simpa [A,hi] using h i hi
  intro e
  let f := fun (x : ↥(bucket e)) (i : Fin T) =>
    (⟨x.val i,(mem_filter.mp x.property).2 i⟩ : ↥(A e i))
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  rw [← Fintype.card_coe]
  exact (Fintype.card_le_of_injective f inj).trans
    (code_bucket e (A e) fun i hi => by simpa [A,hi] using few)

end RhoFloor.Track111
