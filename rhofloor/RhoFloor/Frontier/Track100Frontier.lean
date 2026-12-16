module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open SimpleGraph Finset

theorem pinning_counts (a k b : ℕ) :
    Fintype.card (Cube a × Cube k) = 2^(a+k) ∧
    Fintype.card (Cube k × Cube b) = 2^(k+b) := by
  simp [Cube,Word,B,ZMod.card,pow_add]

theorem free_hole {a k m : ℕ} (F : Cube a × Cube k → Cube m) (enough : a+k < m) :
    ∃ y, ∀ x, F x ≠ y := by
  by_contra! h
  have le := Fintype.card_le_of_surjective F h
  rw [(pinning_counts _ _ 0).1] at le
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) enough).not_ge
    (by simpa [Cube,Word,B,ZMod.card] using le)

theorem exact_pins {n k m : ℕ} (F : Cube n → Cube k → Cube m)
    (trace : Cube n → Cube k) (stretch : n < m) :
    ∃ y, ∀ x z, z = trace x → F x z ≠ y := by
  by_contra! h
  have onto : Function.Surjective (fun x => F x (trace x)) := by
    intro y
    obtain ⟨x,z,rfl,e⟩ := h y
    exact ⟨x,e⟩
  have le := Fintype.card_le_of_surjective _ onto
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) stretch).not_ge
    (by simpa [Cube,Word,B,ZMod.card] using le)

theorem one_pin_onto (n : ℕ) :
    Function.Surjective (fun x : Cube n × B => (Fin.cons x.2 x.1 : Cube (n+1))) := by
  intro y
  exact ⟨(fun i => y i.succ,y 0),by ext i; cases i using Fin.cases <;> simp⟩

/-- Use the equivalent Turán bound on the complement to avoid random orders. -/
theorem caro_wei (n m k q : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (edges : 2*G.edgeFinset.card ≤ (m+k)*q*(q-1)) :
    ∃ S : Finset (Fin n), G.IsIndepSet S ∧
      let den := n+(m+k)*q*(q-1)
      (n^2+den-1)/den ≤ S.card := by
  classical
  let r := G.indepNum
  have free : Gᶜ.CliqueFree (r+1) := by
    intro t ht
    have le := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq,cliqueNum_compl] at le
    exact (Nat.not_succ_le_self _) le
  have pos : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_add,cliqueFree_one] at free
    exact free.false ⟨0,hn⟩
  have tur := free.card_edgeFinset_le
  rw [Fintype.card_fin] at tur
  have bound := (Nat.mul_le_mul_left (2*r) tur).trans mul_turanNumber_le
  have all : (G.edgeFinset ∪ Gᶜ.edgeFinset).card = n.choose 2 := by
    rw [← edgeFinset_sup]
    have eq : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      apply le_antisymm (edgeFinset_mono le_top) (edgeFinset_mono (by simp))
    rw [eq,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have wide := (le_of_eq all.symm).trans (card_union_le ..)
  have triangle : n.choose 2 * 2 + n = n^2 := by
    cases n with
    | zero => decide
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq n 1,Nat.choose_one_right]; ring
  have eq : (r-1)*n^2+n^2 = r*n^2 := by rw [← Nat.succ_mul, show (r-1).succ = r by omega]
  have sz : n^2 ≤ r*(n+(m+k)*q*(q-1)) := by
    nlinarith [Nat.mul_le_mul_left (2*r) wide,Nat.mul_le_mul_left r edges,
      congrArg (r*·) triangle]
  obtain ⟨S,a,hS⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨S,a,?_⟩
  dsimp
  rw [hS,Nat.div_le_iff_le_mul_add_pred (by omega)]
  rw [mul_comm _ G.indepNum]
  unfold r at sz
  omega

/-- Each entry is true for a codimension-two exceptional fiber and false
for an affine one. Both operations consume one target dimension. -/
theorem adaptive_slack (a k m : ℕ) (steps : List Bool)
    (legal : steps.length + steps.count true ≤ a+k) (masks : steps.length ≤ m) :
    let j := steps.length
    let e := steps.count true
    let d := a+k-j-e
    let p := m-j
    (d+j+e = a+k) ∧ (p : ℤ)-d = (m : ℤ)-a-k+e ∧
      (m = a+1 → k ≤ e → d < p) := by
  dsimp; omega

theorem exceptional_pair (a b c : B) :
    ∃! pair : B × B, pair.1*pair.2+a*pair.1+b*pair.2+c = 1+a*b+c := by
  have alg (x y : B) : x*y+a*x+b*y+c = 1+a*b+c ↔ x = 1+b ∧ y = 1+a := by
    revert x y a b c; decide
  simp only [alg]
  exact ⟨(1+b,1+a),⟨rfl,rfl⟩,fun _ h => Prod.ext h.1 h.2⟩

theorem projection_full {r d : ℕ} (rows : Cube r →ₗ[B] Cube d)
    (dual : ∀ t : Cube d →ₗ[B] B, t ≠ 0 → ∃ x, t (rows x) ≠ 0) :
    Function.Surjective rows := by
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨t,nz,kill⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨x,hx⟩ := dual t nz
  exact hx (kill ⟨x,rfl⟩)

theorem frontier_examples :
    (∀ t : Cube 3 →ₗ[B] B, t ≠ 0 → ∃ x, t (LinearMap.id (R := B) x) ≠ 0) ∧
    let steps := [true,true,false]
    steps.length + steps.count true ≤ 3+2 ∧ steps.length ≤ 4 ∧
    (2 : ℕ) ≤ steps.count true ∧ 2+1 < (4 : ℕ) := by
  refine ⟨fun t h => ?_,by decide⟩
  by_contra! hz
  exact h (LinearMap.ext hz)

end RhoFloor.Track100
