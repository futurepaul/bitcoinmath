module
public import RhoFloor.Frontier.Track107Hash
public import RhoFloor.Frontier.Track107Forest

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {F K I J : Type} [Field F] [Fintype F] [AddCommGroup K] [Fintype K]
    [Fintype I] [Fintype J]

-- Each incidence in an alternating ordered trail (or a family of disjoint
-- closed trails) is used in at most one match. Coincident values are allowed.
theorem endpoint_matches {n : ℕ} (π : F →+ K) (onto : Function.Surjective π)
    (x : I ↪ F) (size : Fintype.card I ≤ n) (pairs : J × Bool ↪ I × Bool) :
    let value := fun (p : Bool → Fin n → F) (a : I × Bool) => hashed π (p a.2) (x a.1)
    (Fintype.card K)^Fintype.card J *
      #{p | ∀ j, value p (pairs (j,false)) = value p (pairs (j,true))} =
      Fintype.card (Bool → Fin n → F) := by
  intro value
  let diff (p : Bool → Fin n → F) (j : J) := value p (pairs (j,false)) - value p (pairs (j,true))
  have surj : Function.Surjective diff := by
    intro y
    let target (j : J × Bool) := if j.2 then (0:K) else y j.1
    let label := Function.extend pairs target (fun _ => 0)
    choose p hp using fun b => interpolation π onto x x.injective size (fun i => label (i,b))
    have ok (j : J × Bool) : value p (pairs j) = target j :=
      (congrFun (hp (pairs j).2) (pairs j).1).trans (pairs.injective.extend_apply _ _ _)
    exact ⟨p,funext fun j => by unfold diff; rw [ok,ok]; simp [target]⟩
  have h := uniform_fiber diff (by intros; funext; simp [diff,value,hashed]; abel) surj 0
  simpa only [Fintype.card_fun,funext_iff,diff,Pi.zero_apply,sub_eq_zero] using h

variable {Z : Type} [Fintype Z]

theorem trail_union [DecidableEq Z] (l q k : ℕ) (pos : 0 < l)
    (hit : Bool × (Fin l → Fin q) → Finset Z)
    (matchCount : ∀ a, k^(l-1)*#(hit a) ≤ Fintype.card Z) :
    k^l * #(univ.biUnion hit) ≤ 2*k*q^l * Fintype.card Z := by
  rw [show k^l = k*k^(l-1) by rw [← pow_succ',Nat.sub_add_cancel pos],mul_assoc]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)).trans
  rw [mul_sum]
  apply (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ (fun a _ => matchCount a))).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem cycle_geometric : HasSum (fun i : ℕ => 2*((1:ℝ)/4)^(i+2)) (1/6) := by
  have h := (hasSum_nat_add_iff' 2).mpr
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  convert h.mul_left 2 using 1
  norm_num [sum_range_succ]

theorem cycle_product (l : ℕ) (weight : I → ℝ) (pos : ∀ i, 0 ≤ weight i)
    (small : ∑ i, weight i ≤ 1/6) :
    (∑ shape : Fin l → I, ∏ i, weight (shape i)) ≤ (1/6:ℝ)^l := by
  have h : (∑ shape : Fin l → I, ∏ i, weight (shape i)) = (∑ i, weight i)^l := by
    simpa using (Fintype.prod_sum (fun (_ : Fin l) (i : I) => weight i)).symm
  rw [h]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => pos i) small _

theorem trail_and_cycles (k l m : ℕ) (pos : 1 ≤ k) (room : 8*k*m ≤ 2^l) :
    (m:ℝ)*(2*k*(1/4:ℝ)^l+(1/6:ℝ)^l) < 1 := by
  have h : (8:ℝ)*k*m ≤ 2^l := by exact_mod_cast room
  have e : (1/6:ℝ)^l ≤ (1/2:ℝ)^l := by gcongr; norm_num
  have d : (1/4:ℝ)^l ≤ (1/2:ℝ)^l := by gcongr; norm_num
  have u : (1:ℝ) ≤ k := by exact_mod_cast pos
  calc
    _ ≤ (m:ℝ)*(2*k*(1/2:ℝ)^l+(1/2:ℝ)^l) := by gcongr
    _ = (2*k*m + (m:ℝ))/2^l := by rw [one_div,inv_pow,div_eq_mul_inv]; ring
    _ < 1 := by
      rw [div_lt_iff₀ (by positivity),one_mul]
      rcases Nat.eq_zero_or_pos m with rfl|hm
      · simp
      have hm' : (0:ℝ) < m := by positivity
      nlinarith

-- The two local events need not be independent. The resulting seed is common
-- to every order and chunk.
theorem common_forest [Nonempty Z] {X V : Type} (l : ℕ)
    (h : Z → J → X → Bool → V) (E : Finset X)
    (trails packed : J → Finset Z)
    (rare : ∀ j, Fintype.card J * (#(trails j)+#(packed j)) < Fintype.card Z)
    (cycles : Z → J → Finset (Finset X))
    (short : ∀ j z, z ∉ trails j → ∀ C ∈ cycles z j, C.Nonempty ∧ #C < l)
    (extract : ∀ j z S, S ⊆ E → ¬forest (h z j) S → ∃ C ∈ cycles z j, C ⊆ S)
    (few : ∀ j z, (∀ C ∈ cycles z j, #C < l) → z ∉ packed j → ∀ P, packing (cycles z j) P → #P < l) :
    ∃ z, ∀ j, ∃ S ⊆ E, forest (h z j) S ∧ #E-l^2 ≤ #S := by
  obtain ⟨z,hz⟩ := avoid_rare (fun j => trails j ∪ packed j)
    (fun j => (Nat.mul_le_mul_left _ (card_union_le ..)).trans_lt (rare j))
  refine ⟨z,fun j => delete_cycles _ E l (cycles z j)
    (short j z fun e => hz j (mem_union_left _ e)) (extract j z)
    (few j z (fun C c => (short j z (fun e => hz j (mem_union_left _ e)) C c).2)
      fun e => hz j (mem_union_right _ e))⟩

theorem additive_cover {V : Type} [Fintype V] {q l H T W Δ : ℕ}
    (fit : l^2 ≤ q) (saving : Δ ≤ q*T)
    (h : Fin H → Fin T → Fin q → Bool → V)
    (labels : Fin H → Fin T → Endpoint W → Finset (Fin q → Bit))
    (rank : ∀ i j, ∃ S, forest (h i j) S ∧ q-l^2 ≤ #S)
    (cover : Covers (fun i j => edgeXor (h i j)) labels (2^(q*T-Δ))) :
    Δ ≤ T*(2*W+l^2+Nat.clog 2 (H*T)) := by
  apply additive_bound fit saving _ labels _ cover
  intro i j y
  obtain ⟨S,ok,b⟩ := rank i j
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) b)).trans ?_
  convert forest_flat _ S ok y using 3

-- Shape entries are cycle lengths minus two. For a fixed shape the starting
-- sides and all the ordered edge names cost at most the product below.
theorem packing_union [DecidableEq Z] (l q k : ℕ) (pos : 1 ≤ k) (small : 4*q ≤ k)
    (hit : (Fin l → Fin (l-2)) → Finset Z)
    (closed : ∀ s, (∏ i, k^((s i).val+2))*#(hit s) ≤
      (∏ i, 2*q^((s i).val+2))*Fintype.card Z) :
    (#(univ.biUnion hit) : ℝ) ≤ (1/6:ℝ)^l*Fintype.card Z := by
  let w (i : Fin (l-2)) := (2:ℝ)*(1/4:ℝ)^(i.val+2)
  have cap : ∑ i, w i ≤ 1/6 := by
    unfold w
    rw [← Finset.sum_range (f := fun i => (2:ℝ)*(1/4:ℝ)^(i+2))]
    exact (cycle_geometric.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      cycle_geometric.tsum_eq
  have bound := cycle_product l w (by intro i; unfold w; positivity) cap
  have one (s : Fin l → Fin (l-2)) : (#(hit s) : ℝ) ≤ (∏ i, w (s i))*Fintype.card Z := by
    have e : (∏ i, (k:ℝ)^((s i).val+2))*(#(hit s):ℝ) ≤
        (∏ i, (2:ℝ)*(q:ℝ)^((s i).val+2))*Fintype.card Z := by exact_mod_cast closed s
    have hp : 0 < (k:ℝ) := by exact_mod_cast pos
    apply le_of_mul_le_mul_left _ (show 0 < ∏ i, (k:ℝ)^((s i).val+2) by positivity)
    apply e.trans
    rw [← mul_assoc,← prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    unfold w
    rw [mul_left_comm,← mul_pow]
    have : (q:ℝ) ≤ k * (1 / 4 : ℝ) := by
      have h : (4:ℝ)*q ≤ k := by exact_mod_cast small
      linarith
    gcongr
  have b : (#(univ.biUnion hit) : ℝ) ≤ ∑ s, (#(hit s) : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := univ) (t := hit))
  apply (b.trans (sum_le_sum (fun s _ => one s))).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right bound (by positivity)

theorem additive_probability [Nonempty Z] (k l m q : ℕ) (pos : 1 ≤ k)
    (small : 4*q ≤ k) (room : 8*k*m ≤ 2^l) (trails packed : Finset Z)
    (long : k^l*#trails ≤ 2*k*q^l*Fintype.card Z)
    (cycles : (#packed:ℝ) ≤ (1/6:ℝ)^l*Fintype.card Z) :
    m*(#trails + #packed) < Fintype.card Z := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast pos
  have t : (#trails:ℝ) ≤ 2*k*(1/4:ℝ)^l*Fintype.card Z := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^l by positivity)
    have first : (k:ℝ)^l*#trails ≤ 2*k*(q:ℝ)^l*Fintype.card Z := by exact_mod_cast long
    apply first.trans
    rw [← mul_assoc,mul_left_comm ((k:ℝ)^l),← mul_pow]
    have : (q:ℝ) ≤ k * (1 / 4 : ℝ) := by
      have h : (4:ℝ)*q ≤ k := by exact_mod_cast small
      linarith
    gcongr
  have h := mul_lt_mul_of_pos_right (trail_and_cycles k l m pos room)
    (show 0 < (Fintype.card Z:ℝ) by exact_mod_cast Fintype.card_pos)
  rw [one_mul,mul_assoc,add_mul] at h
  exact_mod_cast (mul_le_mul_of_nonneg_left (add_le_add t cycles) (Nat.cast_nonneg (α := ℝ) m)).trans_lt h

end RhoFloor.Track107
