module
public import RhoFloor.Frontier.Track101Certificate

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

def packLabel {E : Type} (B : ℕ) (v : E → ℕ) :=
  ((fun e => v e / B),fun e => v e % B)

def recover {E : Type} (B : ℕ) (z r : E → ℕ) (e : E) := B*z e + r e

theorem unpack_label {E : Type} (B : ℕ) (v : E → ℕ) :
    recover B (packLabel B v).1 (packLabel B v).2 = v :=
  funext fun _ => Nat.div_add_mod _ _

theorem binary_field {B : ℕ} (hb : 0 < B) (v : ℕ) :
    v % B < B ∧ B ≤ 2^B := ⟨Nat.mod_lt _ hb,(Nat.lt_two_pow_self).le⟩

theorem unique_residue {E : Type} (B : ℕ) (z r : E → ℕ) (h : ∀ i, r i < B) :
    packLabel B (recover B z r) = (z,r) := by
  have q (i) : recover B z r i / B = z i := by
    apply Nat.div_eq_of_lt_le <;> unfold recover <;> nlinarith [h i]
  exact Prod.ext (funext q) (funext fun i => by
    change recover B z r i % B = r i
    rw [Nat.mod_eq_sub_mul_div,q]; unfold recover; omega)

theorem connected_tags {E R : Type} (touch : E → E → Prop) (root : E)
    (connected : ∀ e, Relation.ReflTransGen touch root e)
    (tag : E → R) (check : ∀ i j, touch i j → tag i = tag j) :
    ∃! r, ∀ i, tag i = r := by
  refine ⟨tag root,fun i => ?_,fun r hr => (hr root).symm⟩
  induction connected i with
  | refl => rfl
  | tail _ edge ih => exact (check _ _ edge).symm.trans ih

-- The public cells may strictly include the image. Every fine summand
-- can itself be an entire contraction with open legs and varying widths.
theorem coarse_identity {E X : Type} [Fintype E] [DecidableEq E]
    {B : ℕ} (hb : 0 < B) (fine cells : Finset (E → ℕ))
    (cover : ∀ v ∈ fine, (packLabel B v).1 ∈ cells)
    (value : (E → ℕ) → X → ZMod 2) (x : X) :
    (∑ z ∈ cells, ∑ r : E → Fin B,
      if recover B z (fun i => r i) ∈ fine then value (recover B z (fun i => r i)) x else 0) =
      ∑ v ∈ fine, value v x := by
  classical
  let code (v : E → ℕ) : E → Fin B := fun i => ⟨v i % B,Nat.mod_lt _ hb⟩
  have ok (v) : recover B (packLabel B v).1 (fun i => (code v i).val) = v := unpack_label B v
  have inj (z : E → ℕ) (r : E → Fin B) :
      packLabel B (recover B z (fun i => (r i).val)) = (z,fun i => (r i).val) :=
    unique_residue _ _ _ fun i => (r i).isLt
  let dec (a : (E → ℕ) × (E → Fin B)) := recover B a.1 (fun i => (a.2 i).val)
  rw [← sum_product']
  change (∑ a ∈ cells ×ˢ univ, if dec a ∈ fine then value (dec a) x else 0) = _
  rw [← sum_filter]
  apply sum_bij (fun a _ => dec a)
  · exact fun _ h => (mem_filter.mp h).2
  · rintro ⟨z,r⟩ _ ⟨w,s⟩ _ h
    have e := congrArg (packLabel B) h
    change packLabel B (recover B z _) = packLabel B (recover B w _) at e
    rw [inj,inj,Prod.mk.injEq] at e
    exact Prod.ext e.1 (funext fun i => Fin.ext (congrFun e.2 i))
  · intro v hv
    exact ⟨((packLabel B v).1,code v),mem_filter.mpr
      ⟨mem_product.mpr ⟨cover v hv,mem_univ _⟩,show recover B _ _ ∈ fine from (ok v).symm ▸ hv⟩,ok v⟩
  · intros; rfl

def padded (B a v s : ℕ) := B*(v/B+1+(s+B-1)/B+a)

theorem padded_width {B : ℕ} (hb : 0 < B) (a v s : ℕ) :
    B ∣ padded B a v s ∧ v+s+a*B ≤ padded B a v s ∧ padded B a v s ≤ v+s+(a+2)*B := by
  have p := Nat.div_add_mod v B
  have q := Nat.div_add_mod (s+B-1) B
  have f := Nat.mod_lt v hb
  have g := Nat.mod_lt (s+B-1) hb
  refine ⟨dvd_mul_right _ _,?_⟩
  unfold padded
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,mul_comm B a]
  omega

theorem cell_energy {E : Type} [Fintype E] (w c q : E → ℝ)
    {ε A B H₁ H₂ D : ℝ} (he : 0 < ε) (hd : 0 ≤ D)
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 ≤ w i)
    (pad : ∀ i, w i ≤ c i + A*B)
    (fine : (∑ i, c i^2/q i) ≤ H₁*D) (slack : (1+ε)*H₁ ≤ H₂) :
    ∑ i, w i^2/q i ≤ H₂*D + (1+1/ε)*A^2*B^2*∑ i, 1/q i := by
  have localCost (i) : w i^2/q i ≤ (1+ε)*(c i^2/q i)+(1+1/ε)*A^2*B^2*(1/q i) := by
    have e := pow_le_pow_left₀ (hw i) (pad i) 2
    have p := hq i
    field_simp
    linarith only [mul_le_mul_of_nonneg_left e he.le,sq_nonneg (ε*c i - A*B)]
  apply (sum_le_sum (s := univ) fun i _ => localCost i).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add_left ((mul_le_mul_of_nonneg_left fine (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right slack hd)) _

theorem unit_split {h r : ℝ} (hh : 0 < h) (a B : ℝ) :
    (h-r)*(B*a)^2 + r*(B*(a+1))^2 ≤ (B*(h*a+r))^2/h + B^2*h/4 := by
  field_simp
  nlinarith only [sq_nonneg (B*(h-2*r))]

theorem rounding_layer {I : Type} [Fintype I] (err : I → ℝ) {C P B : ℝ}
    (hc : 0 ≤ C) (hp : 0 ≤ P)
    (many : Fintype.card I ≤ C*P) (each : ∀ i, err i ≤ C*P*B^2) :
    ∑ i, err i ≤ C^2*B^2*P^2 := by
  apply (sum_le_card_nsmul univ err _ (fun i _ => each i)).trans
  rw [card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right many (by positivity)).trans_eq (by ring)

theorem checked_cells {E I H X Code : Type} [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] [Fintype H] [Fintype X] [Fintype Code]
    {P : I → Type} [∀ i, Fintype (P i)] {B : ℕ} (hb : 0 < B)
    (fine cells : Finset (E → ℕ)) (cover : ∀ v ∈ fine, (packLabel B v).1 ∈ cells)
    (split : X ≃ H × ((i : I) → P i)) (heavy : (E → ℕ) → H → ZMod 2)
    (light : (E → ℕ) → (i : I) → H → P i → ZMod 2)
    (limit : ℕ) (charges rows : H → List ℕ) (stream : H → List (List Bool))
    (decode : Code → Track101.Record) (inj : Function.Injective decode)
    (fits : ∀ h c, Track101.Valid limit (charges h) (stream h) (rows h) c → c ∈ Set.range decode)
    [∀ h, DecidablePred (fun a => Track101.Valid limit (charges h) (stream h) (rows h) (decode a))] :
    let eval := fun v (_ : Unit) => ∑ h, ∑ a,
      if Track101.Valid limit (charges h) (stream h) (rows h) (decode a)
      then heavy v h * ∏ i, ∑ p, light v i h p else 0
    (∑ z ∈ cells, ∑ r : E → Fin B, if recover B z (fun i => r i) ∈ fine
      then eval (recover B z (fun i => r i)) () else 0) =
    ∑ v ∈ fine, ∑ x, heavy v (split x).1 * ∏ i, light v i (split x).1 ((split x).2 i) := by
  intro eval
  rw [coarse_identity hb fine cells cover eval ()]
  exact sum_congr rfl fun v _ => Track101.checked_contraction split (heavy v) (light v)
    limit charges rows stream decode inj fits

theorem coarse_model :
    let fine : Finset (Bool → ℕ) := {fun _ => 2,fun b => if b then 3 else 2}
    let cells : Finset (Bool → ℕ) := {fun _ => 1,fun _ => 2}
    let value := fun v : Bool → ℕ => fun b => (v b : ZMod 2)
    (∀ v ∈ fine, (packLabel 2 v).1 ∈ cells) ∧
    (∑ z ∈ cells, ∑ r : Bool → Fin 2, if recover 2 z (fun i => r i) ∈ fine
      then value (recover 2 z (fun i => r i)) true else 0) = 1 := by
  intro fine cells value
  have h : ∀ v ∈ fine, (packLabel 2 v).1 ∈ cells := by
    simp only [fine,cells,mem_insert,mem_singleton]
    rintro _ (rfl|rfl)
    · exact Or.inl (funext fun _ => by norm_num [packLabel])
    · exact Or.inl (funext fun b => by cases b <;> rfl)
  refine ⟨h,?_⟩
  rw [coarse_identity (by decide : 0 < 2) fine cells h value true]
  have ne : (fun _ : Bool => 2 : Bool → ℕ) ≠ (fun b => if b then 3 else 2) :=
    fun e => by have := congrFun e true; norm_num at this
  norm_num [fine,value,ne]
  decide

end RhoFloor.Track103
