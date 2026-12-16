module
public import RhoFloor.Frontier.Track107Scale

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {Z J Y : Type} [Fintype Z] [Nonempty Z] [Fintype J]

theorem avoid_rare (event : J → Finset Z)
    (rare : ∀ j, Fintype.card J * #(event j) < Fintype.card Z) :
    ∃ z, ∀ j, z ∉ event j := by
  by_contra! bad
  have full : univ.biUnion event = univ := eq_univ_of_forall fun z => by
    obtain ⟨j,h⟩ := bad z
    exact mem_biUnion.mpr ⟨j,mem_univ _,h⟩
  have : Nonempty J := ⟨(bad (Classical.arbitrary Z)).choose⟩
  have sum := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => rare j)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at sum
  have e := card_biUnion_le (s := univ) (t := event)
  rw [full,card_univ] at e
  exact sum.not_ge (Nat.mul_le_mul_left _ e)

omit [Nonempty Z] [Fintype J] in
theorem label_mass (f : Z → Y) (A : Finset Y) (R : ℕ)
    (limit : ∀ y, R * #{z | f z = y} ≤ Fintype.card Z) :
    R * #{z | f z ∈ A} ≤ #A * Fintype.card Z := by
  let fiber := fun y => univ.filter (fun z => f z = y)
  have sub : ({z | f z ∈ A} : Finset Z) ⊆ A.biUnion fiber := by
    intro z hz
    exact mem_biUnion.mpr ⟨f z,(mem_filter.mp hz).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  exact (sum_le_card_nsmul A _ _ (fun y _ => limit y)).trans_eq (smul_eq_mul ..)

abbrev Endpoint (W : ℕ) := Fin (2^W) × Fin (2^W)

variable {H T W R : ℕ}

-- An accepting skeleton supplies a rectangle. The graph may be ambiguous.
def Covers (read : Fin H → Fin T → Z → Y)
    (labels : Fin H → Fin T → Endpoint W → Finset Y) (B : ℕ) :=
  ∀ z, ∃ i, ∃ p : Fin T → Endpoint W, (∀ j, read i j z ∈ labels i j (p j)) ∧ (∏ j, #(labels i j (p j))) ≤ B

theorem rectangle_bound (lang : Finset (Fin T → Y)) (S : Fin T → Finset Y)
    (splice : ∀ y, (∀ j, y j ∈ S j) → y ∈ lang) :
    (∏ j, #(S j)) ≤ #lang := by
  let f : (∀ j, ↥(S j)) → ↥lang := fun y => ⟨fun j => (y j).val,splice _ (fun j => (y j).property)⟩
  have inj : Function.Injective f := by
    intro x y e
    exact funext fun j => Subtype.ext (congrFun (congrArg Subtype.val e) j)
  have h := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_pi] using h

theorem boundary_union (read : Fin H → Fin T → Z → Y)
    (labels : Fin H → Fin T → Endpoint W → Finset Y) (B : ℕ)
    (cover : Covers read labels B)
    (flat : ∀ i j y, R * #{z | read i j z = y} ≤ Fintype.card Z) :
    R^T ≤ (H*T*2^(2*W))^T * B := by
  let Key := Fin H × Fin T × Endpoint W
  let N := H*T*2^(2*W)
  have keys : Fintype.card Key = N := by
    simp only [Key,Endpoint,N,Fintype.card_prod,Fintype.card_fin,two_mul,pow_add,mul_assoc]
  let event (k : Key) := if N * #(labels k.1 k.2.1 k.2.2) < R then
      univ.filter (fun z => read k.1 k.2.1 z ∈ labels k.1 k.2.1 k.2.2) else ∅
  have rare (k : Key) : Fintype.card Key * #(event k) < Fintype.card Z := by
    rw [keys]; unfold event; split
    · rename_i lt
      apply lt_of_mul_lt_mul_left' (a := R)
      rw [mul_left_comm]
      apply (Nat.mul_le_mul_left N (label_mass _ _ R (flat k.1 k.2.1))).trans_lt
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right lt Fintype.card_pos)
    simp [Fintype.card_pos]
  obtain ⟨z,hz⟩ := avoid_rare event rare
  obtain ⟨i,p,hit,size⟩ := cover z
  have high (j : Fin T) : R ≤ N * #(labels i j (p j)) := by
    by_contra! low
    exact hz (i,j,p j) (by simpa [event,low] using hit j)
  have e := prod_le_prod (s := univ) (fun j _ => high j)
  rw [prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at e
  exact e.trans (Nat.mul_le_mul_left _ size)

theorem fractional_escape {q loss : ℕ} (pos : 0 < T) (fit : 2*loss ≤ q)
    (read : Fin H → Fin T → Z → Y) (labels : Fin H → Fin T → Endpoint W → Finset Y)
    (flat : ∀ i j y, 2^(q-loss) * #{z | read i j z = y} ≤ Fintype.card Z)
    (small : H*T*2^(2*W) < 2^loss) :
    ¬Covers read labels (2^((q-2*loss)*T)) := by
  intro cover
  have h := boundary_union read labels _ cover flat
  rw [pow_mul 2 (q-2*loss),← mul_pow,Nat.pow_le_pow_iff_left pos.ne'] at h
  have e := Nat.mul_lt_mul_of_pos_right small (show 0 < 2^(q-2*loss) by positivity)
  rw [← pow_add,show loss+(q-2*loss) = q-loss by omega] at e
  exact e.not_ge h

theorem additive_bound {q l Δ : ℕ} (fit : l^2 ≤ q) (saving : Δ ≤ q*T)
    (read : Fin H → Fin T → Z → Y) (labels : Fin H → Fin T → Endpoint W → Finset Y)
    (flat : ∀ i j y, 2^(q-l^2) * #{z | read i j z = y} ≤ Fintype.card Z)
    (cover : Covers read labels (2^(q*T-Δ))) :
    Δ ≤ T*(2*W+l^2+Nat.clog 2 (H*T)) := by
  have h := boundary_union read labels _ cover flat
  have h' := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) (H*T))) T))
  rw [← pow_add,← pow_mul,← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide)] at h'
  rw [Nat.sub_mul] at h'
  rw [add_mul] at h'
  have := Nat.mul_le_mul_right T fit
  rw [mul_add,mul_add,mul_comm T,mul_comm T,mul_comm T]
  omega

theorem one_block {D : Type} [Fintype D] [DecidableEq Y] (U : D → Y) (B : ℕ)
    (bound : #(univ.image U) ≤ B) :
    ∃ S : Finset Y, #S ≤ B ∧ (∀ c, U c ∈ S) ∧
      Covers (fun (_ : Fin 1) (_ : Fin 1) (z : ↥S) => z.val)
        (fun _ _ (_ : Endpoint 0) => S) B := by
  exact ⟨_,bound,fun c => mem_image_of_mem U (mem_univ c),fun z =>
    ⟨0,fun _ => (0,0),fun _ => z.property,by simpa using bound⟩⟩

-- No finer boundary is promised in a one-block representation.
theorem bottom_counterexample :
    addr 256 4 = 9 ∧ descBits 256 4 = 97 ∧ width 256 4 = 8 ∧
    2^width 256 4 = 256 ∧ Fintype.card (Endpoint 0) = 1 ∧
    ∃ S : Finset ((Fin 8 → Bool) → Bool), #S ≤ 2^(256-128) ∧
      (∀ c : Code (addr 256 4) 4, evaluateCode c ∈ S) ∧
      Covers (fun (_ : Fin 1) (_ : Fin 1) (z : ↥S) => z.val)
        (fun _ _ (_ : Endpoint 0) => S) (2^(256-128)) := by
  refine ⟨by decide,by decide,by decide,by decide,by simp [Endpoint],?_⟩
  let S := univ.image (evaluateCode (a := addr 256 4) (d := 8) (s := 4))
  have b : #S ≤ 2^(256-128) := (dense_bound 256 4 8).trans
    (Nat.pow_le_pow_right (by decide) (by decide))
  exact one_block (evaluateCode (a := addr 256 4) (d := 8) (s := 4)) (2^(256-128)) b

end RhoFloor.Track107
