module

public import RhoFloor.Frontier.Track93Rows

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Module
variable {n d : ℕ}

def word (J : Finset (Fin n)) : Cube n := fun i => if i ∈ J then 1 else 0

theorem support_word (J : Finset (Fin n)) : support (word J) = J := by
  ext i; simp [support,word]

theorem word_support (w : Cube n) : word (support w) = w :=
  support_injective (support_word _)

def coeff (h : Word (Cube n)) (J : Finset (Fin n)) := ∑ s ∈ J.powerset, h (word s)

theorem mono_coeff (J K : Finset (Fin n)) :
    coeff (mon (coords id) K) J = if K = J then 1 else 0 := by
  unfold coeff
  simp_rw [mono_value,support_word,← sum_filter]
  have eq : J.powerset.filter (fun s => K ⊆ s) = Icc K J := by
    ext; simp [and_comm]
  rw [eq]
  by_cases h : K = J
  · simp [h]
  rw [ite_eq_right h]
  by_cases sub : K ⊆ J
  · have lt := card_lt_card (show K ⊂ J from ⟨sub,fun e => h (Subset.antisymm sub e)⟩)
    rw [sum_const,card_Icc_finset sub,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (2 : B) = 0 by decide,zero_pow (by omega),zero_mul]
  exact sum_eq_zero fun _ hj => (sub ((mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2)).elim

theorem high_coeff_zero {h : Word (Cube n)} (hh : h ∈ Poly n d)
    {J : Finset (Fin n)} (size : d < J.card) : coeff h J = 0 := by
  refine degree_induction (C := fun f => coeff f J = 0) hh (by simp [coeff]) ?_ ?_
  · intro a b ha hb
    simp only [coeff,Pi.add_apply,sum_add_distrib] at *
    rw [ha,hb,add_zero]
  intro K hK
  exact (mono_coeff J K).trans (ite_eq_right (by rintro rfl; omega))

def low (d : ℕ) (h : Word (Cube n)) :=
  ∑ J ∈ univ.filter (fun s : Finset (Fin n) => s.card ≤ d), coeff h J • mon (coords id) J

theorem low_degree (h : Word (Cube n)) : low d h ∈ Poly n d :=
  sum_mem fun _ hj => smul_mem _ _ (mon_mem _ (mem_filter.mp hj).2)

theorem low_exact {h : Word (Cube n)} (hh : h ∈ Poly n d) : low d h = h := by
  refine degree_induction (C := fun f => low d f = f) hh (by simp [low,coeff]) ?_ ?_
  · intro a b ha hb
    unfold low coeff at *
    simp only [Pi.add_apply,sum_add_distrib,add_smul,ha,hb]
  intro s hs
  unfold low
  simp_rw [mono_coeff]
  simp [ite_smul,hs]

def corrected (d : ℕ) (P : Equiv.Perm (Cube n)) (h : Word (Cube n)) (x : Cube n) :=
  (h x + h (P x)) + (low d h x + low d h (P x))

theorem calibrated {P : Equiv.Perm (Cube n)} {h : Word (Cube n)} :
    (h ∈ Poly n d → ∀ x, corrected d P h x = 0) ∧
    (∀ X : Finset (Cube n), (∀ g ∈ Poly n d, (∀ x ∈ X, (h+g) x = (h+g) (P x)) →
      h+g ∈ (1 : Space (Cube n))) → (∀ x ∈ X, corrected d P h x = 0) → h ∈ Poly n d) := by
  constructor
  · intro hh x; simp [corrected,low_exact hh]
  intro X detect zero
  have h' := detect (low d h) (low_degree _) fun x hx => by
    apply add_right_cancel (b := (h+low d h) (P x))
    rw [twice]
    simp only [Pi.add_apply,add_add_add_comm (h x) (low d h x)]
    exact zero x hx
  have sub : (1 : Space (Cube n)) ≤ Poly n d := by
    simpa using pow_up (aff_one (coords (id : Cube n → Cube n))) (Nat.zero_le d)
  simpa [add_assoc] using add_mem (sub h') (low_degree (d := d) h)

theorem degree_dimension (n d : ℕ) :
    dim (Poly n d) ≤ ∑ i ∈ range (d+1), n.choose i := by
  induction d with
  | zero => simp [Poly,dim_one]
  | succ d ih =>
    let v := coords (id : Cube n → Cube n)
    let W := lin (fun s : Layer (Fin n) (d+1) => mon v s.val)
    have h : Poly n (d+1) ≤ Poly n d ⊔ W := fun _ he => degree_split he
    have bound : dim W ≤ n.choose (d+1) := by
      have q := lin_dim (fun s : Layer (Fin n) (d+1) => mon v s.val)
      unfold Layer at q
      rwa [← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_fin] at q
    rw [sum_range_succ]
    have le : dim (Poly n d ⊔ W) ≤ dim (Poly n d) + dim W := by
      rw [dim,dim,dim,← finrank_sup_add_finrank_inf_eq]; omega
    exact (finrank_mono h).trans (le.trans (Nat.add_le_add ih bound))

theorem green_clique {I : Type} [Fintype I] [DecidableEq I]
    (x : I → Cube n) (f : I → Word (Cube n)) (deg : ∀ i, f i ∈ Poly n d)
    (green : ∀ i j, f i (x j) = if i = j then 1 else 0) :
    Fintype.card I ≤ ∑ j ∈ range (d+1), n.choose j := by
  let v : I → Poly n d := fun i => ⟨f i,deg i⟩
  have hi : LinearIndependent B v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have e := congrArg (fun g : Poly n d => g.val (x i)) hc
    simpa [v,Submodule.coe_sum,Finset.sum_apply,green] using e
  exact hi.fintype_card_le_finrank.trans (degree_dimension _ _)

end RhoFloor.Track93
