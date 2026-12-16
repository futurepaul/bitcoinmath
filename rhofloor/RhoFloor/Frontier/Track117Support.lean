module
public import RhoFloor.Frontier.Track117Codes

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset
open scoped Classical

-- The relaxation also permits repeated labels and free fanout. A zero
-- port is a constant. Unused vertices have the constant-one table.
abbrev Wiring (m s : ℕ) := Fin s → Fin 3 → Fin (3*s+2*m+1)
abbrev Gates (s : ℕ) (R : Type) := Fin s → (Fin 3 → Bool) → R

def readPort {m s : ℕ} (i : Fin m) (y : Vec m) (z : Fin (3*s) → Bool)
    (j : Fin (3*s+2*m+1)) : Bool :=
  if h : j.val < 3*s then z ⟨j,h⟩ else
  if j.val < 3*s+m then decide (j.val = 3*s+i.val) else
  if h : j.val-(3*s+m) < m then decide (y ⟨_,h⟩ ≠ 0) else false

def relation {m s : ℕ} (w : Wiring m s) (T : Gates s Bool) : Supports m :=
  fun i y => ∃ z, ∀ v, T v (readPort i y z ∘ w v) = true

def contraction {m s : ℕ} (w : Wiring m s) (T : Gates s ℝ) (i : Fin m) (y : Vec m) :=
  ∑ z : Fin (3*s) → Bool, ∏ v, T v (readPort i y z ∘ w v)

theorem erase_magnitude {m s : ℕ} (w : Wiring m s) (T : Gates s ℝ)
    (nn : ∀ v a, 0 ≤ T v a) (i : Fin m) (y : Vec m) :
    0 < contraction w T i y ↔ relation w (fun v a => decide (0 < T v a)) i y := by
  unfold contraction relation
  rw [sum_pos_iff_of_nonneg (fun _ _ => prod_nonneg fun v _ => nn v _)]
  simp only [mem_univ,true_and,decide_eq_true_eq]
  refine exists_congr fun z => ⟨fun h v => ?_,fun h => prod_pos (fun v _ => h v)⟩
  apply (nn v _).lt_of_ne
  intro e
  exact h.ne' (prod_eq_zero (mem_univ v) e.symm)

theorem support_encoding (m s : ℕ) :
    Nonempty ((Wiring m s × Gates s Bool) ↪ (Fin (descriptionBits m s) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Wiring,Gates,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  let L := Nat.clog 2 (3*s+2*m+1)
  have p := Nat.le_pow_clog (by decide : 1 < 2) (3*s+2*m+1)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left p 3) s)).trans
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold descriptionBits
  nlinarith

theorem unrestricted_support_lower (m : ℕ) (hm : 5 ≤ m) :
    ∃ A : Generator m, good A ∧ ∀ w : Wiring m (budget m), ∀ T : Gates (budget m) ℝ,
      (∀ v a, 0 ≤ T v a) → ¬fits (fun i y => 0 < contraction w T i y) A := by
  obtain ⟨enc⟩ := support_encoding m (budget m)
  let eval := fun p : Wiring m (budget m) × Gates (budget m) Bool => relation p.1 p.2
  let fallback : (Fin (descriptionBits m (budget m)) → Bool) → Supports m := fun _ _ _ => False
  obtain ⟨A,h,avoid⟩ := systematic_diagonal m hm (Function.extend enc eval fallback)
  refine ⟨A,h,fun w T nn fit => ?_⟩
  specialize avoid (enc (w,fun v a => decide (0 < T v a)))
  rw [enc.injective.extend_apply] at avoid
  exact avoid fun i y => (erase_magnitude w T nn i y).symm.trans (fit i y)

theorem basis_certificate {m : ℕ} {Z : Type} (A : Generator m)
    (allow : Fin m → Vec m → Z → Prop) :
    fits (fun i y => ∃ z, allow i y z) A ↔
      ∃ list : Fin m → Z, (∀ i, allow i (A i) (list i)) ∧
        ∀ i y z, allow i y z → y = A i := by
  simp only [fits,generate,sum_singleton]
  constructor
  · intro h
    choose list ok using fun i => (h i (A i)).mpr rfl
    exact ⟨list,ok,fun i y z e => ((h i y).mp ⟨z,e⟩).symm⟩
  rintro ⟨list,ok,none⟩ i y
  exact ⟨fun ⟨z,h⟩ => (none i y z h).symm,by rintro rfl; exact ⟨_,ok i⟩⟩

-- One universal choice challenges either distance or a complete basis list.
theorem prefix_quantifiers {m : ℕ} {D Z : Type} [Nonempty Z] [Nonempty D] [NeZero m]
    (pre : Generator m → Prop) (allow : D → Fin m → Vec m → Z → Prop) :
    (∃ A, pre A ∧ good A ∧ ∀ d, ¬fits (fun i y => ∃ z, allow d i y z) A) ↔
    ∃ A, ∀ (x : Finset (Fin m)) (d : D) (list : Fin m → Z), ∃ i y z,
      pre A ∧ (x.Nonempty → 2*m/16 < x.card + (supp (generate A x)).card) ∧
        (¬allow d i (A i) (list i) ∨ (allow d i y z ∧ y ≠ A i)) := by
  constructor
  · rintro ⟨A,p,g,h⟩
    refine ⟨A,fun x d list => ?_⟩
    by_contra! bad
    apply h d
    apply (basis_certificate A (allow d)).mpr
    refine ⟨list,fun i => ?_,fun i y z ok => ?_⟩
    · exact (bad i 0 (Classical.arbitrary Z) p (g x)).1
    exact (bad i y z p (g x)).2 ok
  rintro ⟨A,h⟩
  have e (x) := h x (Classical.arbitrary D) (Classical.arbitrary _)
  obtain ⟨_,_,_,p,_⟩ := e ∅
  refine ⟨A,p,fun x => ?_,fun d fit => ?_⟩
  · obtain ⟨_,_,_,_,b,_⟩ := e x
    exact b
  obtain ⟨list,ok,none⟩ := (basis_certificate A (allow d)).mp fit
  obtain ⟨i,y,z,_,_,no|⟨a,b⟩⟩ := h ∅ d list
  · exact no (ok i)
  exact b (none i y z a)

theorem block_cost (m : ℕ) (hm : 2 ≤ m) :
    let k := Nat.log 2 m
    let blocks := m/k + 1
    k*(blocks*(2^k + m) + m) ≤ 5*m^2 := by
  intro k blocks
  have a : 2^k ≤ m := Nat.pow_log_le_self _ (by omega)
  have b : k ≤ m := Nat.log_le_self ..
  have c : k*blocks ≤ 2*m := by
    unfold blocks
    rw [mul_add,mul_one,mul_comm k]
    have := Nat.div_mul_le_self m k
    omega
  rw [mul_add,← mul_assoc]
  nlinarith [Nat.mul_le_mul c (Nat.add_le_add_left a m)]

theorem subset_extension {m : ℕ} (A : Generator m) (x : Finset (Fin m)) (i : Fin m) (h : i ∈ x) :
    generate A x = A i + generate A (x.erase i) := (add_sum_erase _ A h).symm

theorem block_assembly {m : ℕ} {I : Type} (A : Generator m)
    (parts : Finset I) (block : I → Finset (Fin m)) (disjoint : (↑parts : Set I).PairwiseDisjoint block) :
    generate A (parts.biUnion block) = ∑ i ∈ parts, generate A (block i) :=
  sum_biUnion disjoint

end RhoFloor.Track117
