module

public import Mathlib
public import RhoFloor.Cat0TrivalentTransfers

/-! Cost of old relators under definitions, filling congestion, and shared derivations. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track54
section Retraction
open FreeGroup
variable {X : Type*} {s : ℕ}
abbrev Definitions (X : Type*) (s : ℕ) := (j : Fin s) → FreeGroup (X ⊕ Fin j.val)

def prior (j : Fin s) (i : Fin j.val) : Fin s := ⟨i.val,i.isLt.trans j.isLt⟩

def expandWord (W : Definitions X s) (j : Fin s) : FreeGroup X :=
  lift (Sum.elim of fun i => expandWord W (prior j i)) (W j)
termination_by j.val
decreasing_by exact i.isLt

def psi (W : Definitions X s) : FreeGroup (X ⊕ Fin s) →* FreeGroup X :=
  lift (Sum.elim of (expandWord W))

def old (X : Type*) (s : ℕ) : FreeGroup X →* FreeGroup (X ⊕ Fin s) := FreeGroup.map Sum.inl

def extRelators (W : Definitions X s) : Set (FreeGroup (X ⊕ Fin s)) :=
  Set.range fun j => of (.inr j) * (FreeGroup.map (Sum.map id (prior j)) (W j))⁻¹

theorem psi_old (W : Definitions X s) (r : FreeGroup X) : psi W (old X s r) = r := by
  have h : (psi W).comp (old X s) = MonoidHom.id _ := by
    ext i
    simp [psi,old]
  exact DFunLike.congr_fun h r

theorem psi_kills (W : Definitions X s) {r} (hr : r ∈ extRelators W) : psi W r = 1 := by
  obtain ⟨j,rfl⟩ := hr
  have h : (psi W).comp (FreeGroup.map (Sum.map id (prior j))) =
      lift (Sum.elim of fun i => expandWord W (prior j i)) := by
    ext i
    cases i <;> simp [psi]
  rw [_root_.map_mul,_root_.map_inv,← MonoidHom.comp_apply,h]
  have hz : psi W (of (.inr j)) = expandWord W j := by simp [psi]
  rw [hz,expandWord,mul_inv_cancel]

abbrev Cell (G : Type*) := G × G × Bool

def cellWord {G : Type*} [Group G] (a : Cell G) : G :=
  a.1 * (if a.2.2 then a.2.1 else a.2.1⁻¹) * a.1⁻¹

open scoped Classical in
theorem freeGroup_ext_retraction_preserves_relator_area
    (W : Definitions X s) (R : Set (FreeGroup X)) (w : FreeGroup X)
    (P : List (Cell (FreeGroup (X ⊕ Fin s))))
    (valid : ∀ a ∈ P, a.2.1 ∈ (old X s '' R) ∪ extRelators W)
    (heq : (P.map cellWord).prod = old X s w) :
    ∃ Q : List (Cell (FreeGroup X)),
      Q.length = (P.filter fun a => a.2.1 ∈ old X s '' R).length ∧
      (∀ a ∈ Q, a.2.1 ∈ R) ∧ (Q.map cellWord).prod = w := by
  let keep := fun a : Cell (FreeGroup (X ⊕ Fin s)) => decide (a.2.1 ∈ old X s '' R)
  let pull := fun a : Cell (FreeGroup (X ⊕ Fin s)) => (psi W a.1,psi W a.2.1,a.2.2)
  refine ⟨(P.filter keep).map pull,List.length_map _, ?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,hr,e⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
    change psi W b.2.1 ∈ R
    rwa [← e,psi_old]
  · suffices (((P.filter keep).map pull).map cellWord).prod = psi W (P.map cellWord).prod by
      rw [this,heq,psi_old]
    clear heq
    induction P with
    | nil => simp
    | cons a t ih =>
      have ht := ih fun b hb => valid b (by simp [hb])
      by_cases h : a.2.1 ∈ old X s '' R
      · have hk : keep a = true := decide_eq_true h
        simp only [List.filter_cons_of_pos hk,List.map_cons,List.prod_cons,ht,_root_.map_mul]
        congr 1
        simp [pull,cellWord,apply_ite (psi W)]
      · have hk : ¬ keep a = true := fun he => h (of_decide_eq_true he)
        have hz := psi_kills W ((valid a (by simp)).resolve_left h)
        rw [List.filter_cons_of_neg hk,ht,List.map_cons,List.prod_cons,_root_.map_mul]
        simp [cellWord,apply_ite (psi W),hz]

end Retraction

abbrev Triples (N : ℕ) := Fin N × Fin N × Fin N

def usage {N S : ℕ} (fill : Triples N → Finset (Fin S)) (t : Fin S) : ℕ :=
  ∑ v, if t ∈ fill v then 1 else 0

theorem superlinear_dehn_2d_congestion_lb {N S δ : ℕ} (fill : Triples N → Finset (Fin S))
    (κ : ℚ) (hκ : 0 ≤ κ) (area : ∀ v, δ ≤ (fill v).card)
    (load : ∀ t, (usage fill t : ℚ) ≤ κ * N^2) : (N : ℚ) * δ ≤ κ * S := by
  by_cases hn : N = 0
  · simp [hn,mul_nonneg hκ]
  have h : N^3 * δ ≤ ∑ t, usage fill t := by
    unfold usage
    rw [Finset.sum_comm]
    simpa [Triples,pow_succ,mul_assoc] using
      (Finset.sum_le_sum (s := Finset.univ) (fun v _ => area v))
  have h' : (N : ℚ)^3 * δ ≤ ∑ t, (usage fill t : ℚ) := by exact_mod_cast h
  have h'' := h'.trans (Finset.sum_le_sum fun t _ => load t)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h''
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (N:ℚ)^2 by positivity)
  linarith

/-- Sum of oriented triangles, tested against any additive edge labelling.
Horizontal edges point right, vertical ones up and diagonals northeast. -/
def gridBoundary {A : Type*} [AddCommGroup A] (L : ℕ) (H V : ℕ → ℕ → A) : A :=
  (∑ i ∈ Finset.range L, (H i 0 - H i L)) + ∑ j ∈ Finset.range L, (V L j - V 0 j)

theorem grid_triangles_fill {A : Type*} [AddCommGroup A] (L : ℕ) (H V D : ℕ → ℕ → A) :
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      ((H i j + V (i+1) j - D i j) + (D i j - H i (j+1) - V i j))) = gridBoundary L H V := by
  have e (i j : ℕ) : (H i j + V (i+1) j - D i j) + (D i j - H i (j+1) - V i j) =
      (H i j - H i (j+1)) + (V (i+1) j - V i j) := by abel
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => V (i+1) j - V i j)]
  have v (j) := Finset.sum_range_sub (fun i => V i j) L
  have u (i) := Finset.sum_range_sub' (H i) L
  simp only [v,u,gridBoundary]

theorem cone_fills_loop {A : Type*} [AddCommGroup A] (m : ℕ) (E r : ℕ → A) (h : r m = r 0) :
    ∑ i ∈ Finset.range m, (E i + (r i - r (i+1))) = ∑ i ∈ Finset.range m, E i := by
  rw [Finset.sum_add_distrib,Finset.sum_range_sub',h,sub_self,add_zero]

/-- Twice signed area, with horizontal weight zero and vertical weight twice x.
Every oriented unit half-square has absolute weight one. -/
theorem free_cone_grid_collapse (L : ℕ) (h : 2 < L) :
    (∀ t : ℕ, ∀ a : Fin t → ℤ, (∀ i, a i ≤ 1) →
      (∑ i, a i) = gridBoundary L (fun _ _ => (0 : ℤ)) (fun i _ => 2*i) → 2*L^2 ≤ t) ∧
    Fintype.card (Fin L × Fin L × Bool) = 2*L^2 ∧
    Fintype.card (Fin (4*L)) = 4*L ∧ 4*L < 2*L^2 ∧
    ∀ E r : ℕ → ℤ, r (4*L) = r 0 →
      ∑ i ∈ Finset.range (4*L), (E i + (r i - r (i+1))) = ∑ i ∈ Finset.range (4*L), E i := by
  refine ⟨?_,by simp [sq]; ring,Fintype.card_fin _,by nlinarith,cone_fills_loop _⟩
  intro t a ha he
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  rw [he] at hb
  simp [gridBoundary] at hb
  have : (2:ℤ)*L^2 ≤ t := by nlinarith
  exact_mod_cast this

theorem grid_unit_triangle_weights (i : ℕ) :
    (0 : ℤ) + 2*(i+1) - (2*i+1) = 1 ∧ (2*(i:ℤ)+1) - 0 - 2*i = 1 := by
  constructor <;> ring

/-- The four oriented sides, with the top and left traversed backwards. -/
def gridEdges {A : Type*} [AddCommGroup A] (L : ℕ) (H V : ℕ → ℕ → A)
    (p : Fin 4 × Fin L) : A :=
  ![H p.2 0, V L p.2, -H (Fin.rev p.2) L, -V 0 (Fin.rev p.2)] p.1

theorem grid_cone_fill {A : Type*} [AddCommGroup A] (L : ℕ) (H V : ℕ → ℕ → A)
    (e : Fin (4*L) ≃ (Fin 4 × Fin L)) (r : Fin (4*L) → A) (next : Equiv.Perm (Fin (4*L))) :
    ∑ i, (gridEdges L H V (e i) + (r i - r (next i))) = gridBoundary L H V := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp next, sub_self,add_zero,
    Equiv.sum_comp e,Fintype.sum_prod_type]
  have hh := Equiv.sum_comp (Fin.revPerm (n := L)) (fun i => H i.val L)
  have hv := Equiv.sum_comp (Fin.revPerm (n := L)) (fun i => V 0 i.val)
  simp only [Fin.revPerm_apply] at hh hv
  rw [Fin.sum_univ_four]
  simp at hh hv
  simp [gridEdges,gridBoundary,Finset.sum_neg_distrib,hh,hv,← Fin.sum_univ_eq_sum_range]
  abel

section BS
abbrev Word := FreeGroup Bool
def a : Word := FreeGroup.of false
def b : Word := FreeGroup.of true
def tower (n : ℕ) := b^n * a * (b^n)⁻¹
def commWord (w : Word) := w*a*w⁻¹*a⁻¹
abbrev Eqn := Word × Word

/-- The newest line is at the head. Each premise can point to any older line. -/
inductive BS12DagProof : List Eqn → Prop where
  | nil : BS12DagProof []
  | rel {P} : BS12DagProof P → BS12DagProof ((b*a*b⁻¹,a^2)::P)
  | square {P u v} : BS12DagProof P → (u,v) ∈ P → BS12DagProof ((u^2,v^2)::P)
  | conj {P u v} : BS12DagProof P → (u,v) ∈ P → BS12DagProof ((b*u*b⁻¹,b*v*b⁻¹)::P)
  | trans {P u v w} : BS12DagProof P → (u,v) ∈ P → (v,w) ∈ P → BS12DagProof ((u,w)::P)
  | finish {P u} {k : ℕ} : BS12DagProof P → (u,a^k) ∈ P → BS12DagProof ((commWord u,1)::P)

theorem BS12DagProof.sound {P} (h : BS12DagProof P) {G : Type*} [Group G] (ρ : Word →* G)
    (rel : ρ b * ρ a * (ρ b)⁻¹ = (ρ a)^2) :
    ∀ e ∈ P, ρ e.1 = ρ e.2 := by
  induction h with
  | nil => simp
  | rel _ ih => simpa [rel] using ih
  | square _ h ih =>
    rw [List.forall_mem_cons]
    exact ⟨by simp only [map_pow]; rw [show ρ _ = ρ _ from ih _ h],ih⟩
  | conj _ h ih =>
    rw [List.forall_mem_cons]
    exact ⟨by simp only [map_mul]; rw [show ρ _ = ρ _ from ih _ h],ih⟩
  | trans _ h g ih =>
    rw [List.forall_mem_cons]
    exact ⟨(ih _ h).trans (ih _ g),ih⟩
  | @finish P u k _ h ih =>
    rw [List.forall_mem_cons]
    refine ⟨?_,ih⟩
    have e : ρ u = ρ (a^k) := ih _ h
    simp only [commWord,map_mul,map_inv,e,map_pow,map_one]
    rw [(Commute.self_pow (ρ a) k).symm.eq]
    group

def translate : Equiv.Perm ℚ :=
  ⟨fun x => x+1,fun x => x-1,by intro; ring,by intro; ring⟩
def dilate : Equiv.Perm ℚ :=
  ⟨fun x => 2*x,fun x => x/2,by intro; ring,by intro; ring⟩
def affQ : Word →* Equiv.Perm ℚ :=
  FreeGroup.lift fun t => if t then dilate else translate

theorem bs12_sound_affQ {P} (h : BS12DagProof P) :
    ∀ e ∈ P, affQ e.1 = affQ e.2 := by
  apply h.sound
  ext x
  simp only [affQ,b,a,FreeGroup.lift_apply_of,↓reduceIte,Bool.false_eq_true,pow_two,
    Equiv.Perm.mul_apply]
  change 2 * (x/2+1) = x+1+1
  ring

def squareLine (n : ℕ) : Eqn := (b*a^(2^n)*b⁻¹,a^(2^(n+1)))
def expLine (n : ℕ) : Eqn := (tower (n+1),a^(2^(n+1)))

theorem bs12_shared_lines (n : ℕ) :
    ∃ P, BS12DagProof P ∧ P.length = 3*n+1 ∧ squareLine n ∈ P ∧ expLine n ∈ P := by
  induction n with
  | zero =>
    exact ⟨_,.rel .nil,rfl,by simp [squareLine],by simp [expLine,tower]⟩
  | succ n ih =>
    obtain ⟨P,h,l,hs,he⟩ := ih
    have h1 : BS12DagProof (squareLine (n+1)::P) := by
      have g := h.square (show (b*a^(2^n)*b⁻¹,a^(2^(n+1))) ∈ P from hs)
      rw [conj_pow,← pow_mul,← pow_mul] at g
      simpa only [squareLine, pow_succ] using g
    let t : Eqn := (tower (n+2), b*a^(2^(n+1))*b⁻¹)
    have h2 : BS12DagProof (t::squareLine (n+1)::P) := by
      have g := h1.conj (List.mem_cons_of_mem _ (show (tower (n+1),a^(2^(n+1))) ∈ P from he))
      have e : b*tower (n+1)*b⁻¹ = tower (n+2) := by
        unfold tower
        rw [pow_succ' b (n+1),mul_inv_rev]
        simp only [mul_assoc]
      rw [e] at g
      exact g
    refine ⟨expLine (n+1)::t::squareLine (n+1)::P,?_,by simp [l]; omega,?_,List.mem_cons_self⟩
    · exact h2.trans (u := tower (n+2)) (v := b*a^(2^(n+1))*b⁻¹) (w := a^(2^(n+2)))
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem bs12_commutator_linear_dag_proof (n : ℕ) (hn : 1 ≤ n) :
    ∃ P, BS12DagProof ((commWord (tower n),1)::P) ∧
      P.length + 1 = (if n = 1 then 2 else 3*n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨P,h,l,_,he⟩ := bs12_shared_lines n
    exact ⟨P,h.finish (k := 2^(n+1)) he,by split <;> omega⟩

end BS
end RhoFloor.Frontier.Track54
