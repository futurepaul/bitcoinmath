module

public import RhoFloor.Frontier.Track84Cost

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


attribute [local instance] Fin.instCommRing

variable {m : ℕ} [NeZero m] {X C : Type}

def scan (d : Fin m) (c y : Cube m) : ℕ → B
  | 0 => 0
  | k+1 => y (-((k+1 : ℕ) : Fin m)*d) + c (-((k+1 : ℕ) : Fin m)*d)*scan d c y k

theorem scan_cost {S : Space X} {c y : X → Cube m} (d : Fin m)
    (hc : ∀ i, coords c i ∈ S) (hy : ∀ i, coords y i ∈ S) (k : ℕ) :
    ∃ P, Program S k P ∧ ∀ l ≤ k+1, (fun x => scan d (c x) (y x) l) ∈ P := by
  induction k with
  | zero =>
    refine ⟨_,.start,?_⟩
    intro l hl
    interval_cases l
    · exact zero_mem _
    simp only [scan,mul_zero,add_zero]
    exact hy _
  | succ k ih =>
    obtain ⟨P,hp,hh⟩ := ih
    let i : Fin m := -((k+1+1 : ℕ) : Fin m)*d
    refine ⟨_,hp.gate (hp.le (hc i)) (hh _ le_rfl),?_⟩
    intro l hl
    rcases Nat.eq_or_lt_of_le hl with rfl|h
    · exact add_mem (mem_sup_left (hp.le (hy i))) (new_mem _ _)
    exact mem_sup_left (hh l (by omega))

theorem scan_correct (d : Fin m) {c y x : Cube m}
    (h : ∀ i, y i = x i + c i * x (i+d)) (k : ℕ)
    (hk : x 0 = 0 ∨ ∃ l, 0 < l ∧ l ≤ k ∧ c (-(l : Fin m)*d) = 0) :
    scan d c y k = x (-(k : Fin m)*d) := by
  induction k with
  | zero =>
    rcases hk with h|⟨_,_,_,_⟩
    · simp [scan,h]
    omega
  | succ k ih =>
    let i : Fin m := -((k+1 : ℕ) : Fin m)*d
    change y i + c i * scan d c y k = x i
    rw [h,add_assoc]
    by_cases e : c i = 0
    · simp [e]
    have he : i+d = -(k : Fin m)*d := by unfold i; rw [Nat.cast_add,Nat.cast_one]; ring
    rw [he,ih,twice,add_zero]
    rcases hk with hx|⟨l,hl,hle,hc⟩
    · exact Or.inl hx
    exact Or.inr ⟨l,hl,by
      by_contra! h'
      obtain rfl : l = k+1 := by omega
      exact e hc,hc⟩

abbrev PairBits (C : Type) (m : ℕ) := Word (C ⊕ Fin m)

def ctrl (z : PairBits C m) (i : C) := z (.inl i)
def dataBit (z : PairBits C m) (i : Fin m) := z (.inr i)

def cycleMap (μ : Word C → Cube m) (z : PairBits C m) : PairBits C m :=
  Sum.elim (ctrl z) (fun i => dataBit z i + μ (ctrl z) i * dataBit z (i+1))

def twoPass (μ : Word C → Cube m) (z : PairBits C m) : PairBits C m :=
  Sum.elim (ctrl z) (fun i => scan 1 (μ (ctrl z)) (dataBit z) (m+(-i).val))

theorem cycle_cost {μ : Word C → Cube m} {k : ℕ} (h : Computes μ k) :
    Computes (cycleMap μ) (k+m) ∧ Computes (twoPass μ) (k+(2*m-2)) := by
  obtain ⟨P,hp,hμ⟩ := h
  let e := ctrl (C := C) (m := m)
  have hs : (vars C).map (LinearMap.funLeft B B e) ≤ vars (C ⊕ Fin m) := by
    rw [vars,subst_aff]
    exact aff_le (aff_one _) (fun i => aff_mem (coords id) (Sum.inl i))
  have q := chain (Program.start (S := vars (C ⊕ Fin m))) (precompose hp e) hs
  rw [zero_add] at q
  have hc (i) := q.le (aff_mem (coords id) (Sum.inl i))
  have hx (i) := q.le (aff_mem (coords id) (Sum.inr i))
  have hg (i) : coords (μ ∘ e) i ∈ vars (C ⊕ Fin m) ⊔ P.map (LinearMap.funLeft B B e) := mem_sup_right
    (show coords (μ ∘ e) i ∈ P.map (LinearMap.funLeft B B e) from ⟨_,hμ (aff_mem _ i),rfl⟩)
  constructor
  · obtain ⟨R,hr,he⟩ := products hg (fun i => hx (i+1))
    rw [Fintype.card_fin] at hr
    refine ⟨_,chain q hr le_rfl,aff_le ((aff_one _).trans (q.le.trans le_sup_left)) ?_⟩
    rintro (i|i)
    · exact mem_sup_left (hc i)
    exact add_mem (mem_sup_left (hx i)) (mem_sup_right (he i))
  obtain ⟨R,hr,he⟩ := scan_cost (y := dataBit) 1 hg hx (2*m-2)
  refine ⟨_,chain q hr le_rfl,aff_le ((aff_one _).trans (q.le.trans le_sup_left)) ?_⟩
  rintro (i|i)
  · exact mem_sup_left (hc i)
  exact mem_sup_right (he (m+(-i).val) (by have := (-i).isLt; omega))

theorem twoPass_left {μ : Word C → Cube m} {z : PairBits C m}
    (h : ∃ i, μ (ctrl z) i = 0) : twoPass μ (cycleMap μ z) = z := by
  obtain ⟨j,hj⟩ := h
  have hl : ∃ l, 0 < l ∧ l ≤ m ∧ -(l : Fin m) = j := by
    by_cases he : j = 0
    · exact ⟨m,NeZero.pos _,le_rfl,by simp [he]⟩
    refine ⟨(-j).val,?_,(-j).isLt.le,by simp⟩
    exact Nat.pos_of_ne_zero (fun h => he (neg_eq_zero.mp (Fin.ext h)))
  obtain ⟨l,hl,hle,he⟩ := hl
  funext i
  rcases i with i|i
  · rfl
  have eq := scan_correct 1 (c := μ (ctrl z)) (y := dataBit (cycleMap μ z))
    (x := dataBit z) (fun _ => rfl) (m+(-i).val)
    (Or.inr ⟨l,hl,by omega,by rw [mul_one,he,hj]⟩)
  rw [Nat.cast_add,Fin.natCast_self,zero_add,Fin.cast_val_eq_self,neg_neg,mul_one] at eq
  exact eq

theorem twoPass_section (μ : Word C → Cube m) : SectionOf (cycleMap μ) (twoPass μ) := by
  intro z
  by_cases h : ∃ i, μ (ctrl z) i = 0
  · rw [twoPass_left h]
  have ho (i) : μ (ctrl z) i = 1 := (bit _).resolve_left (fun e => h ⟨i,e⟩)
  let w : PairBits C m := Sum.elim (ctrl z) (fun i => dataBit z i + dataBit z 0)
  have eq : cycleMap μ w = cycleMap μ z := by
    funext i
    rcases i with i|i
    · rfl
    change (dataBit z i + dataBit z 0) + μ (ctrl z) i * (dataBit z (i+1) + dataBit z 0) =
      dataBit z i + μ (ctrl z) i * dataBit z (i+1)
    rw [ho,one_mul,one_mul,add_add_add_comm,twice,add_zero]
  suffices hh : twoPass μ (cycleMap μ w) = w by rw [← eq,hh]
  funext i
  rcases i with i|i
  · rfl
  have hs := scan_correct 1 (c := μ (ctrl w)) (y := dataBit (cycleMap μ w))
    (x := dataBit w) (fun _ => rfl) (m+(-i).val) (Or.inl (twice _))
  rw [Nat.cast_add,Fin.natCast_self,zero_add,Fin.cast_val_eq_self,neg_neg,mul_one] at hs
  exact hs

end RhoFloor.Track84
