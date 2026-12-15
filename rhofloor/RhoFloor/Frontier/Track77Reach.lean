module

public import RhoFloor.Frontier.Track77Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track77
open Finset

variable {V W E I : Type}

/-- Reachability in at most t hops, including the option of waiting. -/
def Reach (A : V → V → Prop) (S : V → Prop) : ℕ → V → Prop
  | 0, v => S v
  | t+1, v => Reach A S t v ∨ ∃ u, Reach A S t u ∧ A u v

variable {A : V → V → Prop} {S : V → Prop} {v : V} {t r : ℕ}

theorem reach_mono (h : Reach A S r v) (hle : r ≤ t) : Reach A S t v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem reach_map (B : W → W → Prop) (T : W → Prop) (f : V → W)
    (ha : ∀ x y, A x y → B (f x) (f y)) (hs : ∀ x, S x → T (f x))
    (h : Reach A S t v) : Reach B T t (f v) := by
  induction t generalizing v with
  | zero => exact hs _ h
  | succ t ih =>
    rcases h with h|⟨u,hu,he⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨_,ih hu,ha _ _ he⟩

theorem reach_join {u : V} (hu : Reach A S r u) (h : Reach A (· = u) t v) :
    Reach A S (r+t) v := by
  induction t generalizing v with
  | zero =>
    change v = u at h
    exact h.symm ▸ hu
  | succ t ih =>
    rcases h with h|⟨w,hw,he⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨_,ih hw,he⟩

/-- A close pair survives if an inner copy carries sources to distinct
outer terminals. The type of vertices can change at every step. -/
def ClosePair (A : V → V → Prop) (S : V → Prop) (δ : ℕ) :=
  ∃ x y, S x ∧ S y ∧ x ≠ y ∧ Reach A (· = x) δ y

theorem terminal_proximity (U : ℕ → Type) (G : ∀ j, U j → U j → Prop)
    (src : ∀ j, U j → Prop) (ι : ∀ j, U j → U (j+1))
    (edges : ∀ j x y, G j x y → G (j+1) (ι j x) (ι j y))
    (ports : ∀ j x, src j x → src (j+1) (ι j x))
    (sep : ∀ j x y, src j x → src j y → x ≠ y → ι j x ≠ ι j y)
    {δ : ℕ} (h : ClosePair (G 0) (src 0) δ) (j : ℕ) : ClosePair (G j) (src j) δ := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨x,y,hx,hy,hne,hw⟩ := ih
    exact ⟨_,_,ports _ _ hx,ports _ _ hy,sep _ _ _ hx hy hne,
      reach_map _ _ (ι j) (edges j) (fun _ e => congrArg (ι j) e) hw⟩

theorem cycle_shortcut (p : ℕ → V) (δ n : ℕ)
    (h : ∀ i, i < n → Reach A (· = p i) δ (p (i+1))) :
    Reach A (· = p 0) (n*δ) (p n) := by
  induction n with
  | zero => rw [zero_mul]; exact rfl
  | succ n ih =>
    rw [Nat.succ_mul]
    exact reach_join (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Necessity for an aligned cycle with cheap transitions at every step. -/
theorem aligned_girth (p : ℕ → V) (δ n b : ℕ)
    (h : ∀ i, i < n → Reach A (· = p i) δ (p (i+1)))
    (far : ∀ t, Reach A (· = p 0) t (p n) → b^2 ≤ t) :
    2*b^2 ≤ (2*n)*δ := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (far _ (cycle_shortcut p δ n h))

/-- Unoriented multigraph with a separate index for each edge. -/
def linked (a : E → V × V) (x y : V) := ∃ e, a e = (x,y) ∨ a e = (y,x)

open Classical in
def bfs (A : V → V → Prop) (S : V → Prop) (r : ℕ) (v : V) : Bool :=
  decide (Reach A S r v)

theorem bfs_spec : bfs A S r v = true ↔ Reach A S r v := by simp [bfs]

variable {a : E → V × V}

theorem bfs_disjoint (e : E) (h : r < t)
    (hr : bfs (linked a) S r (a e).1 ≠ bfs (linked a) S r (a e).2) :
    bfs (linked a) S t (a e).1 = bfs (linked a) S t (a e).2 := by
  have h₁ : linked a (a e).1 (a e).2 := ⟨e,.inl rfl⟩
  have h₂ : linked a (a e).2 (a e).1 := ⟨e,.inr rfl⟩
  have h' : Reach (linked a) S r (a e).1 ∨ Reach (linked a) S r (a e).2 := by
    rw [← bfs_spec,← bfs_spec]
    cases hx : bfs (linked a) S r (a e).1 <;> cases hy : bfs (linked a) S r (a e).2 <;>
      simp_all
  suffices Reach (linked a) S t (a e).1 ∧ Reach (linked a) S t (a e).2 from
    (bfs_spec.mpr this.1).trans (bfs_spec.mpr this.2).symm
  rcases h' with hx|hy
  · exact ⟨reach_mono hx h.le,reach_mono (r := r+1) (Or.inr ⟨_,hx,h₁⟩) h⟩
  · exact ⟨reach_mono (r := r+1) (Or.inr ⟨_,hy,h₂⟩) h,reach_mono hy h.le⟩

theorem bfs_charge (e : E) (d : ℕ) :
    ∑ r ∈ range d, cross (bfs (linked a) S r) (a e) 1 ≤ 1 := by
  by_cases h : ∃ r ∈ range d, bfs (linked a) S r (a e).1 ≠ bfs (linked a) S r (a e).2
  · obtain ⟨r,hr,he⟩ := h
    rw [sum_eq_single_of_mem r hr]
    · simp [cross,he]
    intro t _ ht
    have eq : bfs (linked a) S t (a e).1 = bfs (linked a) S t (a e).2 := by
      rcases lt_or_gt_of_ne ht with hl|hl
      · exact by_contra fun hh => he (bfs_disjoint e hl hh)
      · exact bfs_disjoint e hl he
    simp [cross,eq]
  push Not at h
  rw [sum_eq_zero fun i hi => by simp [cross,h i hi]]
  norm_num

theorem bfs_barrier [Fintype E] [Fintype I] (D : I → V × V) (a : E → V × V)
    (R : ℝ) (d : ℕ) (hd : 0 < d) (hk : 0 < Fintype.card I)
    (hs : ∀ i, S (D i).1)
    (far : ∀ i r, r < d → ¬Reach (linked a) S r (D i).2)
    (cuts : ∀ s, R * cut s D (fun _ => 1) ≤ cut s a (fun _ => 1)) :
    R ≤ Fintype.card E / ((Fintype.card I : ℝ) * d) := by
  have h (r : ℕ) (hr : r ∈ range d) :
      R * Fintype.card I ≤ cut (bfs (linked a) S r) a (fun _ => 1) := by
    have he (i : I) : cross (bfs (linked a) S r) (D i) 1 = 1 := by
      have hx := bfs_spec.mpr (reach_mono (A := linked a) (S := S)
        (r := 0) (v := (D i).1) (hs i) (Nat.zero_le r))
      have hy := mt bfs_spec.mp (far i r (mem_range.mp hr))
      simp [cross,hx,Ne.symm hy]
    apply le_trans _ (cuts _)
    simp [cut,he]
  have hl := sum_le_sum h
  unfold cut at hl
  rw [sum_comm] at hl
  have hu := hl.trans (sum_le_sum (fun e _ => bfs_charge e d))
  simp only [sum_const,nsmul_eq_mul,card_range,card_univ,mul_one] at hu
  rw [le_div_iff₀ (by positivity)]
  linarith

end RhoFloor.Track77
