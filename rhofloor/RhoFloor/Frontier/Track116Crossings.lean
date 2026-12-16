module
public import RhoFloor.Frontier.Track112Singleton

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {V : Type}
def extra (G : Finset V) (use : ℕ → V → Prop) (P : ℕ) :=
  ∑ j ∈ Ico 1 P, #{v ∈ G | Spans use j v}

theorem crossing_bill (G : Finset V) (use : ℕ → V → Prop) (P : ℕ) :
    ∑ j ∈ range P, #{v ∈ G | use j v} ≤ #G + extra G use P := by
  have one (v : V) : #{j ∈ range P | use j v} ≤ 1 + #{j ∈ Ico 1 P | Spans use j v} := by
    let s := (range P).filter fun j => use j v
    by_cases h : s.Nonempty
    · let i := s.min' h
      have sub : s.erase i ⊆ (Ico 1 P).filter fun j => Spans use j v := by
        intro j hj
        obtain ⟨ne,m⟩ := mem_erase.mp hj
        have lt : i < j := lt_of_le_of_ne (s.min'_le j m) ne.symm
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp (mem_filter.mp m).1⟩,
          ⟨i,lt,(mem_filter.mp (s.min'_mem h)).2⟩,j,le_rfl,(mem_filter.mp m).2⟩
      have le := card_le_card sub
      rw [card_erase_of_mem (s.min'_mem h)] at le
      change #s ≤ _
      omega
    change #s ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]
  have le := sum_le_sum (s := G) fun v _ => one v
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
  simp only [extra,card_filter] at le ⊢
  rw [sum_comm, sum_comm (s := Ico 1 P)]
  exact le

theorem gaps (use : ℕ → V → Prop) (v : V) (i j : ℕ) (hi : use i v) (hj : use j v) :
    Ioc i j ⊆ (range (j+1)).filter (fun c => Spans use c v) := by
  intro c hc
  obtain ⟨l,r⟩ := mem_Ioc.mp hc
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨i,l,hi⟩,j,r,hj⟩

theorem free_crossing (G : Finset V) (use : ℕ → V → Prop) (P : ℕ)
    (only : ∀ i j v, i < P → j < P → use i v → use j v → i = j)
    (bounded : ∀ j v, use j v → j < P) : extra G use P = 0 := by
  apply sum_eq_zero
  intro c _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_,⟨i,l,h⟩,j,r,k⟩ := mem_filter.mp hv
  have := only i j v (bounded _ _ h) (bounded _ _ k) h k
  omega

theorem wire_stops (live keep : ℕ → V → Prop) (G : Finset V) (P : ℕ) :
    (∑ j ∈ range P, #{v ∈ G | live j v ∧ keep j v}) ≤
      #G + extra G (fun i v => live i v ∧ keep i v) P := by
  convert crossing_bill G (fun i v => live i v ∧ keep i v) P using 1
  exact sum_congr rfl fun i _ => congrArg card (by ext; simp)

theorem affine_reuse (G : Finset V) (P : ℕ) :
    (∑ _ ∈ range P, #G) = P*#G ∧
    extra G (fun i _ => i < P) P = (P-1)*#G := by
  have e (j) (hj : j ∈ Ico 1 P) :
      G.filter (Spans (fun i _ => i < P) j) = G := by
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    exact filter_true_of_mem fun _ _ => ⟨⟨0,by omega,by omega⟩,j,le_rfl,r⟩
  constructor
  · simp
  unfold extra
  rw [sum_congr rfl (fun j hj => congrArg card (e j hj))]
  simp

theorem vector_count (P q : ℕ) :
    Fintype.card (Fin P → Fin (2^q+1)) ≤ 2^((q+1)*P) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ]
  have : 0 < 2^q := by positivity
  omega

theorem scale_bills (N s q a M S X : ℕ) (positive : 1 ≤ N)
    (scale : s = 5*N ∨ (s-1)^10 < N^11 ∧ N^11 ≤ s^10)
    (qN : q = Nat.log 2 N) (width : s+N+2 ≤ 2^a)
    (rows : 2*((2*s+1)*a+4*s) ≤ M) (g : S ≤ s) (x : X ≤ 2*s) :
    8*(S+X)*q ≤ 7*M := by
  have low : N ≤ s := by
    rcases scale with h|h
    · omega
    by_contra! small
    have bound : s^10 < N^11 := (Nat.pow_lt_pow_left small (by decide : 10 ≠ 0)).trans_le
      (Nat.pow_le_pow_right positive (by decide))
    exact h.2.not_gt bound
  have hq : q ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^q ≤ N by rw [qN]; exact Nat.pow_log_le_self 2 (by omega)).trans (by omega))
  have bound := Nat.mul_le_mul (by omega : S+X ≤ 3*s) hq
  nlinarith

end RhoFloor.Track116
