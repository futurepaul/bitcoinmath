module
public import RhoFloor.Frontier.Track91Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

def off (r : ℕ) : Cube r →ₗ[B] Cube r where
  toFun x i := x i + ∑ j, x j
  map_add' x y := by funext i; simp only [Pi.add_apply,sum_add_distrib,add_add_add_comm]
  map_smul' c x := by funext i; simp [mul_add,Finset.mul_sum]

theorem slot_rank (r : ℕ) : dim (off r).range = 2*(r/2) := by
  have e := (off r).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at e
  change dim (off r).range + dim (off r).ker = r at e
  have h (x : Cube r) (hx : x ∈ (off r).ker) : x = fun _ => ∑ i, x i := by
    funext i
    exact (show ∀ a b : B, a+b=0 → a=b by decide) _ _ (congrFun (LinearMap.mem_ker.mp hx) i)
  rcases Nat.mod_two_eq_zero_or_one r with hr|hr
  · have hz : (off r).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      have he := h x hx
      have hu : (r : B) = 0 := by rw [← ZMod.natCast_mod r 2,hr,Nat.cast_zero]
      have hh := congrArg (fun y : Cube r => ∑ i, y i) he
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hu,zero_mul] at hh
      exact he.trans (by rw [hh]; rfl)
    rw [hz,show dim (⊥ : Space (Fin r)) = 0 from finrank_bot ..] at e
    omega
  have ho : (off r).ker = 1 := by
    refine le_antisymm (fun x hx => ?_) (one_le.mpr (LinearMap.mem_ker.mpr ?_))
    · rw [h x hx]; exact con le_rfl _
    funext i
    have hu : (r : B) = 1 := by rw [← ZMod.natCast_mod r 2,hr,Nat.cast_one]
    simp [off,hu]
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  rw [ho,show dim (1 : Space (Fin r)) = 1 from dim_one] at e
  omega

theorem mask_optimal {r n : ℕ} (a b : Fin n → Cube r)
    (h : ∀ i j, (if i=j then 0 else 1 : B) =
      ∑ k, (a k i * b k j + b k i * a k j)) : r/2 ≤ n := by
  let v : Fin n ⊕ Fin n → Cube r := Sum.elim a b
  have hr : (off r).range ≤ lin v := by
    rintro _ ⟨x,rfl⟩
    have he : off r x = ∑ j, x j • ∑ k, (b k j • a k + a k j • b k) := by
      funext i
      have ev {m : ℕ} (g : Fin m → Cube r) : (∑ j, g j) i = ∑ j, g j i :=
        Finset.sum_apply i univ (g : Fin m → Fin r → B)
      rw [ev]
      simp only [Pi.smul_apply,ev,Pi.add_apply,smul_eq_mul]
      have he (j : Fin r) : (∑ k, (b k j * a k i + a k j * b k i)) =
          (if i=j then 0 else 1 : B) := by
        rw [h i j]
        exact sum_congr rfl fun _ _ => congrArg₂ (· + ·) (mul_comm ..) (mul_comm ..)
      have hh (j : Fin r) : x j * (if i=j then 0 else 1) =
          (if i=j then x j else 0) + x j := by split <;> simp
      simp only [he,hh,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
      rfl
    rw [he]
    exact Submodule.sum_mem _ fun j _ => smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      add_mem (smul_mem _ _ (lin_mem v (.inl k))) (smul_mem _ _ (lin_mem v (.inr k))))
  have he : dim (off r).range ≤ Fintype.card (Fin n ⊕ Fin n) :=
    (finrank_mono hr).trans (lin_dim v)
  rw [slot_rank,Fintype.card_sum,Fintype.card_fin] at he
  omega

/-- Zero-based forms of the two masks at the q-th adjacent pair of slots. -/
def oddLeft (r : ℕ) (q : Fin (r/2)) (i : Fin r) : B :=
  if i.val = 2*q.val ∨ 2*q.val+2 ≤ i.val then 1 else 0

def oddRight (r : ℕ) (q : Fin (r/2)) (i : Fin r) : B :=
  if 2*q.val+1 ≤ i.val then 1 else 0

theorem slot_factorization (r : ℕ) (i j : Fin r) :
    (if i=j then 0 else 1 : B) =
      ∑ q, (oddLeft r q i * oddRight r q j + oddRight r q i * oddLeft r q j) := by
  have ordered (a b : Fin r) (h : a < b) :
      (∑ q, (oddLeft r q a * oddRight r q b + oddRight r q a * oddLeft r q b)) = 1 := by
    let p : Fin (r/2) := ⟨a.val/2,by omega⟩
    have hp : p.val = a.val/2 := rfl
    rw [Fintype.sum_eq_single p]
    · unfold oddLeft oddRight
      split_ifs <;> first | decide | omega
    intro q hq
    have he : q.val ≠ a.val/2 := fun e => hq (Fin.ext e)
    unfold oddLeft oddRight
    split_ifs <;> first | decide | omega
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.ne,ordered i j h]
  · subst j; rw [ite_eq_left rfl]
    exact (sum_eq_zero fun q _ => by rw [mul_comm (oddLeft r q i),twice]).symm
  rw [ite_eq_right h.ne',← ordered j i h]
  apply sum_congr rfl
  intro q _
  rw [mul_comm (oddLeft r q j),mul_comm (oddRight r q j),add_comm]

end RhoFloor.Track91
