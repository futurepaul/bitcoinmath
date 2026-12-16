module
public import RhoFloor.Frontier.Track112Cuts
public import RhoFloor.Frontier.Track112Depth
public import RhoFloor.Frontier.Track112Fibers

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

-- Quantitative version of the leading constant. The overhead includes
-- the whole library, minterms, replicated low gates and selectors.
theorem sharp_lookup (A B d L J P m : ℕ)
    (positive : 1 ≤ L)
    (pack : J*L ≤ B+L) (loss : m*(d-L) ≤ L)
    (rows : 8*m*d ≤ B)
    (extra : 2*m*d*(2*(A+B)+d+J*L*2^L+(3*P-2)*(2*B)+2*P+d) ≤ A*B) :
    m*d*(lookupCost A B d L J 1 + (3*P-2)*(2*B)+2*P+d) ≤ (m+2)*(A*B) := by
  have ld : m*d ≤ (m+1)*L := by
    rw [Nat.mul_sub] at loss
    rw [add_mul,one_mul]; omega
  have bound : m*d*J ≤ (m+1)*B + m*d := by
    apply Nat.le_of_mul_le_mul_right _ positive
    nlinarith [Nat.mul_le_mul_left (m*d) pack,Nat.mul_le_mul_right B ld]
  have finalStep := Nat.mul_le_mul_left A bound
  unfold lookupCost
  nlinarith [Nat.mul_le_mul_left A rows]

theorem sharp_dfs (t M a d header m : ℕ)
    (below : (m+1)*t*d ≤ m*M)
    (bits : a ≤ d)
    (slack : (m+1)*(d+6*t+header) < M) :
    coreLength t a header < M := by
  unfold coreLength
  apply Nat.lt_of_mul_lt_mul_left (a := m+1)
  nlinarith [Nat.mul_le_mul_left ((m+1)*(t+1)) bits]

theorem free_xor_price (P H L d s m : ℕ)
    (room : m*(6*P*(H+L)+3*P+d) < s) :
    m*(P*(2*(H+L)+H+1)+2*P+d) < s := by
  apply lt_of_le_of_lt _ room
  apply Nat.mul_le_mul_left
  nlinarith

theorem replication_slack (P B d M m : ℕ)
    (low : 12*m*d*P*B ≤ M) (sel : 2*m*d*(2*P+d) ≤ M) :
    m*d*((3*P-2)*(2*B)+2*P+d) ≤ M := by
  nlinarith [Nat.mul_le_mul_right (m*d*(2*B)) (Nat.sub_le (3*P) 2)]

theorem quarter_wire (H L J v d B M s : ℕ)
    (base : H*B = 2^v) (shift : v+10=d) (big : 10 ≤ v)
    (ladder : M = 2^d) (price : M ≤ 16*s*d)
    (pack : J*L ≤ B+L) (wide : 3*v ≤ 4*L)
    (extra : 2*v*(B*Nat.clog 2 B+J*(L+3)*2^L+H*(v+1)) ≤ 2^v) :
    B*Nat.clog 2 B+J*(L+3)*2^L+H*(J+v) < s := by
  have e : 3*v*J ≤ 4*B+3*v := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
    nlinarith [Nat.mul_le_mul_left (3*v) pack,Nat.mul_le_mul_right B wide]
  apply ten_bit_slack d v s _ shift big (by omega)
  nlinarith [Nat.mul_le_mul_left H e]

theorem cover_saving (Δ T W H d : ℕ) (save : Δ ≤ T*d)
    (pairs : 2^d ≤ H*T*2^(2*W)) :
    Δ ≤ T*(2*W+Nat.clog 2 (H*T)) := by
  have h := Nat.mul_le_mul_right (2^(2*W)) (Nat.le_pow_clog (by decide : 1 < 2) (H*T))
  rw [← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (pairs.trans h)
  exact save.trans (Nat.mul_le_mul_left _ (by omega))

theorem prefix_cost {X : Type} [AddCommGroup X] [Fintype X] [Nonempty X]
    (e l q : ℕ) (test : X → Bit) (deg : Degree e test) (occupied : ∃ x, test x ≠ 0)
    (shrink : #{x | test x ≠ 0}^100*2^(51*l) ≤ (Fintype.card X)^100*2^(49*q)) :
    51*l ≤ 100*e+49*q := by
  have low := degree_density e test deg occupied
  have count : 0 < #{x | test x ≠ 0} := by
    obtain ⟨x,hx⟩ := occupied
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have h := shrink.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low 100))
  rw [mul_pow,← pow_mul,mul_comm e,mul_comm (2^(100*e)),mul_assoc,← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_mul_le_mul_left h
    (pow_pos count _))

theorem extension_slots (s g B u b ε : ℕ)
    (cheap : s+ε*g ≤ ε*s) (bank : 2*ε*(2*B+1) ≤ s)
    (width : b ≤ 4*s*u) : b ≤ 8*ε*((s-g-2*B-1)*u) := by
  have h : s ≤ 2*ε*(s-g-2*B-1) := by
    rw [Nat.sub_sub,Nat.sub_sub,Nat.mul_sub]
    exact Nat.le_sub_of_add_le (by nlinarith)
  nlinarith [Nat.mul_le_mul_right u h]

end RhoFloor.Track112
