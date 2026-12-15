module

public import RhoFloor.Frontier.Track86Atlas

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

open Track73.Atlas Track81
variable {I K J : Type}

def colour (g : I → K) (c : Cube I) (z : Cube K) : Cube I := fun i => z (g i) ^^ c i

def Bipartite (g : I → K) (c : Cube I) (r : Record) (a p q d : I) :=
  r ∈ zeroCore.filter planeOK ∧ g p = g q ∧ (c p ^^ c q) = (face r.t).flip ∧
  g a ≠ g p ∧ g a ≠ g d ∧ g p ≠ g d

def wired (r : Record) (a p q d : I) (x : Cube I) :=
  table r.t (place (face r.t) (x a) (x p) (x q) (x d))

theorem restriction {g : I → K} {c : Cube I} {r : Record} {a p q d : I}
    (h : Bipartite g c r a p q d) (z : Cube K) :
    let x := colour g c z
    wired r a p q d x = (restricted r.t false false false ^^ x a ^^ x p ^^ x d) := by
  intro x
  have e : x q = (x p ^^ (face r.t).flip) := by
    simp [x,colour,← h.2.1,← h.2.2.1,← Bool.xor_assoc]
  unfold wired
  rw [e]; exact plane_xor r h.1 _ _ _

variable [Fintype K] [DecidableEq K]

theorem annihilate {g : I → K} {c : Cube I} {r : Record} {a p q d : I}
    (h : Bipartite g c r a p q d) (y : Bool) {Q : Cube I → ℚ} (hq : Degree 2 Q) :
    ∑ z : Cube K, sign (wired r a p q d (colour g c z) ^^ y) * Q (colour g c z) = 0 := by
  classical
  induction hq with
  | add _ _ ih il => simp only [mul_add,sum_add_distrib,ih,il,add_zero]
  | small S f hs he =>
    obtain ⟨ha,hb,hp⟩ := h.2.2.2
    have ht : (S.image g).card < #{g a,g p,g d} := by
      simpa [ha,hb,hp] using (lt_of_le_of_lt (card_image_le.trans hs) (by decide : 2 < 3))
    obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card ht
    let F (z : Cube K) := sign (wired r a p q d (colour g c z) ^^ y) * f (colour g c z)
    have hf (z) : F (reflectBit k z) = -F z := by
      have ef : f (colour g c (reflectBit k z)) = f (colour g c z) := by
        apply he
        intro i hi
        have hi' : g i ≠ k := fun e => hn (mem_image.mpr ⟨i,hi,e⟩)
        unfold colour; rw [show reflectBit k z (g i) = z (g i) from ite_eq_right hi']
      have ec (i : I) : sign (colour g c (reflectBit k z) i) =
          if g i = k then -sign (colour g c z i) else sign (colour g c z i) := by
        unfold colour
        rw [show reflectBit k z (g i) = if g i = k then !z (g i) else z (g i) from rfl]
        split
        · cases z (g i) <;> cases c i <;> norm_num [sign]
        rfl
      simp only [F,ef,restriction h,spin_xor,ec]
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> simp [ha,hb,hp,Ne.symm ha,Ne.symm hb,Ne.symm hp]
    have hv := Equiv.sum_comp (reflectBit k) F
    simp only [hf,sum_neg_distrib] at hv
    change ∑ z, F z = 0
    linarith

theorem bipartite_barrier [Fintype J] (g : I → K) (c : Cube I) (r : J → Record)
    (a p q d : J → I) (h : ∀ j, Bipartite g c (r j) (a j) (p j) (q j) (d j))
    (y : Cube J) (Q : J → Cube I → ℚ) (hq : ∀ j, Degree 2 (Q j)) :
    let F := fun x => ∑ j, sign (wired (r j) (a j) (p j) (q j) (d j) x ^^ y j) * Q j x
    (∑ z, F (colour g c z)) = 0 ∧ ¬∀ x, 1 ≤ F x := by
  intro F
  have hs : ∑ z, F (colour g c z) = 0 := by
    unfold F
    rw [sum_comm]
    exact sum_eq_zero fun j _ => annihilate (h j) (y j) (hq j)
  refine ⟨hs,fun hn => ?_⟩
  have ht := sum_le_sum (s := univ) fun z _ => hn (colour g c z)
  rw [hs,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  exact not_lt.mpr ht (by positivity)
