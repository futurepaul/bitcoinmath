module

public import RhoFloor.Frontier.Track83Randomness
public import RhoFloor.Frontier.Track73Schedule

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

variable {n : ℕ}

abbrev PathMask (n : ℕ) := Bits (n+1) × Bits n
abbrev PathOut (n : ℕ) := (F × Bits n × Bits n) × F

/-- Subtraction is XOR over this field. The two end terms and each inner
term receive one fresh pin. All path junctions are ternary XOR. -/
def pathCode (a b : F) (t : Bits n) (m : PathMask n) : PathOut n :=
  ((a+m.1 0, fun i => t i + m.2 i, fun i => m.1 i.succ - m.1 i.castSucc - m.2 i),
    b-m.1 (Fin.last n))

def parity (y : PathOut n) := y.1.1 + (∑ i, y.1.2.1 i) + (∑ i, y.1.2.2 i) + y.2

theorem path_decode (a b : F) (t : Bits n) (m : PathMask n) :
    parity (pathCode a b t m) = a + (∑ i, t i) + b := by
  have e := (Fin.sum_univ_succ m.1).symm.trans (Fin.sum_univ_castSucc m.1)
  simp only [pathCode,parity,sum_sub_distrib,sum_add_distrib]
  linear_combination e

private theorem path_free (a b : F) (t : Bits n) :
    Function.Bijective (fun m => (pathCode a b t m).1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨v,w⟩ ⟨v',w'⟩ h
    simp only [pathCode,Prod.mk.injEq,add_right_inj] at h
    obtain ⟨h₀,h₁,h₂⟩ := h
    have hw : w = w' := funext fun i => add_left_cancel (congrFun h₁ i)
    subst w'
    suffices hv : v = v' by rw [hv]
    funext i
    induction i using Fin.induction with
    | zero => exact h₀
    | succ j ih =>
      have e := congrFun h₂ j
      simpa only [ih,sub_left_inj] using e
  simp [PathMask,Bits,F,ZMod.card,pow_succ]
  ring

theorem path_fiber (a b : F) (t : Bits n) (y : PathOut n) :
    (∃! m, pathCode a b t m = y) ↔ parity y = a + (∑ i, t i) + b := by
  constructor
  · rintro ⟨m,rfl,_⟩
    exact path_decode _ _ _ _
  intro h
  obtain ⟨m,hm⟩ := (path_free a b t).2 y.1
  refine ⟨m,Prod.ext hm ?_,fun m' hm' => (path_free a b t).1 ((congrArg Prod.fst hm').trans hm.symm)⟩
  have e := (path_decode a b t m).trans h.symm
  dsimp only at hm
  rw [parity,parity,hm] at e
  exact add_left_cancel e

def uvCode (U V : Bits (n+2)) :=
  pathCode (U 0 * V 0) (U (Fin.last (n+1)) * V (Fin.last (n+1)))
    (fun i : Fin n => U i.castSucc.succ * V i.castSucc.succ)

theorem uv_fiber (U V : Bits (n+2)) (y : PathOut n) :
    (∃! m, uvCode U V m = y) ↔ parity y = ∑ i, U i * V i := by
  unfold uvCode
  rw [path_fiber, Fin.sum_univ_succ (fun i => U i * V i),
    Fin.sum_univ_castSucc (fun i : Fin (n+1) => U i.succ * V i.succ),add_assoc]
  rfl

theorem path_size (n : ℕ) :
    Fintype.card (PathMask n) = 2^(2*(n+2)-3) ∧
    Fintype.card (PathOut n) = 2^(2*(n+2)-2) := by
  simp only [PathMask,PathOut,Fintype.card_prod,Bits,Fintype.card_fun,Fintype.card_fin,F,
    ZMod.card,← pow_add]
  constructor
  · congr 1; omega
  rw [← pow_succ',← pow_succ]
  congr 1
  omega

theorem uv_stretch (r : ℕ) (hr : 2 ≤ r) :
    let n := 4*r
    let m := 2*n*r + n^2*(2*r-3)
    let N := n^2*(2*r-2)
    2*m = n^2*(n-5) ∧ 2*N = 2*m+n^2 ∧
    m^2 ≤ 2*(N-m)^3 ∧ (N-m)^3 ≤ 4*m^2 := by
  intro n m N
  have hn : 8 ≤ n := by unfold n; omega
  have e : 2*m = n^2*(n-5) := by
    unfold m n
    zify [show 3 ≤ 2*r by omega,show 5 ≤ 4*r by omega]
    ring
  have f : 2*N = 2*m+n^2 := by
    rw [e]
    unfold N n
    zify [show 2 ≤ 2*r by omega,show 5 ≤ 4*r by omega]
    ring
  have d : 2*(N-m) = n^2 := by omega
  have l : 3*n ≤ 8*(n-5) := by omega
  have w := Nat.pow_le_pow_left (Nat.mul_le_mul_left (n^2) l) 2
  have v := Nat.pow_le_pow_left (Nat.mul_le_mul_left (n^2) (Nat.sub_le n 5)) 2
  refine ⟨e,f,?_,?_⟩ <;> nlinarith only [w,v,congrArg (· ^ 2) e,congrArg (· ^ 3) d,
    Nat.zero_le (n^6)]

theorem stretch_ceiling {s L R : ℕ} (r : Fin L → ℕ) (hs : 0 < s)
    (hL : s < L) (_hr : 0 < R) (h : ∀ i, R ≤ r i) :
    let m := s + ∑ i, r i
    let N := ∑ i, (r i + 1)
    N = m+(L-s) ∧ N*R < (R+1)*m := by
  intro m N
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  have e : N = (∑ i, r i) + L := by simp [N,sum_add_distrib]
  unfold m
  rw [e]
  constructor
  · omega
  nlinarith

/-- A simulator from the disclosed bit and R coins covers every output
if the ideal output has full support. -/
theorem support_bound {R O : ℕ} (sim : F × Bits R → Bits O)
    (hs : Function.Surjective sim) : O ≤ R+1 := by
  have ht := Fintype.card_le_of_surjective sim hs
  simp only [Fintype.card_prod,Bits,Fintype.card_fun,Fintype.card_fin,F,ZMod.card,← pow_succ'] at ht
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
