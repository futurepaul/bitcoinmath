module

public import RhoFloor.Frontier.Track96Squares
public import RhoFloor.Frontier.Track96Blocks
public import RhoFloor.Frontier.Track96Triples
public import RhoFloor.Frontier.Track96Triangular

@[expose] public section
namespace RhoFloor.Track96

open Finset Matrix Track73
open scoped Matrix

theorem threshold (m N : ℕ) :
    (951301*m ≤ 256909*N ↔ ⌈951301*(m:ℚ)/256909⌉₊ ≤ N) ∧
    (1208210*m ≤ 256909*N ↔ m+⌈951301*(m:ℚ)/256909⌉₊ ≤ N) ∧
    (951301:ℚ)/256909 < 4 := by
  have he (n : ℕ) : 951301*m ≤ 256909*n ↔ ⌈951301*(m:ℚ)/256909⌉₊ ≤ n := by
    rw [Nat.ceil_le,div_le_iff₀ (by norm_num),mul_comm (n:ℚ)]
    norm_cast
  refine ⟨he N,?_,by norm_num⟩
  by_cases h : m ≤ N
  · have := he (N-m)
    omega
  omega

theorem genuine_sos {I : Type} [Fintype I] (F : Form I) (z : Vec I) :
    realQ F (Rat.castHom ℝ ∘ z) = (valQ F z : ℝ) := by
  have eq : F.1.map (Rat.castHom ℝ) *ᵥ (Rat.castHom ℝ ∘ z) =
      Rat.castHom ℝ ∘ (F.1 *ᵥ z) := by
    funext i
    exact ((Rat.castHom ℝ).map_mulVec F.1 z i).symm
  rw [realQ,eq,← RingHom.map_dotProduct,← RingHom.map_dotProduct]
  simp [valQ]

theorem linear_cut {I D : Type} [Fintype I] [DecidableEq I] {w : I → ℕ}
    {F : Eval I D} (h : Formula w F) (hp : 1 < ∑ i, w i)
    (η : ℚ) (he : 24 ≤ η*Fintype.card I)
    (hc : ((∑ i, w i) : ℚ) ≤ (2-η)*Fintype.card I) : Avoid F := by
  have ht : ((∑ i, w i) : ℚ)+24 ≤ 2*Fintype.card I := by linarith
  have ha : (∑ i, w i)+24 ≤ 2*Fintype.card I := by exact_mod_cast ht
  exact centroid_hole h hp (by omega)

theorem triangle_sum (n d : ℕ) (hn : d ≤ n) :
    2*(n*∑ i ∈ range n, min (i+1) d) + n*d*(d-1) = 2*d*n^2 := by
  have hbase (k : ℕ) : 2*(∑ i ∈ range k, min (i+1) k) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,min_self,sum_congr (s₂ := range k) (g := fun i => min (i+1) k)
        rfl (by intro i hi; rw [mem_range] at hi; omega)]
      linarith
  have aux : 2*(∑ i ∈ range n, min (i+1) d)+d*(d-1) = 2*d*n := by
    induction n,hn using Nat.le_induction with
    | base =>
      rw [hbase]
      cases d with
      | zero => simp
      | succ d => simp only [Nat.succ_sub_one]; ring
    | succ n hn ih =>
      rw [sum_range_succ,min_eq_right (by omega)]
      linarith
  linarith only [congrArg (n*·) aux]

def minimumTest (a b c x : ℚ) (n : ℕ) :=
  (n:ℚ) ≤ 1000000*(a*x^2+b*x+c) ∧ 1000000*(a*x^2+b*x+c) < n+1

def margins (t X Y x y : ℚ) (u v : ℕ) :=
  let b := tail t
  let r := cross t
  let d := -fee-loss t
  minimumTest (X*rate) (X*(d-r^2/b)) 1 x u ∧
  minimumTest (rate*b*Y) (rate*p₀+Y*(b*d-r^2)) (d*p₀) y v

theorem fast_margins :
    margins (804/1000) 1 1 (17/100) (17/100) 58165 108334 ∧
    margins (804/1000) (735/1000) 1 (3968889291929/10550189706000)
      (2573896629929/10550189706000) 10485 87 := by
  norm_num [margins,minimumTest,loss,cross,tail,rate,fee,t₀,p₀]

theorem slow_margins :
    margins (68/100) 1 (265/1000) (24/100) (17/100) 16348 296837 ∧
    margins (545/1000) 1 (265/1000) (11042598688493/34059267060000) (24/100) 24 4478 := by
  norm_num [margins,minimumTest,loss,cross,tail,rate,fee,t₀,p₀]
