module

public import RhoFloor.Frontier.Track80Coils

/-! Intrinsic distances on induced coils and the four-point hyperbolicity defect. -/

@[expose] public section
namespace RhoFloor.Track80.Coil

open Walsh
variable {n L i j k d : ℕ} {v : ℕ → Bits n}

def dist (L i j : ℕ) := min (i-j+(j-i)) (L-(i-j+(j-i)))

/-- Walks stay in the induced vertex set, indexed by their positions in the cycle. -/
inductive Walk (L : ℕ) (v : ℕ → Bits n) : ℕ → ℕ → ℕ → Prop
  | stop {i : ℕ} : i < L → Walk L v i i 0
  | step {i k j d : ℕ} : i < L → hd (v i) (v k) = 1 → Walk L v k j d → Walk L v i j (d+1)

theorem ends (h : Walk L v i j d) : i < L ∧ j < L := by
  induction h with
  | stop h => exact ⟨h,h⟩
  | step h _ _ ih => exact ⟨h,ih.2⟩

private theorem lipschitz (hi : i < L) (hj : j < L) (hk : k < L) (e : edge L i k) :
    dist L i j ≤ dist L k j + 1 := by
  unfold edge at e
  unfold dist
  omega

theorem walk_lower (hL : 6 ≤ L) (hv : Induced L v) (h : Walk L v i j d) :
    dist L i j ≤ d := by
  induction h with
  | stop => simp [dist]
  | step hi he hw ih =>
    have := lipschitz hi (ends hw).2 (ends hw).1 ((adjacent hv hL hi (ends hw).1).mp he)
    omega

private theorem shorter (hL : 6 ≤ L) (hi : i < L) (hj : j < L) (hne : i ≠ j) :
    ∃ k < L, edge L i k ∧ dist L i j = dist L k j + 1 := by
  by_cases h : i < j
  · by_cases e : j-i ≤ L-(j-i)
    · exact ⟨i+1,by omega,Or.inl rfl,by unfold dist; omega⟩
    by_cases z : i = 0
    · exact ⟨L-1,by omega,by unfold edge; omega,by unfold dist; omega⟩
    exact ⟨i-1,by omega,by unfold edge; omega,by unfold dist; omega⟩
  by_cases e : i-j ≤ L-(i-j)
  · exact ⟨i-1,by omega,by unfold edge; omega,by unfold dist; omega⟩
  by_cases z : i+1 = L
  · exact ⟨0,by omega,by unfold edge; omega,by unfold dist; omega⟩
  exact ⟨i+1,by omega,Or.inl rfl,by unfold dist; omega⟩

theorem walk_exact (hL : 6 ≤ L) (hv : Induced L v) (hi : i < L) (hj : j < L) :
    Walk L v i j (dist L i j) := by
  generalize hd : dist L i j = d
  induction d generalizing i with
  | zero =>
    have : i = j := by unfold dist at hd; omega
    subst j; exact .stop hi
  | succ d ih =>
    have hne : i ≠ j := by rintro rfl; simp [dist] at hd
    obtain ⟨k,hk,e,h⟩ := shorter hL hi hj hne
    exact .step hi ((adjacent hv hL hi hk).mpr e) (ih hk (by omega))

def FourPoint (L D : ℕ) :=
  ∀ a b c d, a < L → b < L → c < L → d < L →
    dist L a b + dist L c d ≤
      max (dist L a c + dist L b d) (dist L a d + dist L b c) + D

/-- The four-point convention, in units of half an edge. -/
noncomputable def twiceDelta (L : ℕ) := sInf {D | FourPoint L D}

theorem defect_bound (L : ℕ) : FourPoint L (twiceDelta L) := by
  refine Nat.sInf_mem (s := {D | FourPoint L D}) ⟨2*L,?_⟩
  intro a b c d _ _ _ _
  have le (i j : ℕ) : dist L i j ≤ L := by unfold dist; omega
  have := le a b; have := le c d; omega

theorem four_quarters (h : 6 ≤ L) (he : Even L) : 2*(L/4) ≤ twiceDelta L := by
  obtain ⟨m,hm⟩ := he
  have e := defect_bound L 0 m (m/2) (m+m/2) (by omega) (by omega) (by omega) (by omega)
  unfold dist at e
  omega

theorem exponential (n : ℕ) (h : 3 ≤ n) :
    ∃ L, (∃ v : ℕ → Bits n, Induced L v) ∧ L = 6*2^((n-3)/2) ∧
      2*2^((n-3)/2) ≤ twiceDelta L := by
  refine ⟨_,all_coils n h,rfl,?_⟩
  have := Nat.two_pow_pos ((n-3)/2)
  have e := four_quarters (L := 6*2^((n-3)/2)) (by omega) ⟨3*2^((n-3)/2),by omega⟩
  omega

private theorem square_lower (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

theorem escape (C N : ℕ) :
    ∃ n ≥ N, ∃ L, (∃ v : ℕ → Bits n, Induced L v) ∧ 2*C*n < twiceDelta L := by
  let k := 4*C+N+4
  obtain ⟨L,h,_,e⟩ := exponential (3+2*k) (by omega)
  rw [show (3+2*k-3)/2 = k by omega] at e
  refine ⟨3+2*k,by omega,L,h,?_⟩
  have z := square_lower k (by omega)
  have hk : 4*C+4 ≤ k := by omega
  nlinarith

end RhoFloor.Track80.Coil
