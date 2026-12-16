module
public import RhoFloor.Frontier.Track120Chains
public import RhoFloor.Frontier.Track120Forks

@[expose] public section
noncomputable section
namespace RhoFloor.Track120
open Track113 Track117 Finset

-- Certificates after singleton elimination. Labels are Laurent monomials.
def Shifted :=
  ∃ n k : ℕ, ∃ (x : Fin n → ℝ) (a : Fin k → Fin n → ℝ) (y : Fin k → ℝ),
    (∀ i, 0 < x i) ∧ (∀ j, ∑ i, a j i * x i = 0) ∧
    (∀ i, 0 ≤ ∑ j, y j * a j i) ∧ (∃ i, 0 < ∑ j, y j * a j i)

theorem shifted_exclusion : ¬Shifted := by
  rintro ⟨n,k,x,a,y,pos,zero,nn,i,hi⟩
  have h : 0 < ∑ i, (∑ j, y j*a j i)*x i :=
    sum_pos' (fun i _ => mul_nonneg (nn i) (pos i).le) ⟨i,mem_univ _,mul_pos hi (pos i)⟩
  simp only [sum_mul,mul_assoc] at h
  rw [sum_comm] at h
  simp only [← mul_sum,zero,mul_zero,sum_const_zero,lt_self_iff_false] at h

def PairEvidence :=
  Shifted ∨ ∃ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n ∧ (∀ i, 0 < x i) ∧
    (∑ i, x i) = 1 ∧ ∃ i, x i = 1 ∨ ∃ y : ℝ, 0 < y ∧ y < 1 ∧ x i*y = 1

theorem pair_exclusion : ¬PairEvidence := by
  rintro (e|⟨n,x,many,pos,unit,i,h⟩)
  · exact shifted_exclusion e
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr many
  obtain ⟨j,ne⟩ := exists_ne i
  have small : x i < 1 := by
    rw [← unit,← add_sum_erase _ _ (mem_univ i)]
    exact lt_add_of_pos_right _ (sum_pos (fun j _ => pos j)
      ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩⟩)
  rcases h with h|⟨y,yp,ys,m⟩
  · exact small.ne h
  nlinarith [pos i]

def StarEvidence (sym unit : Bool) :=
  (sym = false ∧ ∃ m, (m = 0x6118 ∨ m = 0x1861) ∧ ∃ F ∈ allViews (fork m), HasCycle F) ∨
  (sym = true ∧ unit = true ∧ ∃ n : ℕ, ∃ x : Fin n → ℕ, 2 ≤ n ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i = 1)

theorem star_exclusion (sym unit : Bool) : ¬StarEvidence sym unit := by
  rintro (⟨_,m,h,F,o,c⟩|⟨_,_,n,x,k,p,u⟩)
  · exact no_fork m h F o c
  have le := sum_le_sum (s := univ) (fun i _ => p i)
  rw [u,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
  omega

def Disconnected (s : Bool) := ∃ m, (m ∈ singleCuts ∨ m ∈ pairCuts) ∧ Cover s m Unit
def SignedPrice (v : ℕ) := Disconnected false ∨
  ∃ a b, a ≤ b+1 ∧ 2*b+5 ≤ 3*a ∧ volume a b 5 ≤ v

def threshold (s unit : Bool) := if s && !unit then 25 else 30

-- A reduced model. The exhaustive mapping of pair and star supports
-- to residual certificates is a separate finite enumeration.
def Reduced (s unit : Bool) (price : ℕ) :=
  Disconnected s ∨ (∃ m ∈ pairCuts, Cover s m Bool) ∨
  ∃ c e, 2*e+5 = 3*(5+c) ∧ volume (5+c) e 5 ≤ price ∧
    (c = 0 → ∃ p ∈ layouts5, Chain s p) ∧
    (c = 2 → PairEvidence ∨ ∃ p ∈ layouts5, Chain s p) ∧
    (c = 4 → (s = false ∨ unit = true) →
      PairEvidence ∨ StarEvidence s unit ∨ ∃ p ∈ layouts5, Chain s p)

theorem parity (c e : ℕ) (h : 2*e+5 = 3*(5+c)) :
    Even c ∧ 2*volume (5+c) e 5 = 30+5*c := by
  unfold volume
  exact ⟨⟨c/2,by omega⟩,by omega⟩

theorem signed_min (v : ℕ) (h : SignedPrice v) : 10 ≤ v := by
  rcases h with ⟨m,hm,p⟩|⟨a,b,x,y,z⟩
  · exact (no_product5 false hm p).elim
  exact (connected_cost 5 a b x y).trans z

theorem reduced_min (s u : Bool) (v : ℕ) (h : Reduced s u v) : threshold s u ≤ v := by
  rcases h with ⟨m,hm,p⟩|⟨m,hm,p⟩|⟨c,e,deg,le,h0,h2,h4⟩
  · exact (no_product5 s hm p).elim
  · exact (no_bridge5 s hm p).elim
  have no : ¬∃ p ∈ layouts5, Chain s p := by
    rintro ⟨p,o,t⟩
    exact no_chain s p o t
  have a : c ≠ 0 := fun eq => no (h0 eq)
  have b : c ≠ 2 := fun eq => no ((h2 eq).resolve_left pair_exclusion)
  have d (g : s = false ∨ u = true) : c ≠ 4 := fun eq =>
    no (((h4 eq g).resolve_left pair_exclusion).resolve_left (star_exclusion s u))
  obtain ⟨⟨k,hk⟩,t⟩ := parity c e deg
  unfold threshold
  split
  · omega
  next cond =>
    have h := d (by cases s <;> cases u <;> simp_all)
    omega

theorem price_transfer (signed positive dyadic unit : Set ℕ)
    (tree : volume 3 2 5 ∈ signed) (graph : volume 11 14 5 ∈ positive)
    (star : volume 9 11 5 ∈ dyadic) (binary : volume 11 14 5 ∈ unit)
    (c : ∀ v ∈ signed, SignedPrice v) (r : ∀ v ∈ positive, Reduced false false v)
    (q : ∀ v ∈ dyadic, Reduced true false v) (u : ∀ v ∈ unit, Reduced true true v) :
    IsLeast signed 10 ∧ IsLeast positive 30 ∧ IsLeast dyadic 25 ∧ IsLeast unit 30 ∧
      (30:ℚ)/10 = 3 ∧ (25:ℚ)/10 < 3 :=
  ⟨⟨tree,fun v hv => signed_min v (c v hv)⟩,⟨graph,fun v hv => reduced_min _ _ v (r v hv)⟩,
   ⟨star,fun v hv => reduced_min _ _ v (q v hv)⟩,⟨binary,fun v hv => reduced_min _ _ v (u v hv)⟩,
   by norm_num,by norm_num⟩

end RhoFloor.Track120
