module

public import RhoFloor.Frontier.Track77Product

@[expose] public section
namespace RhoFloor.Track77
open Track71 Finset

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
    {G : UGraph V} {X Y : Fin k → V} {c : Sym2 V → ℚ} {R : ℚ}

/-- A path decomposition of a transport plan with both margins R.
No prescribed entry on the diagonal is needed. -/
structure Transport (G : UGraph V) (X Y : Fin k → V) (c : Sym2 V → ℚ) (R : ℚ) where
  paths : ∀ i j, Routes G (X i) (Y j)
  pos : ∀ i j, ∀ p ∈ paths i j, 0 ≤ p.1
  row : ∀ i, ∑ j, mass (paths i j) = R
  col : ∀ j, ∑ i, mass (paths i j) = R
  cap : ∀ e ∈ edgeSet G, ∑ i, ∑ j, load e (paths i j) ≤ c e

/-- A restricted flow in the superposition. Each path stays in one
copy r, so an edge is indexed by the pair (r,e). Sink j is attached
to the port j-r in copy r. Both port budgets are checked as well. -/
structure CyclicFlow (G : UGraph V) (X Y : Fin k → V) (c : Sym2 V → ℚ) (R : ℚ) where
  paths : ∀ r i j : Fin k, Routes G (X i) (Y (j-r))
  pos : ∀ r i j, ∀ p ∈ paths r i j, 0 ≤ p.1
  delivery : ∀ i j, ∑ r, mass (paths r i j) = R/k
  source : ∀ r i, ∑ j, mass (paths r i j) = R/k
  sink : ∀ r j, ∑ i, mass (paths r i j) = R/k
  cap : ∀ r e, e ∈ edgeSet G → ∑ i, ∑ j, load e (paths r i j) ≤ c e/k

variable {x y : V}

def splitPaths (k : ℕ) (ps : Routes G x y) : Routes G x y :=
  ps.map (fun p => (p.1/k,p.2))

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem split_mass (ps : Routes G x y) : mass (splitPaths k ps) = mass ps / k := by
  induction ps with
  | nil => simp [splitPaths,mass]
  | cons p l ih =>
    obtain ⟨q,w⟩ := p
    change q/k + mass (splitPaths k l) = (q + mass l) / k
    rw [ih,add_div]

omit [Fintype V] [NeZero k] in
theorem split_load (e : Sym2 V) (ps : Routes G x y) :
    load e (splitPaths k ps) = load e ps / k := by
  induction ps with
  | nil => simp [splitPaths,load]
  | cons p l ih =>
    obtain ⟨q,w⟩ := p
    change q/k * w.edges.count e + load e (splitPaths k l) =
      (q * w.edges.count e + load e l) / k
    rw [ih,add_div,div_mul_eq_mul_div]

theorem cyclic_average (f : Fin k → ℚ) (j : Fin k) :
    ∑ r, f (j-r) / k = (∑ r, f r) / k := by
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact congrArg (· * (k:ℚ)⁻¹) (Equiv.sum_comp (Equiv.subLeft j) f)

def superpose (F : Transport G X Y c R) : CyclicFlow G X Y c R where
  paths r i j := splitPaths k (F.paths i (j-r))
  pos := by
    intro r i j p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact div_nonneg (F.pos i (j-r) z hz) (Nat.cast_nonneg _)
  delivery := by
    intro i j
    simp only [split_mass]
    exact (cyclic_average (fun t => mass (F.paths i t)) j).trans (by rw [F.row])
  source := by
    intro r i
    simp only [split_mass,div_eq_mul_inv,← Finset.sum_mul]
    exact congrArg (· * (k:ℚ)⁻¹) ((Equiv.sum_comp (Equiv.subRight r)
      (fun t => mass (F.paths i t))).trans (F.row i))
  sink := by
    intro r j
    simp only [split_mass,div_eq_mul_inv,← Finset.sum_mul,F.col]
  cap := by
    intro r e he
    simp only [split_load,div_eq_mul_inv,← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans _ (F.cap e he)
    exact le_of_eq (sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.subRight r)
      (fun t => load e (F.paths i t)))

theorem cyclic_collapse (F : Transport G X Y c R) :
    Nonempty (CyclicFlow G X Y c R) := ⟨superpose F⟩

theorem matched_rate (F : Transport G X Y c R) (hR : 0 < R) :
    ∃ P : CyclicFlow G X Y c R, ∀ i j, R/k / (∑ r, mass (P.paths r i j)) = 1 := by
  have hk : 0 < k := NeZero.pos _
  exact ⟨superpose F,fun i j => by rw [(superpose F).delivery,div_self (by positivity)]⟩

end RhoFloor.Track77
