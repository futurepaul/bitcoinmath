module
public import RhoFloor.Frontier.Track107Trails

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [AddCommGroup K] [Fintype K]
    {l H T W q : ℕ}

abbrev Twin (F : Type) (l : ℕ) := Bool → Fin (l^2) → F

-- A legal witness names distinct edges and disjoint pairs of their endpoints.
-- Empty events account for candidate index sequences with repeated edges.
def recorded (π : F →+ K) (t : ℕ) (event : Finset (Twin F l)) :=
  event = ∅ ∨ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J),
    Fintype.card I ≤ l^2 ∧ Fintype.card J = t ∧ ∃ (x : I ↪ F) (m : J × Bool ↪ I × Bool),
    ∀ z ∈ event, ∀ j, hashed π (z (m (j,false)).2) (x (m (j,false)).1) =
      hashed π (z (m (j,true)).2) (x (m (j,true)).1)

theorem recorded_mass (π : F →+ K) (onto : Function.Surjective π)
    (t : ℕ) (event : Finset (Twin F l)) (info : recorded π t event) :
    Fintype.card K^t * #event ≤ Fintype.card (Twin F l) := by
  rcases info with rfl|⟨I,J,fi,fj,size,rfl,x,m,agree⟩
  · simp
  have e := endpoint_matches (n := l^2) π onto x size m
  exact (Nat.mul_le_mul_left _ (card_le_card (fun z hz => mem_filter.mpr
    ⟨mem_univ _,agree z hz⟩))).trans e.le

abbrev Shape (l : ℕ) := Fin l → Fin (l-2)
abbrev Starts (s : Shape l) (q : ℕ) := ∀ i, Bool × (Fin ((s i).val+2) → Fin q)

theorem closed_lists (π : F →+ K) (onto : Function.Surjective π)
    (shape : Shape l) (family : Starts shape q → Finset (Twin F l))
    (ok : ∀ a, recorded π (∑ i, ((shape i).val+2)) (family a)) :
    (∏ i, Fintype.card K^((shape i).val+2)) * #(univ.biUnion family) ≤
      (∏ i, 2*q^((shape i).val+2))*Fintype.card (Twin F l) := by
  rw [prod_pow_eq_pow_sum]
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_card_nsmul univ _ _ (fun i _ => recorded_mass π onto _ _ (ok i))).trans
  rw [card_univ,smul_eq_mul,Fintype.card_pi]
  simp

theorem chunk_events (π : F →+ K) (onto : Function.Surjective π)
    (trail : Bool × (Fin l → Fin q) → Finset (Twin F l))
    (closed : ∀ s : Shape l, Starts s q → Finset (Twin F l))
    (valid : ∀ a, recorded π (l-1) (trail a))
    (loops : ∀ s a, recorded π (∑ i, ((s i).val+2)) (closed s a))
    (pos : 0 < l) (small : 4*q ≤ Fintype.card K)
    (room : 8*Fintype.card K*(H*T) ≤ 2^l) :
    H*T*(#(univ.biUnion trail)+#(univ.biUnion fun s => univ.biUnion (closed s))) <
      Fintype.card (Twin F l) := by
  have p : 1 ≤ Fintype.card K := Fintype.card_pos
  have a := trail_union l q (Fintype.card K) pos trail
    (fun i => recorded_mass π onto (l-1) (trail i) (valid i))
  have b := packing_union l q (Fintype.card K) p small (fun s => univ.biUnion (closed s))
    (fun s => closed_lists π onto s (closed s) (loops s))
  exact additive_probability (Fintype.card K) l (H*T) q p small room _ _ a b

-- The graph interface consists of the two witness enumerations, cycle
-- extraction and the deterministic implications of their absence. Neither
-- a probability bound nor independence of the resulting labels is assumed.
theorem finite_additive (π : F →+ K) (onto : Function.Surjective π)
    (edge : Fin H × Fin T → Fin q ↪ F)
    (trail : Fin H × Fin T → Bool × (Fin l → Fin q) → Finset (Twin F l))
    (closed : Fin H × Fin T → ∀ s : Shape l, Starts s q → Finset (Twin F l))
    (valid : ∀ j a, recorded π (l-1) (trail j a))
    (loops : ∀ j s a, recorded π (∑ i, ((s i).val+2)) (closed j s a))
    (cycles : Twin F l → Fin H × Fin T → Finset (Finset (Fin q)))
    (short : ∀ j z, z ∉ univ.biUnion (trail j) → ∀ C ∈ cycles z j, C.Nonempty ∧ #C < l)
    (few : ∀ j z, (∀ C ∈ cycles z j, #C < l) → z ∉ univ.biUnion (fun s => univ.biUnion (closed j s)) →
      ∀ P, packing (cycles z j) P → #P < l)
    (pos : 0 < l) (fit : l^2 ≤ q) (small : 4*q ≤ Fintype.card K)
    (room : 8*Fintype.card K*(H*T) ≤ 2^l)
    (Δ : ℕ) (saving : Δ ≤ q*T)
    (labels : Fin H → Fin T → Endpoint W → Finset (Fin q → Bit)) :
    let h := fun (z : Twin F l) j i b => hashed π (z b) (edge j i)
    (∀ j z S, S ⊆ univ → ¬forest (h z j) S → ∃ C ∈ cycles z j, C ⊆ S) →
    (∀ z, Covers (fun i j => edgeXor (h z (i,j))) labels (2^(q*T-Δ))) →
    Δ ≤ T*(2*W+l^2+Nat.clog 2 (H*T)) := by
  intro h extract cover
  let long := fun j => univ.biUnion (trail j)
  let packed := fun j => univ.biUnion (fun s => univ.biUnion (closed j s))
  have rare (j) : Fintype.card (Fin H × Fin T)*(#(long j)+#(packed j)) <
      Fintype.card (Twin F l) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact chunk_events π onto (trail j) (closed j) (valid j) (loops j) pos small room
  obtain ⟨z,hz⟩ := common_forest l h univ long packed rare cycles short extract few
  apply additive_cover fit saving _ labels _ (cover z)
  intro i j
  obtain ⟨S,_,ok,card⟩ := hz (i,j)
  exact ⟨S,ok,by simpa using card⟩

end RhoFloor.Track107
