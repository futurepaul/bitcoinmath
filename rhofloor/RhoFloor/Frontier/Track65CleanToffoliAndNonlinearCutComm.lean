module
public import RhoFloor.Frontier.Track65Bennett
public import RhoFloor.Frontier.Track65Routing

@[expose] public section
namespace RhoFloor.Track65
open Track59

/-- Normalizing by positive congestion gives a ceiling independent of the cut family. -/
theorem expander_ratio {V : Type} [DecidableEq V] [Fintype V]
    (C : WeightedCutFamily V) (G : Graph V) (F : Data V → Data V)
    (phi : ℝ) (hp : 0 < phi) (hc : 0 < maxEdgeCongestion C G)
    (h : ∀ S : Finset V, phi * (min S.card Sᶜ.card : ℕ) ≤ boundary G S) :
    cutCommPotential C F / maxEdgeCongestion C G ≤ 2 * G.card / phi := by
  rw [div_le_div_iff₀ hc hp]
  exact nonlinear_cutComm_expander_ceiling C G F phi hp.le h
end RhoFloor.Track65
