module

public import RhoFloor.Frontier.Track85Routing
public import RhoFloor.Frontier.Track85Heawood
public import RhoFloor.Frontier.Track85Plane
public import RhoFloor.Frontier.Track85Tutte

@[expose] public section
namespace RhoFloor.Track85

variable {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]

private theorem fraction {d k : ℕ} (h : d * B ≤ k * M) (hp : 0 < M) (hd : 0 < d) :
    (B:ℚ) / M ≤ (k:ℚ) / d := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
  exact_mod_cast h

theorem heawood_rate (C : (heawood.ports B M).LinearND A F) (hp : 0 < M) :
    (B:ℚ)/M ≤ 9/32 ∧ (9:ℚ)/32 < 9/28 ∧ (9:ℚ)/28 < 1/3 := by
  exact ⟨by simpa using fraction (heawood_bound C) hp (by decide), by norm_num⟩

theorem plane_rate (C : (plane.ports B M).LinearND A F) (hp : 0 < M) :
    (B:ℚ)/M ≤ 34/171 ∧ (34:ℚ)/171 < 1795/9018 ∧ (1795:ℚ)/9018 < 16/69 := by
  exact ⟨by simpa using fraction (plane_bound C) hp (by decide), by norm_num⟩

theorem tutte_rate (C : (tutte.ports B M).LinearND A F) (hp : 0 < M) :
    (B:ℚ)/M ≤ 11/89 ∧ (11:ℚ)/89 < 81/652 ∧ (81:ℚ)/652 < 1/8 := by
  refine ⟨?_,by norm_num⟩
  exact (fraction (tutte_bound C) hp (by decide)).trans (by norm_num)

theorem petersen_rate (C : (petersen.ports B M).LinearND A F) (hp : 0 < M) :
    (B:ℚ)/M ≤ 13/8 ∧ (13:ℚ)/8 < 48/29 ∧ (48:ℚ)/29 < 5/3 := by
  exact ⟨by simpa using fraction (petersen_bound C) hp (by decide), by norm_num⟩

theorem contracted_rate (C : (contracted.ports B M).LinearND A F) (hp : 0 < M) :
    (B:ℚ)/M ≤ 13/8 ∧ (13:ℚ)/8 < 48/29 ∧ (48:ℚ)/29 < 5/3 := by
  exact ⟨by simpa using fraction (contracted_bound C) hp (by decide), by norm_num⟩

theorem planar_rate (C : (planar.ports B M).LinearND A F) (hp : 0 < M) :
    (B:ℚ)/M ≤ 8/7 ∧ (16:ℚ)/14 = 8/7 ∧ (8:ℚ)/7 < 4/3 := by
  exact ⟨by simpa using fraction (planar_bound C) hp (by decide), by norm_num⟩

theorem tripartite_rate (C : (tripartite.ports B M).LinearND A F) (hp : 0 < M) :
    (B:ℚ)/M ≤ 3/2 ∧ (6:ℚ)/4 = 3/2 ∧ (3:ℚ)/2 < 2 := by
  exact ⟨by simpa using fraction (tripartite_bound C) hp (by decide), by norm_num⟩

end RhoFloor.Track85
