module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

open Filter

theorem neighbor_caps (m overhead B h D u v seed : ℕ)
    (large : m < u+B) (width : seed ≤ m+overhead) (rank : u+v ≤ seed+h)
    (deg : 1 ≤ D) (cut : D*h+2*B+overhead ≤ m) :
    v ≤ h+B+overhead ∧ v+B ≤ m := by
  have := Nat.mul_le_mul_right h deg
  omega

theorem joint_neighbors {I : Type} (S : Finset I) (r : I → ℕ) (D h B L m : ℕ)
    (degree : S.card ≤ D) (cap : ∀ i ∈ S, r i ≤ h+B)
    (slack : D*h+D*B+L ≤ m) :
    (∑ i ∈ S, r i)+L ≤ m := by
  have h₁ : (∑ i ∈ S, r i) ≤ S.card*(h+B) := by simpa using sum_le_sum cap
  rw [← Nat.mul_add] at slack
  exact (Nat.add_le_add_right (h₁.trans (Nat.mul_le_mul_right _ degree)) _).trans slack

theorem overlap_keys (D h p : ℕ) (s : Finset (Fin p)) (cap : s.card ≤ D) :
    Fintype.card (s → Cube h) ≤ 2^(D*h) ∧ s.powerset.card ≤ 2^D := by
  simp only [Fintype.card_fun,Fintype.card_coe,card_powerset,Cube,Bit,ZMod.card,Fintype.card_fin]
  rw [← pow_mul,mul_comm h]
  exact ⟨Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ cap),
    Nat.pow_le_pow_right (by decide) cap⟩

theorem multitape_cutoff (m a b p : ℕ)
    (dict : a+(p+3)*Nat.clog 2 m ≤ m)
    (keys : b+(p+3)*Nat.clog 2 m ≤ m) (large : 2 ≤ m) :
    m^p*(1+2^a+2^b) ≤ 2^(m-Nat.clog 2 m) := by
  let l := Nat.clog 2 m
  have base : m ≤ 2^l := Nat.le_pow_clog (by decide) _
  have h : 1 ≤ l := Nat.pos_of_ne_zero fun e => by rw [e,pow_zero] at base; omega
  have d : max a b+p*l+2 ≤ m-l := by
    change a+(p+3)*l ≤ m at dict
    change b+(p+3)*l ≤ m at keys
    rw [add_mul] at dict keys
    omega
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left a b)
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right a b)
  have z : 1 ≤ 2^max a b := one_le_pow₀ (by decide)
  calc
    _ ≤ (2^l)^p*(2^max a b*4) := Nat.mul_le_mul (Nat.pow_le_pow_left base _) (by omega)
    _ = 2^(max a b+p*l+2) := by rw [pow_add,pow_add,mul_comm p l,pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) d

theorem hard_paths {Path : Type} (yes : ℕ → Prop) (accept model : ℕ → Path → Prop)
    (cost : ℕ → Path → ℕ) (bound : ℕ → ℕ) (fast : Set (ℕ → Prop))
    (simulation : (fun m => ∃ p, accept m p ∧ model m p ∧ cost m p ≤ bound m) ∈ fast)
    (sound : ∀ m p, accept m p → yes m)
    (hierarchy : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∃ᶠ m in atTop, yes m ∧ ∀ p, accept m p → model m p → bound m < cost m p := by
  by_contra h
  apply hierarchy _ simulation
  filter_upwards [not_frequently.mp h] with m fail
  constructor
  · intro good
    by_contra! bad
    exact fail ⟨good,bad⟩
  rintro ⟨p,a,_⟩
  exact sound m p a

theorem capped_rank {Path : Type} (yes : ℕ → Prop) (accept model : ℕ → Path → Prop)
    (h : ℕ → Path → ℕ) (D B : ℕ) (fast : Set (ℕ → Prop))
    (simulation : (fun m => ∃ p, accept m p ∧ model m p ∧ D*h m p+B*Nat.clog 2 m ≤ m) ∈ fast)
    (sound : ∀ m p, accept m p → yes m)
    (hierarchy : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∃ᶠ m in atTop, yes m ∧ ∀ p, accept m p → model m p → m < D*h m p+B*Nat.clog 2 m :=
  hard_paths yes accept model (fun m p => D*h m p+B*Nat.clog 2 m) id fast simulation sound hierarchy

theorem five_overlap : (5:ℚ)*(18/100) < 1 ∧ (1-18/100:ℚ)*28371/23210 > 1 := by norm_num

end
end RhoFloor.Track115
