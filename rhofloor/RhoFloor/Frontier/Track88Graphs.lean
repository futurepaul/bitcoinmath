module

public import RhoFloor.Frontier.Track88Local

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {a n h : ℕ}

abbrev Pairs (a : ℕ) := ↥(powersetCard 2 (univ : Finset (Fin a)))

def homogeneous (c : Pairs a → F) (x : Cube a) : F :=
  ∑ s, c s * ∏ i ∈ s.val, x i

theorem homogeneous_degree (c : Pairs a → F) : Deg 2 (homogeneous c) := by
  refine Deg.sum univ (fun s (x : Cube a) => c s * ∏ i ∈ s.val, x i) fun s _ => ?_
  have e := (Deg.const (V := Cube a) (c s) 0).mul
    (product_degree s.val (fun i x => x i) (fun i => Deg.coord i))
  simpa [(mem_powersetCard.mp s.property).2] using e

theorem recover_pair (c : Pairs a → F) (s : Pairs a) :
    homogeneous c (fun i => if i ∈ s.val then 1 else 0) = c s := by
  unfold homogeneous
  rw [sum_eq_single s]
  · rw [prod_eq_one (fun i hi => ite_eq_left hi),mul_one]
  · intro t _ h
    have hn : ¬ t.val ⊆ s.val := fun sub => h (Subtype.ext (eq_of_subset_of_card_le sub
      (by rw [(mem_powersetCard.mp s.property).2,(mem_powersetCard.mp t.property).2])))
    obtain ⟨i,hi,hn⟩ := not_subset.mp hn
    rw [prod_eq_zero hi (ite_eq_right hn),mul_zero]
  · simp

def mqGraph (c : Fin n → Pairs a → F) (x : Cube a × Cube n) :=
  ∀ i, x.2 i = homogeneous (c i) x.1

theorem graph_injection : Function.Injective (mqGraph (a := a) (n := n)) := by
  intro c b he
  funext j s
  let x : Cube a := fun i => if i ∈ s.val then 1 else 0
  have h : mqGraph c (x,fun i => homogeneous (c i) x) := fun _ => rfl
  rw [he] at h
  simpa [x,recover_pair] using h j

abbrev TranscriptCode (n h : ℕ) :=
  (Fin h → Bool → Cube (n+h+1)) × Cube (1+n+h) × (Pairs (n+h) → F)

def graphBits (n h : ℕ) := 2*h*(n+h+1) + (1+n+h+(n+h).choose 2)

theorem graph_count (a b h : ℕ)
    (decode : TranscriptCode (a+b) h → (Cube a × Cube b → Prop))
    (all : ∀ c, ∃ w, decode w = mqGraph c) :
    b*a.choose 2 ≤ graphBits (a+b) h := by
  choose enc he using all
  have hin : Function.Injective enc := fun c b eq =>
    graph_injection ((he c).symm.trans ((congrArg decode eq).trans (he b)))
  have k := Fintype.card_le_of_injective enc hin
  have pc (u : ℕ) : Fintype.card (Pairs u) = u.choose 2 := by
    simp [Pairs]
  have hc : Fintype.card (TranscriptCode (a+b) h) = 2^graphBits (a+b) h := by
    simp only [TranscriptCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,pc,Cube,F,ZMod.card,← pow_mul,← pow_add]
    congr 1
    unfold graphBits
    ring
  rw [hc,Fintype.card_fun,Fintype.card_fun,pc,Fintype.card_fin,← pow_mul,
    Nat.mul_comm _ b,show Fintype.card F = 2 by decide] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

theorem graph_growth (hn : 2048 ≤ n) (ha : a = n/2)
    (enough : (n-a)*a.choose 2 ≤ graphBits n h) : n^3 ≤ 2048*h^2 := by
  have h1 : n ≤ 3*a := by omega
  have h2 : n ≤ 3*(a-1) := by omega
  have h3 : n ≤ 2*(n-a) := by omega
  have h4 : n*n ≤ 32*a.choose 2 := by
    have e := Nat.choose_two_right a
    have z := Nat.mul_le_mul h1 h2
    rw [e]
    have l : n*n ≤ 9*(a*(a-1)) := by nlinarith
    have q : 100 ≤ n*n := by nlinarith
    omega
  have h5 : n^3 ≤ 64*((n-a)*a.choose 2) := by
    nlinarith [Nat.mul_le_mul h3 h4]
  have q : (n+h).choose 2 ≤ (n+h)^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  unfold graphBits at enough
  nlinarith [Nat.mul_le_mul_right (n^2) hn, Nat.mul_le_mul_left n hn,
    sq_nonneg (n-h : ℤ)]

end RhoFloor.Track88
