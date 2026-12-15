module

public import RhoFloor.Frontier.Track81Graph

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

/-- Integer or rational thresholds are both allowed. -/
structure Scale (m n : ℚ) where
  k : ℕ
  r : ℚ
  τ : ℚ
  hm : 0 < m
  hn : 0 < n
  pos : 0 < r
  small : r ≤ 1
  large : 100000000 ≤ τ
  step : 2 * ((2*2^(k+1) : ℕ):ℚ) ≤ τ*r^3
  linear : τ*m ≤ n
  square : 2*τ^2*m^3 ≤ n^2

def tol : ℚ := 1/100000000

variable {m n : ℚ}

def Scale.power (g : Scale m n) := 2^(g.k+1)
def Scale.budget (g : Scale m n) := m^2 * (2*g.r)^g.power

theorem Scale.tpos (g : Scale m n) : 0 < g.τ := by linarith only [g.large]

variable {J I V : Type} [DecidableEq J]

def Controls (g : Scale m n) (B H : ℚ) {X : Type} (f : Cube J → X → ℚ) :=
  ∃ P : Potential J, Splits P ∧ P (initial J) ≤ B ∧
    ∀ s, 0 ≤ P (phase s) ∧ (P (phase s) < tol^g.power → ∀ x, |f s x| ≤ H)

def singles (J : Type) [DecidableEq J] : Tags J J where
  lab i := {i}
  act i S := toggle S i
  width i S := by rw [toggle_size]; split <;> omega
  loss i S := by rw [toggle_size]; split <;> omega
  fresh i S h := by simp [disjoint_singleton_right] at h; simp [toggle_size,h]
  eval s i S := by rw [phase_toggle,mul_comm]; simp [phase]

variable [Fintype J] [Fintype I] [DecidableEq I]

def deg [DecidableEq V] (a : J → V) (v : V) := pile a v (fun _ => 1)

omit [DecidableEq J] in
theorem deg_nn [DecidableEq V] (a : J → V) (v : V) : 0 ≤ deg a v :=
  pile_nn _ _ (fun _ => by norm_num)

omit [DecidableEq J] in
theorem deg_all [Fintype V] [DecidableEq V] (a : J → V) :
    ∑ v, deg a v = Fintype.card J := by simp [deg,pile_all]

private theorem single_load [DecidableEq V] (a : J → V) (v : V) (w : J → ℚ)
    (hw : ∀ i, |w i| ≤ 1) (j : J) {τ D : ℚ} (ht : 0 < τ) (hd : 0 ≤ D)
    (hv : a j = v → w j ≠ 0 → τ ≤ D) :
    τ * pile a v (fun i => if j ∈ (singles J).lab i then |w i| else 0) ≤ D := by
  have he : pile a v (fun i => if j ∈ (singles J).lab i then |w i| else 0) =
      if a j = v then |w j| else 0 := by
    unfold pile
    rw [sum_eq_single j]
    · simp [singles]
    · intro i _ hij; simp [singles,Ne.symm hij]
    simp
  rw [he]
  split
  · next h =>
    by_cases hz : w j = 0
    · simpa [hz] using hd
    exact (mul_le_of_le_one_right ht.le (hw j)).trans (hv h hz)
  simpa using hd

def cubicSum (a b c : J → I) (w : J → ℚ) (s : Cube J) (x : Cube I) :=
  ∑ i, w i * sign (s i) * (sign (x (a i)) * sign (x (b i)) * sign (x (c i)))

def joint (a b : J → I) (i : J) := (a i,b i)

theorem heavy_control (g : Scale (Fintype.card I) (Fintype.card J))
    (a b c : J → I) (w : J → ℚ) (hw : ∀ i, |w i| ≤ 1)
    (hh : ∀ i, w i ≠ 0 → g.τ ≤ deg (joint a b) (joint a b i)) :
    Controls g g.budget (2*tol*Fintype.card J) (cubicSum a b c w) := by
  let A := joint a b
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by exact_mod_cast g.hm)
  let B := joint c (fun _ => o)
  let M := (Fintype.card I : ℚ)
  let N := (Fintype.card J : ℚ)
  have hm : 0 < M := g.hm
  have hn : 0 < N := g.hn
  have ht := g.tpos
  let D (v : I × I) := N/M^2 + (if v.2 = o then g.τ else 0) + deg A v + deg B v
  have hv (v : I × I) : 0 < D v ∧ deg A v + deg B v ≤ D v ∧
      (v.2 = o → g.τ ≤ D v) := by
    have h₁ := deg_nn A v
    have h₂ := deg_nn B v
    have h₃ : 0 < N/M^2 := by positivity
    unfold D
    split <;> constructor <;> try linarith
    · exact ⟨by linarith,fun _ => by linarith⟩
    constructor
    · linarith
    intro; contradiction
  have hD (v) := (hv v).1
  have hs : Sparse (network A B w (singles J) D) g.power g.r := by
    refine network_sparse _ _ _ _ _ g.pos g.small ht g.step hD (fun v => ?_) ?_
    · exact (add_le_add (pile_mono A v fun i _ => hw i) (pile_mono B v fun i _ => hw i)).trans
        (hv v).2.1
    intro v j f hf
    apply single_load _ _ _ hw _ ht (hD v).le
    intro h hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · rw [← h]
      exact (hh j hj).trans ((le_add_of_nonneg_right (deg_nn B _)).trans (hv _).2.1)
    exact (hv v).2.2 (by rw [← h]; rfl)
  have vol : ∑ v, D v ≤ 4*N := by
    have e : (∑ v : I × I, if v.2 = o then g.τ else 0) = M*g.τ := by
      simp [Fintype.sum_prod_type,M]
    simp only [D,sum_add_distrib,deg_all,e,sum_const,card_univ,Fintype.card_prod,
      nsmul_eq_mul,Nat.cast_mul]
    change M*M*(N/M^2) + M*g.τ + N + N ≤ _
    rw [← sq,mul_div_cancel₀ _ (by positivity)]
    linarith only [show g.τ*M ≤ N from g.linear]
  obtain ⟨P,hp,hi,h⟩ := network_bound A B w (singles J) D (k := g.k) hs hD
    (show 0 < tol by norm_num [tol])
  refine ⟨P,hp,by simpa only [Scale.budget,Scale.power,Fintype.card_prod,Nat.cast_mul,sq] using hi,
    fun s => ⟨(h s).1,fun hlt x => ?_⟩⟩
  let y (v : I × I) := sign (x v.1) * sign (x v.2)
  have hq := (h s).2 hlt y (by intro v; simp [y,mul_pow,sign_square])
  have he : ∑ i, w i * phase s ((singles J).lab i) * (y (A i) * y (B i)) =
      cubicSum a b c w s x * sign (x o) := by
    rw [cubicSum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    simp [phase,singles,y,A,B,joint,mul_assoc]
  have hz : |sign (x o)| = 1 := by cases x o <;> norm_num [sign]
  rw [he,abs_mul,hz,mul_one] at hq
  change _ ≤ 2*tol*N
  linarith only [hq,mul_le_mul_of_nonneg_left vol (show 0 ≤ tol by norm_num [tol])]
