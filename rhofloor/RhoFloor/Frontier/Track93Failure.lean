module

public import RhoFloor.Frontier.Track93Risk

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open scoped Classical
variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] {l t : ℕ}

def chance (p : Ω → Prop) := avg (fair Ω) fun w => flag (p w)

theorem chance_le {p q : Ω → Prop} (imp : ∀ w, p w → q w) : chance p ≤ chance q := by
  apply avg_mono fair_prob
  intro w
  by_cases h : p w
  · simp [flag,h,imp w h]
  simpa [flag,h] using flag_pos (q w)

theorem chance_or (p q : Ω → Prop) :
    chance (fun w => p w ∨ q w) ≤ chance p + chance q := by
  have e : chance p + chance q = avg (fair Ω) (fun w => flag (p w) + flag (q w)) := by
    simp [chance,avg,mul_add,sum_add_distrib]
  rw [e]
  apply avg_mono fair_prob
  intro w
  by_cases h : p w <;> by_cases g : q w <;> norm_num [flag,h,g]

theorem outside {p : Ω → Prop} (h : chance p < 1) : ∃ w, ¬p w := by
  by_contra! g
  have : chance p = 1 := by simpa [chance,avg,flag,g] using (fair_prob (X := Ω)).2
  exact h.ne this

theorem markov (f : Ω → ℝ) (pos : ∀ w, 0 ≤ f w) {r : ℝ} (hr : 0 < r) :
    chance (fun w => r < f w) ≤ avg (fair Ω) f / r := by
  rw [le_div_iff₀ hr]
  have e : chance (fun w => r < f w) * r =
      avg (fair Ω) (fun w => flag (r < f w) * r) := by
    simp [chance,avg,sum_mul,mul_assoc]
  rw [e]
  apply avg_mono fair_prob
  intro w
  by_cases h : r < f w
  · simpa [flag,h] using h.le
  simpa [flag,h] using pos w

theorem bad_fraction (s : Finset I) (hs : 0 < s.card) (p : I → Ω → Prop)
    {r : ℝ} (risk : ∀ i ∈ s, chance (p i) ≤ r) :
    chance (fun w => s.card < 2*(s.filter (fun i => p i w)).card) ≤ 2*r := by
  let f (w : Ω) := ((s.filter fun i => p i w).card:ℝ)
  have eq (w) : f w = ∑ i ∈ s, flag (p i w) := by simp [f,flag,sum_boole]
  have a : avg (fair Ω) f ≤ s.card*r := by
    simp_rw [avg,eq,mul_sum]
    rw [sum_comm]
    simpa [chance,avg] using sum_le_sum risk
  have h : (0:ℝ) < s.card := by exact_mod_cast hs
  apply le_trans _ ((markov f (by intro w; unfold f; positivity) (half_pos h)).trans
    ((div_le_iff₀ (half_pos h)).mpr (by linarith)))
  apply chance_le
  intro w hw
  rw [div_lt_iff₀ (by norm_num),mul_comm]
  unfold f
  exact_mod_cast hw

def LQ (Q : Lists l) (i : Fin l) := (Q i).val

theorem volume_failure (hl : 0 < l) (t : ℕ) :
    chance (fun Q : Lists l => ∃ j ∈ range (l+1),
      2^(j+t) < (univ.filter fun x => score (LQ Q) x ≤ j).card) ≤ ((l:ℝ)+1)/2^t := by
  let p (j : ℕ) (Q : Lists l) := 2^(j+t) < (univ.filter fun x => score (LQ Q) x ≤ j).card
  have h (j : ℕ) (hj : j ∈ range (l+1)) : chance (p j) ≤ (1:ℝ)/2^t := by
    let f (Q : Lists l) := ((univ.filter fun x => height (values Q x) ≤ j).card:ℝ)
    apply le_trans _ ((markov f (by intro Q; unfold f; positivity)
      (by positivity : (0:ℝ) < 2^(j+t))).trans ?_)
    · apply chance_le
      intro Q hQ
      unfold f
      exact_mod_cast hQ
    rw [show avg (fair (Lists l)) f = (2:ℝ)^j from count_mean hl _ (Nat.le_of_lt_succ (mem_range.mp hj)),pow_add]
    exact le_of_eq (by field_simp)
  simpa [div_eq_mul_inv,chance,p] using union_bound (range (l+1)) p (fun _ => (1:ℝ)/2^t) h

theorem long_zeroes (hl : 0 < l) (t : ℕ) (x : Cube l) :
    chance (fun Q : Lists l => t < l-score (LQ Q) x) ≤ (1:ℝ)/2^t := by
  by_cases e : t ≤ l
  · have b : chance (fun Q : Lists l => height (values Q x) ≤ l-t) = (2:ℝ)^(l-t)/2^l :=
      (single_fair hl x (fun w => flag (height w ≤ l-t))).trans (height_prob (Nat.sub_le ..))
    apply le_trans _ (b.le.trans ?_)
    · apply chance_le
      intro Q hQ
      change t < l-height (values Q x) at hQ; omega
    have r := pow_add (2:ℝ) (l-t) t
    rw [Nat.sub_add_cancel e] at r
    rw [r]; exact le_of_eq (by field_simp)
  have no (Q : Lists l) : ¬t < l-score (LQ Q) x := by omega
  simp [chance,avg,flag,no]

def flatRisk (l t : ℕ) :=
  (Fintype.card (Space (Fin l) × Cube l):ℝ) *
    (((2*l^2:ℕ):ℝ)^(2*l^2) / ((2:ℝ)^t)^(l^2))

theorem miss_failure (hl : 0 < l) (t : ℕ) :
    chance (fun Q : Lists l => ¬LocalHit (score (LQ Q)) t) ≤ flatRisk l t := by
  let p (i : Space (Fin l) × Cube l) (Q : Lists l) :=
    ∀ v ∈ i.1, l+t < score (LQ Q) (i.2+v) + dim i.1
  have h (i : Space (Fin l) × Cube l) (_ : i ∈ univ) :
      chance (p i) ≤ ((2*l^2:ℕ):ℝ)^(2*l^2) / ((2:ℝ)^t)^(l^2) := by
    obtain ⟨U,w⟩ := i
    have hd : dim U ≤ l := by simpa [dim] using U.finrank_le
    by_cases e : l-dim U+t ≤ l
    · let tr (v : U) := w+v.val
      have inj : Function.Injective tr := fun _ _ he => Subtype.ext (add_left_cancel he)
      have size : (univ.image tr).card = 2^(l-(l-dim U)) := by
        rw [card_image_of_injective _ inj,card_univ,Module.card_eq_pow_finrank (K := B),ZMod.card,
          Nat.sub_sub_self hd]
      apply le_trans _ (flat_tail hl e _ size)
      apply chance_le
      intro Q hQ x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      change l-dim U+t < score (LQ Q) (w+v.val)
      have h' : l+t < score (LQ Q) (w+v.val) + dim U := hQ v v.property
      omega
    have no (Q : Lists l) : ¬p (U,w) Q := by
      intro b
      have v : l+t < score (LQ Q) (w+0) + dim U := b 0 (zero_mem U)
      have := score_cap (LQ Q) (w+0)
      omega
    simp [chance,avg,flag,no]
    positivity
  apply le_trans _ ((union_bound univ p _ h).trans (by simp [flatRisk]))
  apply chance_le
  intro Q hQ
  unfold LocalHit at hQ
  push Not at hQ
  obtain ⟨U,w,h'⟩ := hQ
  exact ⟨(U,w),mem_univ _,h'⟩


end RhoFloor.Track93
