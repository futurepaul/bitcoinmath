module
public import RhoFloor.Frontier.Track113Suppression

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Track113 Finset Filter MeasureTheory
open scoped Classical ENNReal

def blockLength (n : ℕ) := 3*n+1

theorem coding_order (n l q : ℕ) (child : q ≤ l) :
    q < codeLength l ∧ (l < blockLength n → q < blockLength n) := by
  unfold codeLength blockLength; omega

theorem unambiguous_oracle (a : Row → ℕ) (sat : Rule) (r : Row)
    (bound : a r < 2^(4*r.1)) :
    ((∃! i : Fin (2^(4*r.1)), oracle a sat r i) ↔ sat r (trim r.1 (oracle a sat))) ∧
    (∀ i j, oracle a sat r i → oracle a sat r j → i = j) := by
  refine ⟨unique_address _ _ _ bound,fun i j x y => ?_⟩
  exact ((code_answer ..).mp x).1.trans ((code_answer ..).mp y).1.symm

theorem inactive_product (a : Row → ℕ) (s : Rule) (unused : Set Row)
    (off : ∀ r ∈ unused, ¬s r (trim r.1 (oracle a s))) (raw : Row → ℕ) :
    oracle a s = oracle (fun r => if r ∈ unused then raw r else a r) s := by
  rw [inactive_fiber]
  intro r yes
  exact (ite_eq_right (fun h => off r h yes)).symm

theorem question_budget (s M : ℕ) (hs : 0 < s) (h : ℕ) (cost : Fin M → Fin s → ℕ → ℕ)
    (root : ∀ x i, cost x i 0 ≤ s) (step : ∀ x i j, 5*cost x i (j+1) ≤ cost x i j) :
    (∑ x, ∑ i, ∑ j ∈ range h, cost x i j) ≤ 2*M*s^2 := by
  apply (sum_le_sum (fun x _ => sum_le_sum (fun i _ =>
    (expansion_budget s hs _ h (root x i) (step x i)).2.le))).trans
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem path_answer (search : Set Trace)
    (safe : ∀ t ∈ search, soundList t)
    (selected : (∃ t ∈ search, truth t) → ∃ t ∈ search, truth t ∧ coversMatches t) :
    (∃ t ∈ search, simulate t = some true) ↔ ∃ t ∈ search, truth t := by
  constructor
  · rintro ⟨t,m,e⟩
    rcases abort_sound t (safe _ m) with h|h
    · simp [e] at h
    exact ⟨t,m,(Option.some.inj (h.symm.trans e))⟩
  intro a
  obtain ⟨t,m,yes,ok⟩ := selected a
  exact ⟨t,m,(selected_complete t (safe _ m) ok).trans (congrArg some yes)⟩

def history {A : Type} (next : List A → A) : ℕ → List A
  | 0 => []
  | n+1 => let h := history next n; next h :: h

theorem history_eq {A : Type} (real sim : List A → A) (s : ℕ)
    (accurate : ∀ t < s, sim (history real t) = real (history real t)) :
    history sim s = history real s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [history,ih (fun i hi => accurate i (by omega)),accurate s (by omega)]

abbrev Names (s : ℕ) := Fin (2^(s+1))
abbrev Candidates (s n : ℕ) := Names s × (Fin (s^2) → Names s) × Fin (2^n) × Names s

theorem adaptive_enumeration (s n : ℕ) (h : n ≤ s) (p : 1 ≤ s) :
    Fintype.card (Candidates s n) ≤ 2^(7*s^3) := by
  simp only [Candidates,Names,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a := Nat.mul_le_mul_left s p
  have b := Nat.mul_le_mul_left (s*s) p
  nlinarith

def DNF {C T : Type} (read : T → Finset C) (want : T → C → Bool) (block : C → Bool) :=
  ∃ t, ∀ i ∈ read t, block i = want t i

theorem transcript_dnf {C T : Type} (read : T → Finset C) (want : T → C → Bool)
    (accept : (C → Bool) → Prop) (s : ℕ) (width : ∀ t, (read t).card ≤ 2*s)
    (complete : ∀ x, accept x → ∃ t, ∀ i ∈ read t, x i = want t i)
    (sound : ∀ x t, (∀ i ∈ read t, x i = want t i) → accept x) :
    (∀ x, accept x ↔ DNF read want x) ∧ ∀ t, (read t).card ≤ 2*s :=
  ⟨fun x => ⟨complete x,fun ⟨t,h⟩ => sound x t h⟩,width⟩

def collision (n s : ℕ) := (2:ℝ)^(s+1)*(2*(2:ℝ)^n*s^2)^(s^2) *
  (1/2:ℝ)^(4*blockLength n*s^2)

theorem raw_probability {r : ℕ} (n : ℕ) (length : Fin r → ℕ) (long : ∀ i, blockLength n ≤ length i)
    (target : Addresses length) :
    matchMass length target ≤ ((1/2:ℝ)^(4*blockLength n))^r := by
  let f := fun i (a : Fin (2^(4*length i))) =>
    if a = target i then 1/(2:ℝ)^(4*length i) else 0
  change ∑ a : Addresses length, ∏ i, f i (a i) ≤ _
  rw [← Fintype.prod_sum f]
  simp only [f,sum_ite_eq',mem_univ,ite_true]
  have h (i : Fin r) : 1/(2:ℝ)^(4*length i) ≤ (1/2:ℝ)^(4*blockLength n) := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (long i)))
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => by positivity : ∀ i ∈ univ, (0:ℝ) ≤ 1/2^(4*length i))
      (fun i _ => h i)

theorem raw_union {D A : Type} [Fintype D] [Fintype A] (n s : ℕ)
    (hd : Fintype.card D ≤ 2^(s+1)) (ha : Fintype.card A ≤ (2*2^n*s^2)^(s^2))
    (length : D → A → Fin (s^2) → ℕ) (long : ∀ d a i, blockLength n ≤ length d a i)
    (target : ∀ d a, Addresses (length d a)) :
    ∑ d, ∑ a, matchMass (length d a) (target d a) ≤ collision n s := by
  apply (sum_le_sum fun d _ => sum_le_sum fun a _ => raw_probability _ _ (long d a) (target d a)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,collision,← pow_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul hd ha

theorem collision_decay (n s : ℕ) (hn : 1 ≤ n) (hs : n ≤ s) (cap : s ≤ 2^n) :
    collision n s ≤ (1/2:ℝ)^n := by
  have a : (2:ℝ)*2^n*s^2 ≤ (2:ℝ)^(1+n+n*2) := by
    rw [pow_add,pow_add,pow_one,pow_mul]; gcongr; exact_mod_cast cap
  unfold collision
  rw [one_div,inv_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a (s^2)) (by positivity)) (by positivity))
  rw [← pow_mul,← pow_add,← pow_add,one_mul]
  apply pow_le_pow_right₀ (by norm_num)
  unfold blockLength
  nlinarith [Nat.mul_le_mul_right (s^2) (show 1+n+n*2+3 ≤ 4*(3*n+1) by omega)]

-- Each possible transcript restricts coordinates separately, even when the
-- next probe depends on the entire preceding transcript.
theorem transcript_product {I Z A : Type} (which : List A → I)
    (read : List A → Z → A) (answers : ℕ → A) (d : ℕ) (world : I → Z) :
    let path := history (fun h => read h (world (which h)))
    let fixed := history (fun h : List A => answers h.length)
    path d = fixed d ↔ ∀ i, ∀ t < d, which (fixed t) = i → read (fixed t) (world i) = answers t := by
  intro path fixed
  have len (n) : (fixed n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => change (fixed n).length + 1 = _; omega
  constructor
  · induction d with
    | zero => intros; omega
    | succ d ih =>
      intro eq i t ht e
      change read (path d) (world (which (path d))) :: path d =
        answers (fixed d).length :: fixed d at eq
      obtain ⟨left,right⟩ := List.cons.inj eq
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|lt
      · rw [right,e,len] at left; exact left
      exact ih right i t lt e
  intro h
  refine history_eq (fun l : List A => answers l.length) _ d ?_
  intro t ht
  change read (fixed t) (world (which (fixed t))) = answers (fixed t).length
  rw [len]
  exact h _ t ht rfl

theorem empty_row_coin {M : ℕ} (j : Fin M) (addr : Fin M → Fin M) (coin : Bool) :
    (∃ i, ∀ z, (decide (addr i = z) && !(decide (i = j) && coin)) = false) ↔ coin = true := by
  constructor
  · rintro ⟨i,h⟩
    simpa using (show coin = true from by
      have a := h (addr i); cases coin <;> simp_all)
  intro e
  exact ⟨j,by simp [e]⟩

end RhoFloor.Track117
