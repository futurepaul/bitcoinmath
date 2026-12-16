module
public import RhoFloor.Frontier.Track112Diagonal
public import RhoFloor.Frontier.Track112Forcing

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

-- A topological schedule with one occurrence for each remaining use.
-- Oracle arity contributes to the price even if the gate repeats a wire.
inductive Priced {X : Type} (A : Oracle) (out : Column X) : List (Column X) → ℕ → Prop where
  | done : Priced A out [out] 0
  | shuffle {p q s} : p.Perm q → Priced A out q s → Priced A out p s
  | fork {u p s} : Priced A out (u::u::p) s → Priced A out (u::p) s
  | binary {p q s} (c : Fin 17) (binaryCode : c.val < 16) (len : p.length = 2) :
      Priced A out (emit A c p :: q) s → Priced A out (p ++ q) (s+1)
  | oracle {p q s} (positive : 0 < p.length) :
      Priced A out (emit A 16 p :: q) s → Priced A out (p ++ q) (s+p.length)

theorem charge_schedule {X : Type} {A : Oracle} {out : Column X} {p : List (Column X)} {s : ℕ}
    (net : Priced A out p s) :
    ∃ r a g, Run A out p r a ∧ r+p.length+g=s+1 ∧ a ≤ 2*s := by
  induction net with
  | done => exact ⟨0,0,0,.done,by simp⟩
  | shuffle h _ ih =>
    obtain ⟨r,a,g,run,e,b⟩ := ih
    exact ⟨r,a,g,.shuffle h run,by rw [h.length_eq,e],b⟩
  | fork _ ih =>
    obtain ⟨r,a,g,run,e,b⟩ := ih
    simp only [List.length_cons] at e
    exact ⟨r+1,a,g,.fork run,by simp only [List.length_cons]; omega,b⟩
  | binary c _ h _ ih =>
    obtain ⟨r,a,g,run,e,b⟩ := ih
    simp only [List.length_cons] at e
    exact ⟨r,_,g,.gate c (Or.inr h) run,by rw [List.length_append]; omega,by omega⟩
  | oracle _ _ ih =>
    obtain ⟨r,a,g,run,e,b⟩ := ih
    simp only [List.length_cons] at e
    exact ⟨r,_,g+1,.gate 16 (Or.inl rfl) run,by rw [List.length_append]; omega,by omega⟩

theorem oracle_lower (D : ℕ) :
    ∃ table : Oracle → (n : ℕ) → Signal n, ∀ A, ∀ᶠ n in Filter.atTop,
    ∀ b : List Bool, ∀ s, Priced A (table A n) (inputs n ++ b.map fun v => fun _ => v) s →
      2*n+D*n/Nat.log 2 n < s := by
  have h (A : Oracle) (n : ℕ) : ∃ f : Signal n, 50+5*D ≤ Nat.log 2 n →
      ∀ s, Mixed A f s → 2*n+D*n/Nat.log 2 n < s := by
    by_cases ok : 50+5*D ≤ Nat.log 2 n
    · obtain ⟨f,hf⟩ := mixed_diagonal D n A ok
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => false,fun hi => (ok hi).elim⟩
  choose table ht using h
  refine ⟨table,fun A => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2^(50+5*D))] with n hn b s net
  obtain ⟨r,a,g,run,eq,bound⟩ := charge_schedule net
  simp [inputs] at eq
  exact ht A n (Nat.le_log_of_pow_le (by decide) hn) s ⟨b,r,a,g,run,by omega,bound⟩

theorem both_menus (D n k H m : ℕ) (hm : m = Nat.log 2 n)
    (large : 40 ≤ m) (d : D ≤ m) (kn : k ≤ 3*m) (gap : 1024*m^2 ≤ n)
    (cap : H = capH D n k) (room : (50+5*D)*n ≤ 2^k) :
    menuBits n k H ≤ (40+4*D)*n ∧ (40+4*D)*n < 2^k ∧
      Fintype.card (MergeCode n k)+2^menuBits n k H < 2^(2^k) := by
  have b := menu_estimate D n k H m hm large d kn gap cap
  refine ⟨b,by nlinarith,?_⟩
  have hn : n ≤ 2^(m+1) := by rw [hm]; exact (Nat.lt_pow_succ_log_self (by decide) n).le
  have kk : k ≤ 2^(m+1) := by nlinarith
  have a : 3*n+1 ≤ 2^(m+3) := by rw [show m+3=m+1+2 by omega,pow_add 2 (m+1) 2]; nlinarith
  have c : 1+12*n*k ≤ 2^(2*(m+1)+4) := by
    have hn' := Nat.mul_le_mul hn kk
    rw [pow_add 2 (2*(m+1)) 4,mul_comm 2 (m+1),pow_mul]
    nlinarith [show 0 < 2^(m+1) by positivity]
  have one : Fintype.card (MergeCode n k) ≤ 2^(4*n) := by
    rw [menu_one_count]
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 a))
      (Nat.pow_le_pow_left c (k+1)))
    rw [show (4:ℕ)=2^2 by decide,← pow_add,← pow_add,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  let B := (40+4*D)*n
  have both : Fintype.card (MergeCode n k)+2^menuBits n k H ≤ 2^B+2^B :=
    Nat.add_le_add (one.trans (Nat.pow_le_pow_right (by decide) (by unfold B; nlinarith)))
      (Nat.pow_le_pow_right (by decide) b)
  rw [← two_mul,← pow_succ'] at both
  exact both.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold B; nlinarith))

open Filter Topology Real

theorem normalized_small (a b K : ℝ) (pos : 0 ≤ K) (gap : a < b) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, K*n^q*(2:ℝ)^(a*n) < (2:ℝ)^(b*n)/√n := by
  have h : (1:ℝ) < 2^(b-a) := Real.one_lt_rpow (by norm_num) (by linarith)
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt (q+1) h).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 1] with n hn big
  have one : (1:ℝ) ≤ n := by exact_mod_cast big
  have sq : √(n:ℝ) ≤ n := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]
  change K*((n:ℝ)^(q+1)/((2:ℝ)^(b-a))^n) < 1 at hn
  rw [← mul_div_assoc,div_lt_one (by positivity),← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    sub_mul,rpow_sub (by norm_num : (0:ℝ)<2),lt_div_iff₀ (by positivity),pow_succ] at hn
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ K*n^q*(2:ℝ)^(a*n)*n := mul_le_mul_of_nonneg_left sq (by positivity)
    _ = K*((n:ℝ)^q*n)*(2:ℝ)^(a*n) := by ring
    _ < _ := hn

theorem address_count {I X : Type} [Fintype I] [Fintype X] (addr : X → I)
    (fixed : Finset I) (post : X → Bool → Bool) :
    let free := univ.image addr \ fixed
    let value := fun (choice : I → Bool) x => post x (if addr x ∈ fixed then false else choice (addr x))
    #(univ.image value) ≤ 2^#free := by
  intro free value
  let fromFree := fun (u : free → Bool) x =>
    post x (if h : addr x ∈ free then u ⟨_,h⟩ else false)
  have sub : univ.image value ⊆ univ.image fromFree := by
    intro y hy
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨fun i => c i.val,mem_univ _,?_⟩
    funext x
    by_cases h : addr x ∈ fixed
    · simp [value,fromFree,free,h]
    have e : addr x ∈ free := mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ x),h⟩
    simp [fromFree,value,e,h]
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

end RhoFloor.Track112
