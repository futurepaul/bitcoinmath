module
public import RhoFloor.Frontier.Track113Census
public import RhoFloor.Frontier.Track113Rational

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Finset
open scoped Classical

def pathValue {I Y : Type} [Fintype I] [Fintype Y] (w : I → ℝ)
    (enabled : Y → Bool) (select : Y → I → Bool) :=
  ∑ y, if enabled y then ∏ i, w i ^ (select y i).toNat else 0

-- Entries are addressed by (site,local row). Disable a path meeting
-- a zero before replacing zero parameters by the positive dummy weight 1.
theorem path_form {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] [DecidableEq J]
    (A : I → J → ℝ) (row : Y → I → J) (nn : ∀ i j, 0 ≤ A i j) :
    ∃ w : I × J → ℝ, (∀ ij, 0 < w ij) ∧
      (∑ y, ∏ i, A i (row y i)) = pathValue w
        (fun y => decide (∀ i, A i (row y i) ≠ 0))
        (fun y ij => decide (row y ij.1 = ij.2)) := by
  let w := fun ij : I × J => if A ij.1 ij.2 = 0 then 1 else A ij.1 ij.2
  refine ⟨w,fun ij => ?_,sum_congr rfl fun y _ => ?_⟩
  · unfold w; split
    · norm_num
    exact lt_of_le_of_ne (nn _ _) (Ne.symm ‹_›)
  simp only [decide_eq_true_eq]
  split
  next h =>
    rw [Fintype.prod_prod_type]
    apply prod_congr rfl
    intro i _
    rw [prod_eq_single (row y i)]
    · simp [w,h i]
    · intro j _ ne; simp [ne.symm]
    · simp
  next h =>
    push Not at h
    obtain ⟨i,e⟩ := h
    exact prod_eq_zero (mem_univ i) e

theorem path_compile {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq Z]
    (w : I → ℝ) (enabled : Y → Bool) (select : Y → I → Bool) (trace : Y → Z) :
    (∑ y, ∑ z, if z = trace y ∧ enabled y = true then ∏ i, w i^(select y i).toNat else 0) =
      pathValue w enabled select := by
  apply sum_congr rfl
  intro y _
  cases h : enabled y <;> simp

theorem clear_denominators {I : Type} [Fintype I] (n d : I → ℕ) (pos : ∀ i, 0 < d i)
    (b : I → Bool) :
    (∏ i, ((n i:ℚ)/d i)^(b i).toNat)*(∏ i, (d i:ℚ)) =
      ∏ i, ((if b i then n i else d i : ℕ):ℚ) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases b i <;> simp [(pos i).ne']

def Exact (nets : Set (Input → ℝ)) : Set Language :=
  {L | ∃ w ∈ nets, ∀ x, w x = ((L x).toNat:ℝ)}
def ExistsCount (counts : Set Counter) (bound : Counter → Prop) : Set Language :=
  {L | ∃ a ∈ counts, bound a ∧ ∀ x, (L x = true ↔ 0 < a x)}
def LinearCount (a : Counter) := ∃ c : ℕ, ∀ x, a x ≤ c*(x.1+1)
def Unambiguous (a : Counter) := ∀ x, a x ≤ 1
def PolyCount (a : Counter) := ∃ k : ℕ, ∀ x, a x ≤ (x.1+2)^k
def Deterministic (counts : Set Counter) : Set Language :=
  {L | (fun x => (L x).toNat) ∈ counts}

theorem exact_chain (counts : Set Counter) (bit rat alg real : Set (Input → ℝ))
    (unit : ∀ a ∈ counts, Unambiguous a → (fun x => (a x:ℝ)) ∈ bit)
    (u : bit ⊆ rat) (v : rat ⊆ alg) (w : alg ⊆ real)
    (specialize : ∀ f ∈ real, (∀ x, f x = 0 ∨ f x = 1) → ∃ g ∈ alg, ∀ x, f x = g x)
    (thin : ∀ f ∈ real, (∀ x, f x = 0 ∨ f x = 1) →
      ∃ a ∈ counts, LinearCount a ∧ ∀ x, f x = 1 ↔ 0 < a x) :
    Deterministic counts ⊆ ExistsCount counts Unambiguous ∧
    ExistsCount counts Unambiguous ⊆ Exact bit ∧ Exact bit ⊆ Exact rat ∧
    Exact rat ⊆ Exact alg ∧ Exact alg = Exact real ∧
    Exact real ⊆ ExistsCount counts LinearCount ∧
    ExistsCount counts LinearCount ⊆ ExistsCount counts (fun _ => True) := by
  have bits (L : Language) (f : Input → ℝ) (h : ∀ x, f x = ((L x).toNat:ℝ)) (x) :
      f x = 0 ∨ f x = 1 := by rw [h]; cases L x <;> simp
  have lift (A B) (inc : A ⊆ B) : Exact A ⊆ Exact B := by
    rintro L ⟨f,h,e⟩
    exact ⟨_,inc h,e⟩
  refine ⟨?_,?_,lift _ _ u,lift _ _ v,Set.Subset.antisymm (lift _ _ w) ?_,?_,?_⟩
  · intro L h
    exact ⟨_,h,fun x => by change (L x).toNat ≤ 1; cases L x <;> decide,fun x => by cases L x <;> decide⟩
  · rintro L ⟨a,h,b,e⟩
    refine ⟨_,unit _ h b,fun x => ?_⟩
    have be := b x
    have ex := e x
    cases t : L x <;> simp [t] at ex ⊢ <;> omega
  · rintro L ⟨f,h,e⟩
    obtain ⟨g,hg,r⟩ := specialize f h (bits L f e)
    exact ⟨g,hg,fun x => (r x).symm.trans (e x)⟩
  · rintro L ⟨f,h,e⟩
    obtain ⟨a,ha,lin,r⟩ := thin f h (bits L f e)
    refine ⟨a,ha,lin,fun x => ?_⟩
    rw [← r,e]; cases L x <;> simp
  · rintro L ⟨a,ha,_,e⟩
    exact ⟨a,ha,trivial,e⟩

theorem linear_poly {a : Counter} (h : LinearCount a) : PolyCount a := by
  obtain ⟨c,e⟩ := h
  refine ⟨c+1,fun x => (e x).trans ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)

theorem sat_membership (counts : Set Counter) (nets : Set (Input → ℝ)) (sat : Language)
    (inN : sat ∈ Exact nets)
    (cook : ∀ L ∈ ExistsCount counts (fun _ => True), ∃ r : Input → Input,
      L = sat ∘ r ∧ ∀ f ∈ nets, f ∘ r ∈ nets)
    (thin : Exact nets ⊆ ExistsCount counts LinearCount) :
    Exact nets = ExistsCount counts LinearCount ∧
    ExistsCount counts LinearCount = ExistsCount counts PolyCount ∧
    ExistsCount counts PolyCount = ExistsCount counts (fun _ => True) := by
  have a : ExistsCount counts LinearCount ⊆ ExistsCount counts PolyCount := by
    rintro L ⟨f,h,b,e⟩; exact ⟨f,h,linear_poly b,e⟩
  have b : ExistsCount counts PolyCount ⊆ ExistsCount counts (fun _ => True) := by
    rintro L ⟨f,h,_,e⟩; exact ⟨f,h,trivial,e⟩
  have c : ExistsCount counts (fun _ => True) ⊆ Exact nets := by
    intro L h
    obtain ⟨r,rfl,closed⟩ := cook L h
    obtain ⟨f,hf,e⟩ := inN
    exact ⟨_,closed f hf,fun x => e (r x)⟩
  exact ⟨Set.Subset.antisymm thin (a.trans (b.trans c)),
    Set.Subset.antisymm a (b.trans (c.trans thin)),Set.Subset.antisymm b (c.trans (thin.trans a))⟩

abbrev BatchInput (k n : ℕ) := Fin (2^n) × Index ((n+2)^k)
abbrev Reduction (k : ℕ) := (n : ℕ) → BatchInput k n → Input
def accuracy (k n : ℕ) : ℝ := 1/(10*(2*(((n+2)^k : ℕ):ℝ)+1))

-- The compiler supplies the limited-independence experiment and allows
-- every fixed seed as advice. Success of a seed is proved separately.
def TicketModel (counts : Set Counter) (tests : Set Test) (k : ℕ)
    (r : Reduction k) (f : Input → ℝ) : Prop :=
  ∃ m width names D : ℕ → ℕ,
  ∃ p : (n : ℕ) → BatchInput k n → Fin (names n) → ℝ,
  ∃ q : (n : ℕ) → (Fin (width n) → Bool) → ℝ,
  ∃ pick : (n : ℕ) → BatchInput k n → (Fin (width n) → Bool) → Fin (names n) → Bool,
    (∀ n, 0 < D n) ∧
    (∀ n, Fintype.card (BatchInput k n) ≤ 2^(m n) ∧
      (∀ s, 0 ≤ q n s) ∧ ∑ s, q n s = 1 ∧
      (∀ x i, 0 ≤ p n x i ∧ p n x i ≤ 1) ∧
      (∀ x, Matches (2*(m n+1)) (p n x) (q n) (pick n x)) ∧
      (∀ x, f (r n x) ≠ 1 → ∀ s, tickets (pick n x s) = 0) ∧
      1024*(2*((m n:ℝ)+1)) ≤ accuracy k n^2*D n ∧
      accuracy k n^2*D n ≤ 2048*(2*((m n:ℝ)+1)) ∧
      ∀ x, f (r n x) = 1 → |(∑ i, p n x i)-D n| ≤ accuracy k n*D n/4) ∧
    (∀ seed : (n : ℕ) → Fin (width n) → Bool,
      (fun x : Input => ∑ j, tickets (pick x.1 (x.2,j) (seed x.1))) ∈ counts) ∧
    parityTest D ∈ tests ∧ ∃ c : ℕ, ∀ n, 2*D n ≤ (n+2)^c

theorem sampler_to_census (counts : Set Counter) (tests : Set Test) (k : ℕ)
    (S : Answers) (post : After) (r : Reduction k) (f : Input → ℝ)
    (rep : ∀ n x j, f (r n (x,j)) = (question (S ⟨n,x⟩) (post ⟨n,x⟩) j : ℝ))
    (experiment : TicketModel counts tests k r f) :
    IndexedThinning counts tests S post k := by
  obtain ⟨m,width,names,D,p,q,pick,hd,spec,legal,test,c,poly⟩ := experiment
  have small (n) : accuracy k n ≤ 1/10 := by
    unfold accuracy
    exact one_div_le_one_div_of_le (by norm_num) (by
      have : (0:ℝ) ≤ (((n+2)^k : ℕ):ℝ) := by positivity
      linarith)
  have simultaneous (n) := by
    obtain ⟨size,hq,unit,hp,wise,zero,lo,hi,near⟩ := spec n
    exact linear_ambiguity size (fun x => f (r n x) = 1) (p n) (q n) (pick n)
      hq unit hp wise zero (by unfold accuracy; positivity) (small n)
      (by exact_mod_cast hd n : (0:ℝ) < D n) lo hi near
  choose seed ok using simultaneous
  let a := fun (x : Input) (j : Index ((x.1+2)^k)) => tickets (pick x.1 (x.2,j) (seed x.1))
  have near (n) (x : Fin (2^n)) (j : Index ((n+2)^k)) :
      |(a ⟨n,x⟩ j:ℝ)/D n-question (S ⟨n,x⟩) (post ⟨n,x⟩) j| ≤ accuracy k n ∧
      a ⟨n,x⟩ j ≤ 2*D n := by
    have d : (0:ℝ) < D n := by exact_mod_cast hd n
    have t := ok n (x,j)
    rw [rep] at t
    have b : question (S ⟨n,x⟩) (post ⟨n,x⟩) j = 0 ∨ question (S ⟨n,x⟩) (post ⟨n,x⟩) j = 1 := by
      cases j <;> simp only [question] <;> split <;> simp
    rcases b with e|e
    · have z : a ⟨n,x⟩ j = 0 := t.1 (by simp [e])
      rw [z,e]
      simp only [Nat.cast_zero,zero_div,sub_zero,abs_zero]
      exact ⟨by unfold accuracy; positivity,Nat.zero_le _⟩
    have h : |(a ⟨n,x⟩ j:ℝ)-D n| ≤ accuracy k n*D n := (t.2 (by simp [e])).2.1
    constructor
    · rw [e,Nat.cast_one,div_sub_one d.ne',abs_div,abs_of_pos d,div_le_iff₀ d]
      exact h
    have le : (a ⟨n,x⟩ j:ℝ) ≤ 2*D n := by
      linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right (small n) d.le]
    exact_mod_cast le
  exact ⟨D,a,hd,fun x j => (near x.1 x.2 j).1,legal seed,test,c,
    fun x j => (near x.1 x.2 j).2.trans (poly x.1)⟩

theorem sat_parallel (counts : Set Counter) (tests : Set Test)
    (queries : Set Answers) (posts : Set After) (nets : Set (Input → ℝ)) (sat : Language)
    (inN : sat ∈ Exact nets)
    (thresholds : ∀ a ∈ counts, (∃ k : ℕ, ∀ x, a x ≤ (x.1+2)^k) → (fun x => range (a x)) ∈ queries)
    (read : ∀ p ∈ tests, (fun x S => p x #S) ∈ posts)
    (cook : ∀ S ∈ queries, ∀ p ∈ posts, ∀ k : ℕ, (∀ x, #(S x) ≤ (x.1+2)^k) →
      ∃ r : Reduction k, (∀ n x j, (sat (r n (x,j))).toNat = question (S ⟨n,x⟩) (p ⟨n,x⟩) j) ∧
        ∀ f ∈ nets, (∀ x, f x = 0 ∨ f x = 1) → TicketModel counts tests k r f) :
    Few counts tests = Parallel queries posts := by
  obtain ⟨f,hf,rep⟩ := inN
  apply few_parallel _ _ _ _ thresholds read
  intro S hS p hp k bound
  obtain ⟨r,reduce,compiler⟩ := cook S hS p hp k bound
  exact sampler_to_census _ _ _ _ _ r f (fun n x j => by rw [rep,reduce])
    (compiler f hf (fun x => by rw [rep]; cases sat x <;> simp))

end RhoFloor.Track113
