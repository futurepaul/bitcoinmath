module
public import RhoFloor.Frontier.Track119Credit

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

open Filter
variable {V : Type} [AddCommGroup V] [Module Bit V]
variable {S : Slice V} {f g : V → Bit} {A : Set (V → Bit)} {n J K h a : ℕ}

inductive Stage (K : ℕ) (P : Slice V → Set (V → Bit) → Prop) :
    Slice V → Set (V → Bit) → ℕ → ℕ → Prop
  | stop {S : Slice V} {A : Set (V → Bit)} : P S A → Stage K P S A 0 0
  | step {S : Slice V} {A B : Set (V → Bit)} {g : V → Bit} {m e c n J : ℕ} (mark : Bool)
      (tree : Bundle K S g m e c B)
      (next : ∀ T : Slice V, pts T ⊆ pts S → (mark = true → small T 1 g) →
        Stage K P T (A ∪ B) n J) :
      Stage K P S A (m+n) ((if mark then e else 0)+J)

theorem prefix_cost [FiniteDimensional Bit V] {P : Slice V → Set (V → Bit) → Prop}
    (prog : Stage K P S A n J) (past : ∀ g ∈ A, small S (K+1) g) :
    ∃ T B, P T B ∧ (∀ g ∈ B, small T (K+1) g) ∧
      2*dim S ≤ 2*dim T+n+J+n/oddSize K := by
  induction prog with
  | stop ready => exact ⟨_,_,ready,past,by simp⟩
  | @step S A B g m e c n J mark tree _ ih =>
    obtain ⟨U,i,w,t,p,R,cost,_,wires⟩ := process tree (T := S) Set.Subset.rfl
    obtain ⟨W,q,aff,price⟩ : ∃ W : Slice V, pts W ⊆ pts U ∧ (mark = true → small W 1 g) ∧
        2*dim U ≤ 2*dim W+w+(if mark then e else 0) := by
      cases mark with
      | false => exact ⟨U,Set.Subset.rfl,by simp,by omega⟩
      | true =>
        obtain ⟨W,q,u,h⟩ := R.2.2 U Set.Subset.rfl
        exact ⟨W,q,fun _ => u,h⟩
    obtain ⟨T,D,H,G,d⟩ := ih W (q.trans p) aff (fun x hx =>
      hx.elim (fun l => restrict_small (past x l) (q.trans p))
        (fun r => restrict_small (wires x r) q))
    have pay : t+n/oddSize K ≤ (m+n)/oddSize K := by
      apply (Nat.le_div_iff_mul_le (show 0 < oddSize K by unfold oddSize; omega)).mpr
      rw [add_mul,mul_comm t]
      exact Nat.add_le_add (by have := cost.2; omega) (Nat.div_mul_le_self ..)
    exact ⟨T,D,H,G,by have := cost.1; omega⟩

variable {E : Type} [AddCommGroup E] [Module Bit E]

def fixedBy (S : Slice V) (L : V →ₗ[Bit] E) (f : V → Bit) :=
  ∀ x ∈ pts S, L x = L S.1 → f x = f S.1

/-- Sharing is unrestricted in the suffix. Height counts only uncontrolled nodes. -/
inductive PathBound (S : Slice V) (L : V →ₗ[Bit] E) (A : Set (V → Bit)) :
    ℕ → (V → Bit) → Prop
  | input {h : ℕ} {f : V → Bit} : Read A f → PathBound S L A h f
  | add {h : ℕ} {f g : V → Bit} : PathBound S L A h f → PathBound S L A h g →
      PathBound S L A h (fun x => f x+g x)
  | free {h : ℕ} {f g : V → Bit} : PathBound S L A h f → PathBound S L A h g →
      PathBound S L A (h+1) (fun x => f x*g x)
  | paid {h : ℕ} {f g : V → Bit} : PathBound S L A h f → PathBound S L A h g →
      (fixedBy S L f ∨ fixedBy S L g ∨ fixedBy S L (fun x => f x+g x)) →
      PathBound S L A h (fun x => f x*g x)

def fiber (S : Slice V) (L : V →ₗ[Bit] E) : Slice V := (S.1,S.2 ⊓ L.ker)

theorem pin_rank [FiniteDimensional Bit V] (L : V →ₗ[Bit] E) (S : Slice V) :
    dim S ≤ dim (fiber S L)+finrank Bit L.range := by
  have := Submodule.finrank_sup_add_finrank_inf_eq S.2 L.ker
  have := (S.2 ⊔ L.ker).finrank_le
  have := L.finrank_range_add_finrank_ker
  unfold dim fiber
  dsimp
  omega

theorem suffix_degree {L : V →ₗ[Bit] E} (path : PathBound S L A h f)
    (past : ∀ g ∈ A, small S (K+1) g) :
    small (fiber S L) ((K+1)*2^h) f := by
  have sub : pts (fiber S L) ⊆ pts S := fun _ hx => hx.1
  have pin' {g} (e : fixedBy S L g) (x) (hx : x ∈ pts (fiber S L)) : g x = g S.1 :=
    e x (sub hx) (sub_eq_zero.mp (by rw [← map_sub]; exact hx.2))
  induction path with
  | @input h g read =>
    exact raise_small (restrict_small (read_small read (by omega) past) sub)
      (Nat.le_mul_of_pos_right _ (by positivity))
  | add _ _ l r => exact add_small l r
  | free _ _ l r => rw [pow_succ,← mul_assoc,mul_two]; exact mul_small l r
  | @paid h f g _ _ ctrl l r =>
    rcases ctrl with left|right|both
    · simpa using mul_small (constant_on (a := 0) _ (pin' left)) r
    · exact mul_small l (constant_on (a := 0) _ (pin' right))
    obtain ⟨F,deg,eq⟩ := l
    refine ⟨_,degree_scale _ (1+(f S.1+g S.1)) _ deg,fun x hx => ?_⟩
    rw [← eq x hx]
    exact (show ∀ a b c : Bit, a+b = c → a*b = (1+c)*a by unfold Bit; decide)
      _ _ _ (pin' both x hx)

def Wide (f : V → Bit) (K h a n J : ℕ) :=
  Stage K (fun S A => ∃ L : V →ₗ[Bit] Cube a, PathBound S L A h f) (0,⊤) ∅ n J

theorem wide_restriction [FiniteDimensional Bit V] (prog : Wide f K h a n J) :
    ∃ T : Slice V, small T ((K+1)*2^h) f ∧
      2*finrank Bit V ≤ 2*dim T+n+J+n/oddSize K+2*a := by
  obtain ⟨S,A,⟨L,path⟩,past,cost⟩ := prefix_cost prog (by simp)
  have r : finrank Bit L.range ≤ a := L.range.finrank_le.trans (by simp [Cube])
  have := pin_rank L S
  rw [show dim ((0,⊤) : Slice V) = finrank Bit V by simp [dim]] at cost
  exact ⟨_,suffix_degree path past,by omega⟩

theorem wide_bound [FiniteDimensional Bit V] {k : ℕ} (prog : Wide f K h a n J)
    (hard : Disperses f k) :
    let D := (K+1)*2^h
    2*finrank Bit V ≤ n+J+n/oddSize K+2*a+
      2*min (k-1+weight (k-1) D) (flatCost k D) := by
  obtain ⟨S,⟨g,deg,eq⟩,cost⟩ := wide_restriction prog
  let D := (K+1)*2^h
  have b := degree_map (degree_shift _ _ deg S.1) S.2.subtype (map_add _)
  have e : dim S ≤ min (k-1+weight (k-1) D) (flatCost k D) := by
    by_contra! large
    have flat : ∃ W : Submodule Bit S.2, finrank Bit W = k ∧
        ∀ y ∈ W, g (y.val+S.1) = g ((0:S.2).val+S.1) := by
      rcases min_lt_iff.mp large with h|h
      · obtain ⟨W,r,same⟩ := common_zero (fun _ : Fin 1 => fun x : S.2 => g (x.val+S.1))
          (fun _ => b) k (by rw [one_mul]; exact h)
        exact ⟨W,r,same 0⟩
      exact constant_subflat b k h
    obtain ⟨W,r,same⟩ := flat
    obtain ⟨y,hy,ne⟩ := hard S.1 S.2 W r
    apply ne
    rw [eq _ (by simp [pts]),eq _ (anchor S)]
    simpa using same y hy
  exact by dsimp only [D] at e ⊢; omega

theorem unbounded_width (f : ∀ N, Cube N → Bit) (s F k : ℕ → ℕ) (C : ℕ)
    (hard : ∀ᶠ N in atTop, Disperses (f N) (k N) ∧ k N ≤ C*Nat.log 2 N)
    (witness : ∀ L : ℕ, ∃ K h : ℕ, 6*L ≤ K ∧ ∀ᶠ N in atTop,
      ∃ n J a e, Wide (f N) K h a n J ∧ n ≤ s N ∧ n+J+2*a ≤ s N+F N+e ∧ 3*L*e ≤ N)
    (L : ℕ) : ∀ᶠ N in atTop, L*(2*N) ≤ L*(s N+F N)+N := by
  obtain ⟨K,h,le,w⟩ := witness L
  let D := (K+1)*2^h
  filter_upwards [hard,w,log_growth C (D-1) (6*L)] with N hn wit e
  obtain ⟨n,J,a,r,prog,budget,bill,loss⟩ := wit
  by_cases high : 2*N ≤ s N
  · exact (Nat.mul_le_mul_left L (high.trans (Nat.le_add_right (s N) (F N)))).trans (by omega)
  have cost := wide_bound prog hn.1
  rw [show finrank Bit (Cube N) = N by simp [Cube]] at cost
  have small := e _ hn.2
  rw [Nat.sub_add_cancel (by unfold D; exact Nat.one_le_iff_ne_zero.mpr (by positivity))] at small
  have div := (Nat.mul_le_mul_right (n/oddSize K)
    (show 6*L ≤ oddSize K by unfold oddSize; omega)).trans (Nat.mul_div_le n (oddSize K))
  have goal : 2*N ≤ s N+F N+r+n/oddSize K+2*flatCost (k N) D := by
    dsimp only [D] at *
    omega
  nlinarith [Nat.mul_le_mul_left L goal]

theorem fanout_examples (b t N loss : ℕ) (ht : 0 < t) :
    (2*N ≤ (2*b+1)*t+(t-1)+loss → b = 3 → 7*N ≤ 4*(7*t)+4*loss) ∧
    b*t+2*t ≤ (b+3)*t+t ∧ (2*b+1)*t+(t-1)+1 = 2*(b+1)*t := by
  constructor
  · rintro h rfl
    omega
  constructor <;> nlinarith [show t-1+1 = t by omega]

end
end RhoFloor.Track119
