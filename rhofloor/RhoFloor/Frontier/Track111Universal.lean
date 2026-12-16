module
public import RhoFloor.Frontier.Track111Tests

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- One small request for each table on each permitted set of coordinates,
and one large request per permitted k-set. -/
abbrev Request (h : ℕ) (L : ℕ → Type) (B : Type) :=
  (Σ m : Fin (h+1), L m.val × Word m.val) ⊕ B

def rows {h : ℕ} {L : ℕ → Type} {B : Type} (k : ℕ) : Request h L B → ℕ
  | .inl a => a.1.val
  | .inr _ => k

def TestWord {X P B : Type} {h k : ℕ} {L : ℕ → Type}
    (small : ∀ m, L m → P × (Fin m → Bool) → X)
    (big : B → P × (Fin k → Bool) → X) (menu : B → Finset (Word k))
    (out : X → Bool) : Prop :=
  (∀ m ≤ h, ∀ l (t : Word m), ∃ p, afterPin out (fun r => small m l (p,r)) = t) ∧
  (∀ l, ∃ p, afterPin out (fun r => big l (p,r)) ∉ menu l)

theorem universal_tests {X P B : Type} [DecidableEq X] [Fintype P] [Fintype B]
    {h k n : ℕ} (L : ℕ → Type) [∀ m, Fintype (L m)]
    (small : ∀ m, L m → P × (Fin m → Bool) → X) (big : B → P × (Fin k → Bool) → X)
    (axis : ∀ m l, Function.Injective (small m l))
    (axis' : ∀ l, Function.Injective (big l)) (menu : B → Finset (Word k))
    (count : ∀ l, (menu l).card ≤ signedMenu n k)
    (room : signedMenu n k < 2^(2^k))
    (space : (∑ i : Request h L B, 2^(rows k i)) < Fintype.card P) :
    ∃ out, TestWord (h := h) small big menu out := by
  classical
  choose miss avoid using fun l => missing_menu (menu l) (count l)
    (by simp [Word]) room
  let R := fun i : Request h L B => Fin (rows k i) → Bool
  let addr : ∀ i : Request h L B, P × R i → X
    | .inl a => small a.1.val a.2.1
    | .inr l => big l
  let required : ∀ i : Request h L B, R i → Bool
    | .inl a => a.2.2
    | .inr l => miss l
  have inj (i) : Function.Injective (addr i) := by
    cases i with
    | inl a => exact axis _ _
    | inr l => exact axis' _
  obtain ⟨_,out,_,all⟩ := disjoint_tests (fun _ => P) R addr inj required univ
    (by intro _ _; simpa [R] using space)
  refine ⟨out,?_,?_⟩
  · intro m hm l t
    let i : Request h L B := .inl ⟨⟨m,by omega⟩,l,t⟩
    obtain ⟨p,e⟩ := all i (mem_univ i)
    exact ⟨p,funext fun x => (e x).2⟩
  intro l
  obtain ⟨p,e⟩ := all (.inr l) (mem_univ _)
  refine ⟨p,?_⟩
  rw [show afterPin out (fun r => big l (p,r)) = miss l from funext fun r => (e r).2]
  exact avoid l

def pairCode (t : Word 2) :=
  let bit := fun a b => (t (fun i => if i.val = 0 then a else b)).toNat
  bit false false + 2*bit false true + 4*bit true false + 8*bit true true

/-- A merger is specified by the set of its marked inputs, side path
signals and its behavior under each outside setting. Test 1 supplies the
tables to be realized, independently of the topological certificate. -/
theorem universal_mixed {X P B V : Type} [Fintype V] {L : ℕ → Type}
    {n s pins h k : ℕ} (small : ∀ m, L m → P × (Fin m → Bool) → X)
    (big : B → P × (Fin k → Bool) → X) (menu : B → Finset (Word k))
    (out : X → Bool) (tests : TestWord (h := h) small big menu out)
    (j f u c o : V → ℕ)
    (live : ∀ i, 1 ≤ j i + u i)
    (sink : ∑ i, terminal (f i) = 1)
    (mark : ∑ i, j i = n + ∑ i, forward (j i) (f i))
    (wire : (∑ i, j i) + (∑ i, u i) = n + pins + ∑ i, f i)
    (charge : (∑ i, j i) + (∑ i, u i) + (∑ i, o i) = Fintype.card V + s)
    (carry : ∑ i, c i = ∑ i, credit (j i) (f i) (u i) (c i))
    (low : 2 ≤ h) (large : 5*k ≤ 2^h)
    (binary : ∀ i, 2 ≤ j i → o i = 0 → ∃ l op, ∀ p,
      realizes op (pairCode (afterPin out (fun r => small 2 l (p,r)))))
    (project : ∀ i, 2 ≤ j i → k ≤ j i → ∃ l, ∀ p,
      afterPin out (fun r => big l (p,r)) ∈ menu l)
    (locality : ∀ i, 2 ≤ j i →
      ∃ (l : L (min (j i) h)) (gate : (Fin (u i+c i+(j i-h)) → Bool) → Word (min (j i) h)),
      ∀ p, ∃ (z : Fin (u i+c i+(j i-h)) → Bool) (post : Bool → Bool),
        afterPin out (fun r => small _ l (p,r)) = post ∘ gate z) :
    3*s ≥ 5*n-5 := by
  apply mixed_lower_bound j f u c o live sink mark wire charge carry low large
  · intro i hj ho
    obtain ⟨l,op,e⟩ := binary i hj ho
    obtain ⟨p,a⟩ := tests.1 2 low l (fun x => x 0 && x 1)
    obtain ⟨q,b⟩ := tests.1 2 low l (fun x => xor (x 0) (x 1))
    have A := e p
    have B' := e q
    rw [a] at A
    rw [b] at B'
    exact ⟨op,A,B'⟩
  · intro i hj hk
    obtain ⟨l,all⟩ := project i hj hk
    obtain ⟨p,e⟩ := tests.2 l
    exact e (all p)
  intro i hj
  obtain ⟨l,gate,cut⟩ := locality i hj
  choose p eq using tests.1 _ (min_le_right (j i) h) l
  obtain ⟨d,surj⟩ := side_decoder out (fun t r => small _ l (p t,r)) eq gate (fun t => cut (p t))
  exact information_count (by simp [Word]) d surj

end RhoFloor.Track111
