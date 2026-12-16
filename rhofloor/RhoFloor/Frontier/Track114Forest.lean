module
public import RhoFloor.Frontier.Track114Pins

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
variable {S T : Slice V} {f g : V → Bit} {l r K : ℕ}

/-- Separate occurrences in this syntax consume separate product vertices.
A sum of roots does not create a vertex. The final set records all products,
including ones that will be bypassed and ones used only by the readout. -/
inductive Forest (S : Slice V) : (V → Bit) → ℕ → Set (V → Bit) → Prop where
  | raw {f : V → Bit} (aff : small S 1 f) : Forest S f 0 ∅
  | add {f g : V → Bit} {l r : ℕ} {A B : Set (V → Bit)} (left : Forest S f l A) (right : Forest S g r B) :
      Forest S (fun x => f x+g x) (l+r) (A ∪ B)
  | mul {f g : V → Bit} {l r : ℕ} {A B : Set (V → Bit)} (left : Forest S f l A) (right : Forest S g r B) :
      Forest S (fun x => f x*g x) (l+r+1) (insert (fun x => f x*g x) (A ∪ B))

def live (K : ℕ) (S : Slice V) (l : ℕ) (f : V → Bit) : Prop :=
  small S (l+1) f ∧ small S (K+1) f ∧
  ∀ T : Slice V, pts T ⊆ pts S → ∀ x ∈ pts T, ∃ W : Slice V,
    pts W ⊆ pts T ∧ x ∈ pts W ∧ dim T ≤ dim W+l ∧ small W 1 f

omit [FiniteDimensional Bit V] in
theorem live_raw (aff : small S 1 f) : live K S 0 f :=
  ⟨aff,raise_small aff (by omega),fun T h x hx => ⟨T,Set.Subset.rfl,hx,by omega,restrict_small aff h⟩⟩

omit [FiniteDimensional Bit V] in
theorem live_sub (h : live K S l f) (sub : pts T ⊆ pts S) : live K T l f :=
  ⟨restrict_small h.1 sub,restrict_small h.2.1 sub,fun U hu => h.2.2 U (hu.trans sub)⟩

omit [FiniteDimensional Bit V] in
theorem both_affine (L : live K S l f) (R : live K S r g) (sub : pts T ⊆ pts S)
    (x : V) (hx : x ∈ pts T) :
    ∃ W : Slice V, pts W ⊆ pts T ∧ x ∈ pts W ∧ dim T ≤ dim W+(l+r) ∧
      small W 1 f ∧ small W 1 g := by
  obtain ⟨U,p,q,a,h⟩ := L.2.2 T sub x hx
  obtain ⟨W,b,c,d,k⟩ := R.2.2 U (p.trans sub) x q
  exact ⟨W,b.trans p,c,by omega,restrict_small h b,k⟩

omit [FiniteDimensional Bit V] in
theorem live_sum (L : live K S l f) (R : live K S r g) :
    live K S (l+r) (fun x => f x+g x) := by
  refine ⟨add_small (raise_small L.1 (by omega)) (raise_small R.1 (by omega)),
    add_small L.2.1 R.2.1,?_⟩
  intro T sub x hx
  obtain ⟨W,p,q,d,h,k⟩ := both_affine L R sub x hx
  exact ⟨W,p,q,d,add_small h k⟩

theorem live_product (L : live K S l f) (R : live K S r g) (fit : l+r+1 ≤ K) :
    live K S (l+r+1) (fun x => f x*g x) := by
  have h := mul_small L.1 R.1
  refine ⟨raise_small h (by omega),raise_small h (by omega),?_⟩
  intro T sub x hx
  obtain ⟨W,p,q,d,a,b⟩ := both_affine L R sub x hx
  obtain ⟨U,u,c,y,_,e⟩ := two_point a b q q
  exact ⟨U,u.trans p,y,by omega,e⟩

def credit (K d r : ℕ) := 2*(K+1)*d+(K+2)*r

theorem retire (L : live K S l f) (R : live K S r g) (order : l ≤ r) :
    ∃ T : Slice V, ∃ m, pts T ⊆ pts S ∧ live K T m (fun x => f x*g x) ∧
      credit K (dim S) m ≤ credit K (dim T) (l+r+1) := by
  by_cases fit : l+r+1 ≤ K
  · exact ⟨S,_,Set.Subset.rfl,live_product L R fit,le_rfl⟩
  by_cases pass : ∀ x ∈ pts S, f x = 1
  · have eq {a : ℕ} {W : Slice V} (h : small W a g) (sub : pts W ⊆ pts S) :
        small W a (fun x => f x*g x) := by
      obtain ⟨G,d,e⟩ := h
      exact ⟨G,d,fun x hx => by simp only [pass x (sub hx),one_mul,e x hx]⟩
    refine ⟨S,r,Set.Subset.rfl,⟨eq R.1 Set.Subset.rfl,eq R.2.1 Set.Subset.rfl,?_⟩,?_⟩
    · intro T sub x hx
      obtain ⟨W,p,q,d,e⟩ := R.2.2 _ sub x hx
      exact ⟨W,p,q,d,eq e (p.trans sub)⟩
    unfold credit
    gcongr
    omega
  push Not at pass
  obtain ⟨x,hx,ne⟩ := pass
  have zero : f x = 0 := (show ∀ b : Bit, b ≠ 1 → b = 0 by unfold Bit; decide) _ ne
  obtain ⟨U,sub,y,d,a⟩ := L.2.2 _ Set.Subset.rfl x hx
  obtain ⟨T,p,cost,pinned⟩ := pin a y
  refine ⟨T,0,p.trans sub,live_raw (constant_on 0 ?_),?_⟩
  · intro z hz
    simp only [(pinned z (p hz)).mp hz,zero,zero_mul]
  unfold credit
  have step : 2*(l+1) ≤ l+r+1+1 := by omega
  have charge : K+1 ≤ l+r+1 := by omega
  nlinarith [Nat.mul_le_mul_left (K+1) step,Nat.mul_le_mul_left (K+1) d,
    Nat.mul_le_mul_left (K+1) cost]

theorem process_product (L : live K S l f) (R : live K S r g) :
    ∃ T : Slice V, ∃ m, pts T ⊆ pts S ∧ live K T m (fun x => f x*g x) ∧
      credit K (dim S) m ≤ credit K (dim T) (l+r+1) := by
  rcases le_total l r with lr|rl
  · exact retire L R lr
  simpa only [add_comm r l,mul_comm] using retire R L rl

theorem forest_restriction {n : ℕ} {A : Set (V → Bit)} (tree : Forest S f n A) (K : ℕ)
    (sub : pts T ⊆ pts S) :
    ∃ W : Slice V, ∃ r, pts W ⊆ pts T ∧ live K W r f ∧
      credit K (dim T) r ≤ credit K (dim W) n ∧ ∀ g ∈ A, small W (K+1) g := by
  induction tree generalizing T with
  | raw h => exact ⟨T,0,Set.Subset.rfl,live_raw (restrict_small h sub),le_rfl,by simp⟩
  | add _ _ il ir =>
    obtain ⟨U,l,p,L,a,A⟩ := il sub
    obtain ⟨W,r,q,R,b,B⟩ := ir (p.trans sub)
    refine ⟨W,l+r,q.trans p,live_sum (live_sub L q) R,?_,?_⟩
    · unfold credit at *
      nlinarith
    intro g hg
    exact hg.elim (fun h => restrict_small (A g h) q) (B g)
  | mul _ _ il ir =>
    obtain ⟨U,l,p,L,a,A⟩ := il sub
    obtain ⟨W,r,q,R,b,B⟩ := ir (p.trans sub)
    obtain ⟨Y,m,w,H,c⟩ := process_product (live_sub L q) R
    refine ⟨Y,m,w.trans (q.trans p),H,?_,?_⟩
    · unfold credit at *
      nlinarith
    rintro g (rfl|h)
    · exact H.2.1
    exact restrict_small (h.elim (fun e => restrict_small (A g e) q) (B g)) w

end
end RhoFloor.Track114
