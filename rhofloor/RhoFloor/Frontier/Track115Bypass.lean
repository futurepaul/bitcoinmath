module
public import RhoFloor.Frontier.Track115Partition

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Bit V]
variable {S T : Slice V} {f g : V → Bit} {l r w v a b K : ℕ}

/-- Products, charge, number of roots, width test and all intermediate values. -/
inductive CutTree (S : Slice V) :
    (V → Bit) → ℕ → ℕ → ℕ → Prop → Set (V → Bit) → Prop where
  | raw {f : V → Bit} : small S 1 f → CutTree S f 0 0 0 True ∅
  | add {f g : V → Bit} {l r a b i j : ℕ} {P Q : Prop} {A B : Set (V → Bit)} :
      CutTree S f l a i P A → CutTree S g r b j Q B →
      CutTree S (fun x => f x+g x) (l+r) (a+b) (i+j) (P ∧ Q) (A ∪ B)
  | mul {f g : V → Bit} {l r a b i j : ℕ} {P Q : Prop} {A B : Set (V → Bit)} :
      CutTree S f l a i P A → CutTree S g r b j Q B →
      CutTree S (fun x => f x*g x) (l+r+1) (surcharge a b) 1
        (P ∧ Q ∧ i ≤ 2 ∧ j ≤ 2) (insert (fun x => f x*g x) (A ∪ B))

theorem tree_size {n e c : ℕ} {P : Prop} {A : Set (V → Bit)} (h : CutTree S f n e c P A) :
    c ≤ e ∧ e ≤ n ∧ (P → e = c) := by
  induction h with
  | raw => simp
  | add _ _ ih ig => exact ⟨by omega,by omega,fun h => by rw [ih.2.2 h.1,ig.2.2 h.2]⟩
  | mul _ _ ih ig =>
    unfold surcharge
    exact ⟨by omega,by omega,fun h => by rw [ih.2.2 h.1,ig.2.2 h.2.1]; omega⟩

def funded (K : ℕ) (S : Slice V) (l w a : ℕ) (f : V → Bit) :=
  live K S l f ∧ l ≤ w ∧
    ∀ T : Slice V, pts T ⊆ pts S → ∃ U : Slice V,
      pts U ⊆ pts T ∧ small U 1 f ∧ 2*dim T ≤ 2*dim U+w+a

theorem funding_raw (h : small S 1 f) : funded K S 0 0 a f :=
  ⟨live_raw h,le_rfl,fun U p => ⟨U,Set.Subset.rfl,restrict_small h p,by omega⟩⟩

theorem funding_sub (h : funded K S l w a f) (sub : pts T ⊆ pts S) : funded K T l w a f :=
  ⟨live_sub h.1 sub,h.2.1,fun _ p => h.2.2 _ (p.trans sub)⟩

theorem funding_add (L : funded K S l w a f) (R : funded K S r v b g) :
    funded K S (l+r) (w+v) (a+b) (fun x => f x+g x) := by
  refine ⟨live_sum L.1 R.1,Nat.add_le_add L.2.1 R.2.1,?_⟩
  intro T sub
  obtain ⟨U,h,aff,c⟩ := L.2.2 _ sub
  obtain ⟨W,p,lin,d⟩ := R.2.2 _ (h.trans sub)
  exact ⟨W,p.trans h,add_small (restrict_small aff p) lin,by omega⟩

theorem transport_bit {d : ℕ} (eq : ∀ x ∈ pts S, f x = g x)
    (sub : pts T ⊆ pts S) (h : small T d g) : small T d f := by
  obtain ⟨G,u,e⟩ := h
  exact ⟨G,u,fun x hx => (eq x (sub hx)).trans (e _ hx)⟩

theorem bypass (R : funded K S r v b g) (one : ∀ x ∈ pts S, f x = 1) :
    funded K S r (w+v+1) (surcharge a b) (fun x => f x*g x) := by
  have eq (x) (hx : x ∈ pts S) : f x*g x = g x := by rw [one x hx,one_mul]
  refine ⟨⟨transport_bit eq Set.Subset.rfl R.1.1,transport_bit eq Set.Subset.rfl R.1.2.1,?_⟩,
    by have := R.2.1; omega,?_⟩
  · intro T p x hx
    obtain ⟨U,q,y,d,h⟩ := R.1.2.2 T p x hx
    exact ⟨U,q,y,d,transport_bit eq (q.trans p) h⟩
  intro T p
  obtain ⟨U,q,h,d⟩ := R.2.2 T p
  exact ⟨U,q,transport_bit eq (q.trans p) h,by unfold surcharge; omega⟩

variable [FiniteDimensional Bit V]

theorem zero_step (L : live K S l f) (fail : ¬∀ x ∈ pts S, f x = 1) :
    ∃ U : Slice V, pts U ⊆ pts S ∧ dim S ≤ dim U+l+1 ∧ small U 1 (fun x => f x*g x) := by
  push Not at fail
  obtain ⟨x,hx,h⟩ := fail
  have zero := (show ∀ b : Bit, b ≠ 1 → b = 0 by unfold Bit; decide) _ h
  obtain ⟨T,p,q,d,k⟩ := L.2.2 _ Set.Subset.rfl x hx
  obtain ⟨U,r,c,e⟩ := pin k q
  refine ⟨U,r.trans p,by omega,constant_on 0 (fun y hy => ?_)⟩
  rw [(e y (r hy)).mp hy,zero,zero_mul]

theorem seal_cost (L : funded K S l w a f) (R : funded K S r v b g) (ord : l ≤ r) :
    ∃ U : Slice V, pts U ⊆ pts S ∧ small U 1 (fun x => f x*g x) ∧
      2*dim S ≤ 2*dim U+(w+v+1)+surcharge a b := by
  by_cases pass : ∀ x ∈ pts S, f x = 1
  · exact (bypass (w := w) (a := a) R pass).2.2 S Set.Subset.rfl
  obtain ⟨U,p,d,h⟩ := zero_step (g := g) L.1 pass
  have := L.2.1
  have := R.2.1
  exact ⟨U,p,h,by unfold surcharge; omega⟩

def ledger (K n : ℕ) (S T : Slice V) (w t : ℕ) :=
  2*dim S+w ≤ 2*dim T+n+t ∧ oddSize K*t+w ≤ n

theorem retire_left (L : funded K S l w a f) (R : funded K S r v b g) (ord : l ≤ r) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts S ∧
      funded K U i j (surcharge a b) (fun x => f x*g x) ∧ ledger K (w+v+1) S U j t := by
  have hl := L.2.1
  have hr := R.2.1
  by_cases fit : l+r+1 ≤ K
  · refine ⟨S,_,w+v+1,0,Set.Subset.rfl,⟨live_product L.1 R.1 fit,by omega,?_⟩,
      by simp [ledger]⟩
    intro T sub
    exact seal_cost (funding_sub L sub) (funding_sub R sub) ord
  by_cases pass : ∀ x ∈ pts S, f x = 1
  · exact ⟨S,r,w+v+1,0,Set.Subset.rfl,bypass R pass,by simp [ledger]⟩
  obtain ⟨U,p,d,h⟩ := zero_step (g := g) L.1 pass
  refine ⟨U,0,0,(l+r+1)%2,p,funding_raw h,?_⟩
  unfold ledger oddSize
  rcases Nat.mod_two_eq_zero_or_one (l+r+1) with e|e <;> rw [e] <;>
    simp only [mul_zero,mul_one] <;> omega

theorem retire_product (L : funded K S l w a f) (R : funded K S r v b g) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts S ∧
      funded K U i j (surcharge a b) (fun x => f x*g x) ∧ ledger K (w+v+1) S U j t := by
  rcases le_total l r with h|h
  · exact retire_left L R h
  simpa only [surcharge,max_comm (b-1) (a-1),mul_comm,add_comm v w] using retire_left R L h

theorem restriction {n e c : ℕ} {P : Prop} {A : Set (V → Bit)} (h : CutTree S f n e c P A) (K : ℕ) (sub : pts T ⊆ pts S) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts T ∧ funded K U i j e f ∧ ledger K n T U j t ∧
      ∀ g ∈ A, small U (K+1) g := by
  induction h generalizing T with
  | raw h => exact ⟨T,0,0,0,Set.Subset.rfl,funding_raw (restrict_small h sub),
      by simp [ledger],by simp⟩
  | add _ _ il ir =>
    obtain ⟨W,l,w,t,p,L,u,H⟩ := il sub
    obtain ⟨U,r,v,z,q,R,d,G⟩ := ir (p.trans sub)
    refine ⟨U,l+r,w+v,t+z,q.trans p,funding_add (funding_sub L q) R,?_,?_⟩
    · unfold ledger at *
      rw [mul_add]
      omega
    exact fun g h => h.elim (fun a => restrict_small (H g a) q) (G g)
  | mul _ _ il ir =>
    obtain ⟨W,l,w,t,p,L,u,H⟩ := il sub
    obtain ⟨U,r,v,z,q,R,d,G⟩ := ir (p.trans sub)
    obtain ⟨Y,i,j,o,h,B,E⟩ := retire_product (funding_sub L q) R
    refine ⟨Y,i,j,t+z+o,h.trans (q.trans p),B,?_,?_⟩
    · unfold ledger at *
      simp only [mul_add]
      omega
    rintro g (rfl|mem)
    · exact B.1.2.1
    exact restrict_small (mem.elim (fun a => restrict_small (H g a) q) (G g)) h

end
end RhoFloor.Track115
