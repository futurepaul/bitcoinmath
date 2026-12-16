module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

def allowance (a b c d : ℕ) := max 1 (max (a-1-d) (b-1-c))

def roundDown (K n v : ℕ) := if n ≤ K then v - (n+v)%2 else v

def reserve (K n : ℕ) := if n ≤ K then n else 0

theorem round_payment (K n w v x y : ℕ) (credit : n ≤ K → w = n)
    (cost : 2*x ≤ 2*y+w+v) : 2*x ≤ 2*y+w+roundDown K n v := by
  unfold roundDown
  split <;> omega

theorem new_charge (K n a b c d : ℕ) :
    roundDown K n (allowance a b c d) ≤ surcharge a b ∧
    (a ≤ d+2 → b ≤ c+2 → roundDown K n (allowance a b c d) ≤ 1) := by
  unfold roundDown allowance surcharge
  split <;> omega

theorem wide_prices (b K : ℕ) (hb : 3 ≤ b) (hk : 2 ≤ K) :
    allowance b b b b = 1 ∧ surcharge b b = b-1 ∧
    roundDown K 2 (allowance 1 0 1 0) = 0 ∧ allowance 0 0 (2*b) 0 = 1 := by
  unfold roundDown allowance surcharge
  split <;> omega

variable {V : Type} [AddCommGroup V] [Module Bit V]
variable {S T : Slice V} {f g : V → Bit} {l r w v a b c d K n m : ℕ}

/-- A list of trees carries its original size, charge and guaranteed credit. -/
inductive Bundle (K : ℕ) (S : Slice V) : (V → Bit) → ℕ → ℕ → ℕ → Set (V → Bit) → Prop
  | raw {f : V → Bit} : small S 1 f → Bundle K S f 0 0 0 ∅
  | add {f g : V → Bit} {n m a b c d : ℕ} {A B : Set (V → Bit)} : Bundle K S f n a c A → Bundle K S g m b d B →
      Bundle K S (fun x => f x+g x) (n+m) (a+b) (c+d) (A ∪ B)
  | mul {f g : V → Bit} {n m a b c d : ℕ} {A B : Set (V → Bit)} : Bundle K S f n a c A → Bundle K S g m b d B →
      Bundle K S (fun x => f x*g x) (n+m+1)
        (roundDown K (n+m+1) (allowance a b c d)) (reserve K (n+m+1))
        (insert (fun x => f x*g x) (A ∪ B))

def balance (K n c w : ℕ) := c ≤ w ∧ (n ≤ K → w = n)

variable [FiniteDimensional Bit V]

theorem request (L : funded K S l w a f) (R : funded K S r v b g)
    (cl : c ≤ w) (_cr : d ≤ v) (ord : l ≤ r) :
    ∃ U : Slice V, pts U ⊆ pts S ∧ small U 1 (fun x => f x*g x) ∧
      2*dim S ≤ 2*dim U+(w+v+1)+allowance a b c d := by
  by_cases pass : ∀ x ∈ pts S, f x = 1
  · obtain ⟨U,p,h,e⟩ := R.2.2 S Set.Subset.rfl
    exact ⟨U,p,transport_bit (g := g) (fun x hx => by rw [pass x hx,one_mul]) p h,
      by unfold allowance; omega⟩
  obtain ⟨U,p,e,h⟩ := zero_step (g := g) L.1 pass
  have := L.2.1
  have := R.2.1
  exact ⟨U,p,h,by unfold allowance; omega⟩

theorem decide_left (L : funded K S l w a f) (R : funded K S r v b g)
    (cl : balance K n c w) (cr : balance K m d v) (ord : l ≤ r) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts S ∧
      funded K U i j (roundDown K (n+m+1) (allowance a b c d)) (fun x => f x*g x) ∧
      ledger K (w+v+1) S U j t ∧ balance K (n+m+1) (reserve K (n+m+1)) j := by
  have hl := L.2.1
  have hr := R.2.1
  have eq (smallN : n+m+1 ≤ K) : w+v+1 = n+m+1 := by
    rw [cl.2 (by omega),cr.2 (by omega)]
  have bal : balance K (n+m+1) (reserve K (n+m+1)) (w+v+1) :=
    ⟨by unfold reserve; split <;> omega,eq⟩
  by_cases fit : l+r+1 ≤ K
  · refine ⟨S,_,w+v+1,0,Set.Subset.rfl,⟨live_product L.1 R.1 fit,by omega,?_⟩,
      by simp [ledger],bal⟩
    intro T sub
    obtain ⟨U,p,h,e⟩ := request (funding_sub L sub) (funding_sub R sub) cl.1 cr.1 ord
    exact ⟨U,p,h,round_payment _ _ _ _ _ _ eq e⟩
  have big : ¬ n+m+1 ≤ K := by omega
  by_cases pass : ∀ x ∈ pts S, f x = 1
  · have B := bypass (w := w) (a := a) R pass
    refine ⟨S,r,w+v+1,0,Set.Subset.rfl,⟨B.1,B.2.1,?_⟩,by simp [ledger],bal⟩
    intro T sub
    have eq' (x) (hx : x ∈ pts S) : f x*g x = g x := by rw [pass x hx,one_mul]
    obtain ⟨U,p,h,e⟩ := R.2.2 _ sub
    have := cl.1
    exact ⟨U,p,transport_bit eq' (p.trans sub) h,by simp only [roundDown,big,ite_false,allowance]; omega⟩
  obtain ⟨U,p,e,h⟩ := zero_step (g := g) L.1 pass
  refine ⟨U,0,0,(l+r+1)%2,p,funding_raw h,?_,by simp [balance,reserve,big]⟩
  unfold ledger oddSize
  rcases Nat.mod_two_eq_zero_or_one (l+r+1) with h|h <;> rw [h] <;>
    simp only [mul_zero,mul_one] <;> omega

theorem combine (L : funded K S l w a f) (R : funded K S r v b g)
    (cl : balance K n c w) (cr : balance K m d v) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts S ∧
      funded K U i j (roundDown K (n+m+1) (allowance a b c d)) (fun x => f x*g x) ∧
      ledger K (w+v+1) S U j t ∧ balance K (n+m+1) (reserve K (n+m+1)) j := by
  rcases le_total l r with h|h
  · exact decide_left L R cl cr h
  simpa only [allowance,add_comm m n,add_comm v w,mul_comm (g _),max_comm (b-1-c)]
    using decide_left R L cr cl h

theorem process {A : Set (V → Bit)} (tree : Bundle K S f n a c A) (sub : pts T ⊆ pts S) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts T ∧ funded K U i j a f ∧
      ledger K n T U j t ∧ balance K n c j ∧ ∀ g ∈ A, small U (K+1) g := by
  induction tree generalizing T with
  | raw h => exact ⟨T,0,0,0,Set.Subset.rfl,funding_raw (restrict_small h sub),
      by simp [ledger],by simp [balance],by simp⟩
  | add _ _ il ir =>
    obtain ⟨W,l,w,t,p,L,u,x,H⟩ := il sub
    obtain ⟨U,r,v,z,q,R,e,y,G⟩ := ir (p.trans sub)
    refine ⟨U,l+r,w+v,t+z,q.trans p,funding_add (funding_sub L q) R,?_,?_,?_⟩
    · unfold ledger at *
      rw [mul_add]
      omega
    · exact ⟨Nat.add_le_add x.1 y.1,fun _ => by rw [x.2 (by omega),y.2 (by omega)]⟩
    exact fun g h => h.elim (fun a => restrict_small (H g a) q) (G g)
  | mul _ _ il ir =>
    obtain ⟨W,l,w,t,p,L,u,x,H⟩ := il sub
    obtain ⟨U,r,v,z,q,R,e,y,G⟩ := ir (p.trans sub)
    obtain ⟨Y,i,j,o,h,B,E,C⟩ := combine (funding_sub L q) R x y
    refine ⟨Y,i,j,t+z+o,h.trans (q.trans p),B,?_,C,?_⟩
    · unfold ledger at *
      simp only [mul_add]
      omega
    rintro g (rfl|mem)
    · exact B.1.2.1
    exact restrict_small (mem.elim (fun a => restrict_small (H g a) q) (G g)) h

end
end RhoFloor.Track119
