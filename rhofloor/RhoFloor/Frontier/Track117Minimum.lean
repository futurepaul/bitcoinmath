module
public import RhoFloor.Frontier.Track117Centers
public import RhoFloor.Frontier.Track117Chains

@[expose] public section
namespace RhoFloor.Track117
open Track113 Finset

def BinarySplit := ∃ m ∈ pairCuts, ∃ R : Bool → ℕ → Prop,
  (∀ b, Rectangle m (R b)) ∧ ∀ i, ones i → ∃ b, R b i
def ProductSplit := ∃ m, (m ∈ singleCuts ∨ m ∈ pairCuts) ∧ ∃ R,
  Rectangle m R ∧ ∀ i, ones i → R i

def LongChain := ∃ p ∈ layouts5, ∃ q ∈ layouts5,
  p.1+p.2.1+p.2.2.1 ≠ q.1+q.2.1+q.2.2.1 ∧ ∃ D E, Arm p D ∧ Arm q E

def FourOutside := ∃ p ∈ layouts5, ∃ D, Arm p D ∧ ∃ F ∈ allViews D, HasCycle F
def ShortArms := ∃ p ∈ thetaOrders, ∃ H K, HalfPaths H ∧ HalfPaths K ∧ Theta p H K

-- Site counts on the three arms after suppressing the exterior sites.
def ThreeArms := ∃ a b c : ℕ, a+b+c = 5 ∧ (a ≤ b ∧ b ≤ c) ∧
  (4 ≤ c → LongChain) ∧ (c = 3 → FourOutside) ∧ (c = 2 → ShortArms)
def TwoReturns := ∃ a b d : ℕ, a+b+d = 5 ∧ (2 ≤ a ∧ 2 ≤ b) ∧ (a = 2 ∨ b = 2 → BinarySplit)

def ReducedPositive (price : ℕ) :=
  ProductSplit ∨ BinarySplit ∨ ∃ c e, 2*e+5 = 3*(5+c) ∧ volume (5+c) e 5 ≤ price ∧
    (c = 0 → LongChain) ∧ (c = 2 → TwoReturns ∨ ThreeArms)

def ConnectedCharge (price : ℕ) :=
  ProductSplit ∨ ∃ v e, v ≤ e+1 ∧ 2*e+5 ≤ 3*v ∧ volume v e 5 ≤ price

theorem no_product : ¬ProductSplit := by
  rintro ⟨_,m,R,h,c⟩
  exact connected_required m R c h

theorem no_split : ¬BinarySplit := by
  rintro ⟨_,m,R,h,c⟩
  exact binary_bridge_excluded m R h c

theorem no_long_chain : ¬LongChain := by
  rintro ⟨_,p,_,q,d,D,E,a,b⟩
  exact four_consecutive p q d D E a b

theorem no_three_arms : ¬ThreeArms := by
  rintro ⟨a,b,c,s,o,long,mid,short⟩
  have m : c ≠ 3 := by
    intro e
    obtain ⟨_,p,_,D,F,h,H⟩ := mid e
    exact no_outside_cycle p D F h H
  have t : c ≠ 2 := by
    intro e
    obtain ⟨_,p,_,_,H,K,h⟩ := short e
    exact no_two_two_one p H K h
  have h := parallel_arms a b c s o
  simp only [Prod.mk.injEq] at h
  exact no_long_chain (long (by omega))

theorem reduced_floor {price : ℕ} (r : ReducedPositive price) : 25 ≤ price := by
  rcases r with p|b|⟨c,e,a,h,u,v⟩
  · exact (no_product p).elim
  · exact (no_split b).elim
  by_contra! cheap
  rcases cubic_cases c e a (h.trans_lt cheap) with j|k
  · exact no_long_chain (u j.1)
  obtain ⟨i,j,d,s,t,x⟩ := (v k.1).resolve_right no_three_arms
  exact no_split (x (returning_arm i j d s t))

theorem signed_floor {price : ℕ} (r : ConnectedCharge price) : 10 ≤ price := by
  rcases r with p|⟨v,e,a,b,c⟩
  · exact (no_product p).elim
  exact (connected_cost 5 v e a b).trans c

theorem reduced_minima : IsLeast {v | ConnectedCharge v} 10 ∧ IsLeast {v | ReducedPositive v} 25 := by
  refine ⟨⟨.inr ⟨3,2,by decide,by decide,le_rfl⟩,fun _ => signed_floor⟩,
    ⟨.inr (.inr ⟨4,11,by decide,le_rfl,?_,?_⟩),fun _ => reduced_floor⟩⟩ <;> intro h <;> contradiction

theorem exact_binary_prices (signedPrices positivePrices : Set ℕ)
    (signedTree : volume 3 2 5 ∈ signedPrices) (unitGraph : volume 9 11 5 ∈ positivePrices)
    (component : ∀ n ∈ signedPrices, ConnectedCharge n)
    (reduce : ∀ n ∈ positivePrices, ReducedPositive n) :
    IsLeast signedPrices 10 ∧ IsLeast positivePrices 25 ∧
      (25:ℚ)/10 = 5/2 ∧ (17:ℚ)/7 < 5/2 :=
  ⟨⟨signedTree,fun n hn => signed_floor (component n hn)⟩,
   ⟨unitGraph,fun n hn => reduced_floor (reduce n hn)⟩,ratio⟩

theorem larger_bonds (T : Fin 4 → Fin 4 → Bool → ℕ) (a b : Fin 4) (e : Bool) :
    (∑ i, ∑ j, (if a = i then 1 else 0)*T i j e*(if b = j then 1 else 0)) = T a b e ∧
      volume 3 2 5 = 10 := by simp [ite_mul,mul_ite,volume]

end RhoFloor.Track117
