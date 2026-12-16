module

public import RhoFloor.Frontier.Track95Circuit
public import RhoFloor.Frontier.Track95Distance
public import RhoFloor.Frontier.Track88Masks

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n s : ℕ}

def inputMasks (n s b : ℕ) : Cube n →ₗ[F] Cube s where
  toFun x i := rawBit x (2*(s-i.val)+b)
  map_add' x y := funext fun _ => raw_add x y _
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    unfold rawBit; split <;> simp

def prior (s j : ℕ) (z : Cube s) :=
  if h : 0 < j ∧ j ≤ s then z ⟨s-j,by omega⟩ else 0

def products (x : Cube n) (i : Fin s) :=
  node (heap n x) (2*(s-i.val)) * node (heap n x) (2*(s-i.val)+1)

theorem earlier (s b : ℕ) :
    triangularOffset (fun i z => prior s (2*(s-i.val)+b) z) := by
  intro i
  unfold prior
  by_cases h : 0 < 2*(s-i.val)+b ∧ 2*(s-i.val)+b ≤ s
  · simp only [dite_eq_left h]
    exact ⟨Deg.coord _,fun _ _ e => e _ (by simp only [Fin.lt_def]; omega)⟩
  simp only [dite_eq_right h]
  exact ⟨Deg.const ..,fun _ _ _ => trivial⟩

private theorem wire (x : Cube n) (j : ℕ) (hj : 2 ≤ j) (hm : j ≤ 2*(n/2)+1) :
    rawBit x j + prior (n/2) j (products x) = node (heap n x) j := by
  have e := heap_equation (heap n x) j hj
  rw [show unheap (heap n x) = x from (heap n).symm_apply_apply x] at e
  rw [e,show node (heap n x) j = rawBit (heap n x) j by simp [node,hm]]
  by_cases h : j ≤ n/2
  · have h' : 0 < j ∧ j ≤ n/2 := by omega
    simp only [prior,dite_eq_left h',products,Nat.sub_sub_self h,cancel]
  simp [prior,h,node,show ¬2*j ≤ 2*(n/2)+1 by omega]

theorem heap_circuit (hn : 2 ≤ n) : mc n (n/2) rootBit := by
  let last : Fin (n/2) := ⟨n/2-1,by omega⟩
  refine ⟨inputMasks _ _ 0,inputMasks _ _ 1,_,_,products,(fun y => y last),0,
    earlier _ 0,earlier _ 1,Deg.coord _,?_,?_⟩
  · intro x i
    simp only [products,inputMasks,LinearMap.coe_mk,AddHom.coe_mk,add_zero]
    rw [wire x _ (by omega) (by omega),wire x _ (by omega) (by omega)]
  intro x
  simp [last,products,rootBit,show n/2-(n/2-1) = 1 by omega]

theorem half_threshold (hn : 2 ≤ n) (hs : 2*s < n) :
    (∀ f, mc n s f → ∃ U : Submodule F (Cube n),
      Module.finrank F U = min (n-2*s) (n/2) ∧ ∀ u ∈ U, ∀ x y,
        f (x+u)+f x = f (y+u)+f y) ∧ mc n (n/2) rootBit ∧
    (𝔼 x : Cube n, val (rootBit x)) = 1/4 ∧ 0 < min (n-2*s) (n/2) := by
  refine ⟨fun f hf => ?_,heap_circuit hn,heap_quarter hn,by omega⟩
  obtain ⟨_,U,_,t,_,_,dim,_,_,h⟩ := below_half hf
  refine ⟨U,dim,?_⟩
  intro u hu x y
  rw [h u hu,h u hu y]
  exact (show ∀ a b c : F, a+c+a = b+c+b by decide) _ _ _

theorem raw_cover (h p k t : ℕ) :
    4*2^(p*k)*Nat.choose h (p+t)*2^(p+t) ≤ (4:ℕ)*2^(h+p+t)*2^(p*k) ∧
    p*k+(p+t)+h+k*t = k*(p+t)+h+p+t := by
  refine ⟨?_,by ring⟩
  rw [add_assoc h, pow_add _ h]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))).trans_eq
    (by ring)

theorem leaf_certificate :
    (2:ℚ)^16 * (3/2^7)^3 < 1 ∧
    (2:ℚ)^6 * (3/2^5)^2 < 1 ∧
    (2:ℚ)^4 * (3/2^3)^3 < 1 ∧
    (3*2^2-2:ℚ)/4^2 = 5/8 ∧ (2:ℚ)^3*(5/8)^6 < 1 := by norm_num

theorem square_root_row (n d : ℕ) (hd : 4*n ≤ d*d) (hn : 3 ≤ n) (hle : d ≤ n) :
    4*2^((n-d)*(d+1))*3^n < (2:ℕ)^(d*n) := by
  have h : 2+(n-d)*(d+1)+2*n < d*n := by
    have := Nat.sub_add_cancel hle
    nlinarith [congrArg (fun z => z*d) this]
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  rw [pow_add,pow_add,pow_mul _ 2 n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) n)

open scoped Classical
theorem random_leaves {d h : ℕ} (hd : d ≤ n)
    (offset : FlatIndex n d → ℕ → Masks n h → Cube d × Cube d)
    (past : ∀ p i x y, (∀ j : Fin h, j.val < i → x j = y j) → offset p i x = offset p i y)
    (l : ℕ) (cover : 2^n ≤ l*2^(d-1)) (pos : 1 ≤ d) :
    let _ := maskSpace n h
    let event := fun p : FlatIndex n d => alive (triangular p.1 (offset p)) h
    ((univ.biUnion event).card : ℝ) / Fintype.card (Masks n h) ≤
      4*2^((n-d)*(d+1))*((3*2^d-2:ℝ)/4^d)^h ∧ 2^(n-d+1) ≤ l :=
  ⟨random_union hd offset past,leaf_floor pos hd l cover⟩

end RhoFloor.Track95
