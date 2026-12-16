module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

def z0 (x : Cube 11) := x 0*x 1
def z1 (x : Cube 11) := z0 x*(z0 x+1+x 2)
def z2 (x : Cube 11) := (z1 x+x 3)*(z1 x+x 4)
def z3 (x : Cube 11) := z2 x*(z2 x+1+x 5)

def sparseRoot (x : Cube 11) : ℕ → Bit
  | 0 => z0 x
  | 1 => z1 x
  | 2 => z2 x
  | 3 => z3 x
  | _+4 => 0

def oldMask (t i : ℕ) (_side : Bool) : Bit := if i+1 = t then 1 else 0

theorem sparse_edges :
    (∀ t < 162, ∀ i, i+1 < t → ∀ side, oldMask t i side = 0) ∧
    (∀ t < 161, ∀ side, oldMask (t+1) t side = 1) ∧
    (∀ x : Cube 11, ∀ i, 4 ≤ i →
      sparseRoot x i = sparseRoot x (i-1)*(sparseRoot x (i-1)+1)) := by
  refine ⟨fun _ _ _ h _ => by simp [oldMask,h.ne],by simp [oldMask],?_⟩
  intro x i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [sparseRoot]
  exact (show ∀ a : Bit, 0 = a*(a+1) by unfold Bit; decide) _

def cubic (a : Bit) (x : Cube 3) := (a+x 0)*(a+x 1)*x 2

theorem third_test (a : Bit) : ¬ Degree 2 (cubic a) := by
  intro d
  let u : Cube 3 := ![1,0,0]
  let v : Cube 3 := ![0,1,0]
  let w : Cube 3 := ![0,0,1]
  have h := (degree_base _).mp ((degree_step 0 _).mp ((degree_step 1 _).mp d u) v) w 0
  have ne : ∀ b : Bit, derivBit (derivBit (cubic b) u) v w ≠
      derivBit (derivBit (cubic b) u) v 0 := by
    unfold u v w derivBit cubic Bit
    decide +kernel
  exact ne a h

def firstThree (x : Cube 3) : Cube 11 := ![x 0,x 1,x 2,0,0,0,0,0,0,0,0]
def nextThree (x : Cube 3) : Cube 11 := ![0,0,0,x 0,x 1,x 2,0,0,0,0,0]

theorem embeds_add (x y : Cube 3) :
    firstThree (x+y) = firstThree x+firstThree y ∧ nextThree (x+y) = nextThree x+nextThree y := by
  constructor <;> funext i <;> fin_cases i <;> simp [firstThree,nextThree]

def quadraticOn (L : Dual Bit (Cube 11)) (c : Bit) (f : Cube 11 → Bit) :=
  ∃ g, Degree 2 g ∧ ∀ x, L x = c → f x = g x

theorem sparse_obstruction (L : Dual Bit (Cube 11)) (nz : L ≠ 0) (c : Bit) :
    ∃ t < 162, ¬ quadraticOn L c (fun x => sparseRoot x t) := by
  have clean (x y : Bit) : x*(x+1+y) = x*y := by revert x y; unfold Bit; decide
  by_cases free : ∀ y, L (nextThree y) = 0
  · have onto : ∃ x, L x ≠ 0 := by by_contra! h; exact nz (LinearMap.ext h)
    obtain ⟨x,hx⟩ := onto
    let u := c • x
    have hu : L u = c := by
      rw [show u = c • x from rfl,map_smul,smul_eq_mul,
        (show ∀ x : Bit, x ≠ 0 → x = 1 by unfold Bit; decide) _ hx,mul_one]
    refine ⟨3,by decide,?_⟩
    rintro ⟨g,d,h⟩
    change ∀ x, L x = c → z3 x = g x at h
    have dd := degree_map (degree_shift _ _ d u) nextThree (fun p q => (embeds_add p q).2)
    apply third_test (z1 u)
    have q := degree_shift _ _ dd (![u 3,u 4,u 5] : Cube 3)
    convert q using 1
    funext y
    rw [← h _ (by rw [map_add,free,hu,zero_add]),z3,clean]
    have h0 := bit_cancel (u 3)
    have h1 := bit_cancel (u 4)
    have h2 := bit_cancel (u 5)
    simp [z2,z1,z0,cubic,nextThree,add_assoc,h0,h1,h2]
  push Not at free
  obtain ⟨y,hy⟩ := free
  let v := nextThree y
  have hv : L v = 1 := (show ∀ t : Bit, t ≠ 0 → t = 1 by unfold Bit; decide) _ hy
  let lift (x) := firstThree x - (L (firstThree x)) • v
  have add (x y) : lift (x+y) = lift x+lift y := by
    simp only [lift,(embeds_add x y).1,map_add,add_smul]
    abel
  refine ⟨1,by decide,?_⟩
  rintro ⟨g,d,h⟩
  change ∀ x, L x = c → z1 x = g x at h
  apply third_test 0
  convert degree_map (degree_shift _ _ d (c • v)) lift add using 1
  funext x
  rw [← h _ (by simp [lift,hv]),z1,clean]
  simp [lift,v,z0,cubic,firstThree,nextThree]

theorem sparse_parameters :
    Nat.card ({L : Dual Bit (Cube 11) // L ≠ 0} × Bit) = 4094 ∧
    2*10+1+((10+1)*11+2*10)/(10-(2+2+4)-1) = (162:ℕ) := by
  let _ := Fintype.ofInjective (fun f : Dual Bit (Cube 11) => ⇑f) DFunLike.coe_injective
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_subtype_compl (fun L : Dual Bit (Cube 11) => L = 0)]
  rw [Module.card_eq_pow_finrank (K := Bit) (V := Dual Bit (Cube 11)),Subspace.dual_finrank_eq]
  simp [Cube,Bit,ZMod.card]

end
end RhoFloor.Track119
