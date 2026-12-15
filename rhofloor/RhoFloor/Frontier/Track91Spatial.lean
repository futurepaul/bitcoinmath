module
public import RhoFloor.Frontier.Track91Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

abbrev Site (k : ℕ) := V3 k × V3 k
abbrev Slot (k : ℕ) := Bool × Site k
abbrev Bits (k : ℕ) := Slot k → ZMod 2
abbrev Image (k : ℕ) := Site k → F4

variable {k r : ℕ}

def rows (x : Bits k) (t : Bool) (u : V3 k) := ∑ v, x (t,u,v)
def cols (x : Bits k) (t : Bool) (v : V3 k) := ∑ u, x (t,u,v)

def E (x : Bits k) (p : Slot k) :=
  (∑ v ∈ univ.erase p.2.2, x (p.1,p.2.1,v)) * cols x p.1 p.2.2 +
    x p * (∑ u ∈ univ.erase p.2.1, x (p.1,u,p.2.2))

def outerBits (x y : Bits k) (p : Slot k) := rows x p.1 p.2.1 * cols y p.1 p.2.2

theorem error_formula (x : Bits k) : E x = outerBits x x + x := by
  funext ⟨t,u,v⟩
  simp only [E,outerBits,Pi.add_apply,sum_erase_eq_sub (mem_univ _)]
  exact (show ∀ a b c : ZMod 2, (a-c)*b+c*(b-c)=a*b+c by decide) (rows x t u) (cols x t v) _

theorem error_support (x : Bits k) (h : (nz x).card ≤ r) :
    (nz (E x)).card ≤ min (2*(3^k)^2) (r*(r-1)) := by
  let cross (p : Slot k × Slot k) : Slot k := (p.1.1,p.1.2.1,p.2.2.2)
  have he : nz (E x) ⊆ (nz x).offDiag.image cross := by
    rintro ⟨t,u,v⟩ hp
    have hn := in_nz.mp hp
    simp only [E] at hn
    by_cases h₁ : (∑ w ∈ univ.erase v, x (t,u,w)) * cols x t v = 0
    · rw [h₁,zero_add] at hn
      obtain ⟨z,hz,he⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
      exact mem_image.mpr ⟨((t,u,v),(t,z,v)),mem_offDiag.mpr ⟨in_nz.mpr (left_ne_zero_of_mul hn),
        in_nz.mpr he,fun eq => (mem_erase.mp hz).1 (congrArg (fun p : Slot k => p.2.1) eq.symm)⟩,rfl⟩
    obtain ⟨w,hw,he⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h₁)
    obtain ⟨z,_,hh⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h₁)
    exact mem_image.mpr ⟨((t,u,w),(t,z,v)),mem_offDiag.mpr ⟨in_nz.mpr he,in_nz.mpr hh,
      fun eq => (mem_erase.mp hw).1 (congrArg (fun p : Slot k => p.2.2) eq)⟩,rfl⟩
  refine le_min ?_ (((card_le_card he).trans card_image_le).trans ?_)
  · simpa [Slot,Site,sq] using card_le_univ (nz (E x))
  rw [offDiag_card]
  simpa only [Nat.mul_sub,Nat.mul_one] using Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

def embed := algebraMap (ZMod 2) F4
def basisBit (t : Bool) : F4 := if t then f4Omega else 1
def encode (x : Bits k) (p : Site k) := ∑ t, basisBit t * embed (x (t,p))
def unpack (d : Image k) (p : Slot k) := if p.1 then (d p.2).im else (d p.2).re

theorem encode_pair (x : Bits k) (p : Site k) :
    encode x p = ⟨x (false,p),x (true,p)⟩ := by
  rw [encode,Fintype.sum_bool]
  exact (show ∀ a b : ZMod 2, basisBit true * embed b + basisBit false * embed a =
    (⟨a,b⟩ : F4) by decide +kernel) _ _

theorem unpack_encode (x : Bits k) : unpack (encode x) = x := by
  funext ⟨t,p⟩
  cases t <;> simp [unpack,encode_pair]

theorem encode_unpack (x : Image k) : encode (unpack x) = x := by
  funext p; rw [encode_pair]; rfl

def wave (e : ZMod 3) (f x : Site k) := phase e f.1 x.1 * phase e f.2 x.2
def spec (e : ZMod 3) (a : Image k) (f : Site k) := ∑ x, wave e f x * a x
def L (x : Bits k) := spec 1 (encode x)
def H (a b : Bits k) := L (outerBits a b)
def S (x : Bits k) := H x x
def beta (a b : Bits k) := H a b + H b a

theorem spec_inverse {e : ZMod 3} (he : e ≠ 0) (a : Image k) :
    spec e (spec (-e) a) = a := by
  have orth (f g : Site k) : ∑ x, wave e f x * wave (-e) x g = if f=g then 1 else 0 := by
    rcases f with ⟨f,b⟩
    rcases g with ⟨g,c⟩
    rw [Fintype.sum_prod_type]
    simp only [wave,mul_mul_mul_comm (phase e f _) (phase e b _),← Finset.mul_sum,
      ← Finset.sum_mul,orthogonality he]
    by_cases h : f = g <;> simp [h]
  funext f
  unfold spec
  simp only [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul,orth,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem L_injective : Function.Injective (L (k := k)) := by
  have e (x : Bits k) : unpack (spec (-1) (L x)) = x := by
    have h := spec_inverse (show (-1 : ZMod 3) ≠ 0 by decide) (encode x)
    rw [neg_neg] at h
    rw [L,h,unpack_encode]
  exact Function.LeftInverse.injective (g := fun y => unpack (spec (-1) y)) e

theorem L_add (x y : Bits k) : L (x+y) = L x + L y := by
  funext f
  simp only [L,spec,encode,Pi.add_apply,map_add,mul_add,sum_add_distrib]

theorem L_zero : L (0 : Bits k) = 0 := by
  funext f; simp [L,spec,encode]

theorem char_two (x : Image k) : x+x = 0 := funext fun _ => f4_double _

theorem spatial_repair (x : Bits k) : S x + L (E x) = L x := by
  rw [error_formula,L_add,S,H,← add_assoc,char_two,zero_add]

def halfFT (a : V3 k → ZMod 2) (f : V3 k) := ∑ u, phase 1 f u * embed (a u)

theorem half_product (a b : Bits k) (f g : V3 k) :
    H a b (f,g) = ∑ t, basisBit t * (halfFT (rows a t) f * halfFT (cols b t) g) := by
  unfold H L spec encode
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type,halfFT,halfFT,Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [outerBits,wave,map_mul]
  ac_rfl

theorem H_left (a b c : Bits k) : H (a+b) c = H a c + H b c := by
  rw [H,H,H,← L_add]
  congr 1
  funext p; simp [outerBits,rows,sum_add_distrib,add_mul]

theorem H_right (a b c : Bits k) : H a (b+c) = H a b + H a c := by
  rw [H,H,H,← L_add]
  congr 1
  funext p; simp [outerBits,cols,sum_add_distrib,mul_add]

theorem polarize (a b : Bits k) : S (a+b) = S a + S b + beta a b := by
  rw [S,S,S,H_left,H_right,H_right,beta]
  ac_rfl

def atom (p : Slot k) : Bits k := Pi.single p 1

theorem row_atom (a c : Bool) (u v i : V3 k) :
    rows (atom (a,u,v)) c i = if c=a ∧ i=u then 1 else 0 := by
  by_cases h : c=a <;> by_cases l : i=u <;> simp [rows,atom,Pi.single_apply,h,l]

theorem col_atom (a c : Bool) (u v j : V3 k) :
    cols (atom (a,u,v)) c j = if c=a ∧ j=v then 1 else 0 := by
  by_cases h : c=a <;> by_cases l : j=v <;> simp [cols,atom,Pi.single_apply,h,l]

theorem single_outer (p q : Slot k) :
    outerBits (atom p) (atom q) =
      if p.1 = q.1 then atom (p.1,p.2.1,q.2.2) else 0 := by
  rcases p with ⟨a,u,v⟩
  rcases q with ⟨b,w,z⟩
  funext ⟨c,i,j⟩
  simp only [outerBits,row_atom,col_atom]
  simp only [ite_apply,atom,Pi.single_apply,Prod.mk.injEq,Pi.zero_apply]
  split_ifs <;> simp_all

theorem single_correct (p : Slot k) : S (atom p) = L (atom p) := by
  rw [S,H,single_outer,ite_eq_left rfl]

end RhoFloor.Track91
