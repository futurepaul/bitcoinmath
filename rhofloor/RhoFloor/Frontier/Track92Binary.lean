module
public import RhoFloor.Frontier.Track92Ordinary

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Module LinearMap Submodule

abbrev Bit := ZMod 2

def slotU : Word Bit 6 →ₗ[Bit] Row Bit 5 where
  toFun z := (![z 0 + z 5,z 1,z 2,0,z 3], ![z 0,z 1,z 2,0,z 4], 0)
  map_add' := by intros; ext i <;> fin_cases i <;> simp; abel
  map_smul' := by intros; ext i <;> fin_cases i <;> simp [mul_add]

def slotV : Word Bit 6 →ₗ[Bit] Row Bit 5 where
  toFun z := (![z 0,z 1 + z 5,z 2,z 3,0], 0, ![z 0,z 1,z 2,0,z 4])
  map_add' := by intros; ext i <;> fin_cases i <;> simp; abel
  map_smul' := by intros; ext i <;> fin_cases i <;> simp [mul_add]

def slotW : Word Bit 6 →ₗ[Bit] Row Bit 5 where
  toFun z := (0, ![z 0,z 1,z 2 + z 5,z 3,0], ![z 0,z 1,z 2,z 4,0])
  map_add' := by intros; ext i <;> fin_cases i <;> simp; abel
  map_smul' := by intros; ext i <;> fin_cases i <;> simp [mul_add]

def slotS : Word Bit 6 →ₗ[Bit] Row Bit 5 where
  toFun z := (![z 0,z 1,z 2,z 3,z 4], ![z 0,z 1,z 2,z 3,z 5], ![z 0,z 1,z 2,z 4,z 5])
  map_add' := by intros; ext i <;> fin_cases i <;> simp
  map_smul' := by intros; ext i <;> fin_cases i <;> simp

private theorem cancelBit (x y : Bit) : x + (x+y) = y := by
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

private theorem recoverBit (x y z : Bit) : x + (y + x + z) + z = y := by
  rw [← add_assoc,add_comm y x,cancelBit,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem six_spans : slotU.range ⊔ slotV.range ⊔ slotW.range = ⊤ := by
  apply eq_top_iff.mpr
  rintro ⟨a,b,c⟩ _
  let u : Word Bit 6 := ![b 0,b 1,a 2,a 4,b 4,a 0 + b 0 + c 0]
  let v : Word Bit 6 := ![c 0,c 1,0,a 3,c 4,a 1 + b 1 + c 1]
  let w : Word Bit 6 := ![0,0,c 2,b 3,c 3,b 2 + a 2 + c 2]
  refine mem_sup.mpr ⟨_,mem_sup.mpr ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩,_,⟨w,rfl⟩,?_⟩
  ext i <;> fin_cases i <;> simp [slotU,slotV,slotW,u,v,w,recoverBit]
  · rw [add_comm (c 1),← add_assoc,recoverBit]
  · rw [add_comm (c 2),← add_assoc,recoverBit]

def binaryN : NonFano Bit 5 6 where
  U := slotU.range
  V := slotV.range
  W := slotW.range
  S := slotS.range
  gateway := by decide
  sizeU := word_price _
  sizeV := word_price _
  sizeW := word_price _
  sizeS := word_price _
  parentU := by
    rintro _ ⟨z,rfl⟩
    refine mem_sup.mpr ⟨_,⟨(slotU z).1,rfl⟩,_,⟨(slotU z).2.1,rfl⟩,?_⟩
    ext <;> simp [ax,bx,slotU]
  parentV := by
    rintro _ ⟨z,rfl⟩
    refine mem_sup.mpr ⟨_,⟨(slotV z).1,rfl⟩,_,⟨(slotV z).2.2,rfl⟩,?_⟩
    ext <;> simp [ax,cx,slotV]
  parentW := by
    rintro _ ⟨z,rfl⟩
    refine mem_sup.mpr ⟨_,⟨(slotW z).2.1,rfl⟩,_,⟨(slotW z).2.2,rfl⟩,?_⟩
    ext <;> simp [bx,cx,slotW]
  getA := by
    rintro _ ⟨x,rfl⟩
    let t : Word Bit 6 := ![x 0,x 1,x 2,x 3,x 4,0]
    refine mem_sup.mpr ⟨_,⟨t,rfl⟩,_,⟨t,rfl⟩,?_⟩
    ext i <;> fin_cases i <;> simp [ax,slotS,slotW,t,CharTwo.add_self_eq_zero]
  getB := by
    rintro _ ⟨x,rfl⟩
    let s : Word Bit 6 := ![x 0,x 1,x 2,x 3,0,x 4]
    let t : Word Bit 6 := ![x 0,x 1,x 2,x 3,x 4,0]
    refine mem_sup.mpr ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,?_⟩
    ext i <;> fin_cases i <;> simp [bx,slotS,slotV,s,t,CharTwo.add_self_eq_zero]
  getC := by
    rintro _ ⟨x,rfl⟩
    let s : Word Bit 6 := ![x 0,x 1,x 2,0,x 3,x 4]
    let t : Word Bit 6 := ![x 0,x 1,x 2,x 3,x 4,0]
    refine mem_sup.mpr ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,?_⟩
    ext i <;> fin_cases i <;> simp [cx,slotS,slotU,s,t,CharTwo.add_self_eq_zero]
  triple := six_spans

def attainable (r : ℝ) : Prop := ∃ (K : Type) (_ : Field K) (B M : ℕ),
  0 < B ∧ Nonempty (Fano K B M) ∧ Nonempty (NonFano K B M) ∧ r = (B : ℝ)/M

theorem vector_capacity : IsGreatest {r : ℝ | attainable r} (5/6) := by
  refine ⟨⟨Bit,inferInstance,5,6,by decide,⟨binaryF (by decide)⟩,⟨binaryN⟩,by norm_num⟩,?_⟩
  rintro _ ⟨K,inst,B,M,hb,⟨f⟩,⟨n⟩,rfl⟩
  have hm : 0 < M := hb.trans_le f.gateway
  have := common_field f n
  apply (div_le_div_iff₀ (by exact_mod_cast hm) (by norm_num)).mpr
  norm_cast
  omega

end RhoFloor.Track92
