module

public import RhoFloor.Frontier.Track73Symmetry

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

variable {ι : Type}

def shell (a t : ℚ) := a/2 + t^2/(2*a)
def envelope (a T u c : ℚ) := max ((u+c)*shell a 1 - 1) ((u+c)*shell a T - T)

theorem end_bound {a T t p r : ℚ} (ha : 0 < a) (hp : 0 ≤ p)
    (ht : 1 ≤ t) (hT : t ≤ T) (h₁ : p*shell a 1 - r ≤ 0)
    (h₂ : p*shell a T - r*T ≤ 0) :
    p*shell a t - r*t ≤ 0 := by
  rcases (ht.trans hT).eq_or_lt with he|he
  · rw [le_antisymm (hT.trans_eq he.symm) ht,mul_one]; exact h₁
  unfold shell at *
  field_simp at *
  simp only [mul_zero] at h₁ h₂
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) h₁,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) h₂,
    mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hT) (mul_nonneg
      (sub_nonneg.mpr ht) (sub_nonneg.mpr he.le)))]

theorem optimal_margin {a T t : ℚ} (ha : 0 < a) (ht : 1 ≤ t) (hT : t ≤ T) :
    let ρ := max (shell a 1) (shell a T / T)
    shell a t ≤ ρ*t ∧ (T+1)^2 ≤ 4*T*ρ^2 ∧
    (a^2 = T → (T+1)^2 = 4*T*ρ^2) := by
  intro ρ
  have htp : 0 < T := by linarith
  have h₁ : shell a 1 ≤ ρ := le_max_left ..
  have h₂ : shell a T ≤ ρ*T := (div_le_iff₀ htp).mp (le_max_right ..)
  refine ⟨by simpa using sub_nonpos.mp (end_bound ha (p := 1) (r := ρ)
    (by norm_num) ht hT (by linarith) (by linarith)),?_,?_⟩
  · have hu : 0 ≤ shell a 1 := by unfold shell; positivity
    have hv := mul_le_mul h₁ h₂ (show 0 ≤ shell a T by unfold shell; positivity) (hu.trans h₁)
    have hx : (T+1)^2 ≤ 4 * shell a 1 * shell a T := by
      unfold shell; field_simp; nlinarith only [sq_nonneg (a^2-T)]
    linarith only [hx,hv]
  · intro e
    have h : ρ = shell a 1 := by
      apply max_eq_left
      rw [div_le_iff₀ htp]; unfold shell; field_simp; rw [← e]; exact le_of_eq (by ring)
    rw [h,← e]; unfold shell; field_simp; ring

theorem endpoint_cost {a T t u c : ℚ} (ha : 0 < a) (hp : 0 ≤ u+c)
    (ht : 1 ≤ t) (hT : t ≤ T) :
    (u+c)*shell a t - t ≤ envelope a T u c := by
  let z := envelope a T u c
  have h₁ : (u+c)*shell a 1 - 1 ≤ z := le_max_left ..
  have h₂ : (u+c)*shell a T - T ≤ z := le_max_right ..
  rcases (ht.trans hT).eq_or_lt with he|he
  · rw [le_antisymm (hT.trans_eq he.symm) ht]; exact h₁
  change _ ≤ z
  unfold shell at h₁ h₂ ⊢
  field_simp at h₁ h₂ ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hT),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht),
    mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hT) (mul_nonneg
      (sub_nonneg.mpr ht) (sub_nonneg.mpr he.le)))]

def pairB (a : ℚ) (u v : Vec ι) :=
  (a/2) • vecMulVec u u + (1/(2*a)) • vecMulVec v v

def pairE (u v : Vec ι) := (1/2 : ℚ) • (vecMulVec u v + vecMulVec v u)

theorem rank_two [Fintype ι] {a : ℚ} (ha : 0 < a) (u v : Vec ι) :
    Major (pairB a u v) (pairE u v) ∧
    ∀ x : Vec ι, x ⬝ᵥ pairE u v *ᵥ x = (u ⬝ᵥ x)*(v ⬝ᵥ x) ∧
      x ⬝ᵥ pairB a u v *ᵥ x = a/2*(u ⬝ᵥ x)^2 + (v ⬝ᵥ x)^2/(2*a) := by
  have ps (w : Vec ι) : (vecMulVec w w).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star w
  have sy : (vecMulVec u v + vecMulVec v u).IsHermitian := by
    simp [IsHermitian,conjTranspose_eq_transpose_of_trivial,add_comm]
  constructor
  · refine ⟨((ps u).smul (by positivity : 0 ≤ a/2)).add
      ((ps v).smul (by positivity : 0 ≤ 1/(2*a))),sy.smul (star_trivial _),fun x y => ?_⟩
    simp only [pairE,pairB,smul_mulVec,add_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm x u,dotProduct_comm x v,
      dotProduct_comm y u,dotProduct_comm y v]
    field_simp
    linarith only [sq_nonneg (a*(u ⬝ᵥ x) - v ⬝ᵥ y),sq_nonneg (a*(u ⬝ᵥ y) - v ⬝ᵥ x)]
  intro x
  simp only [pairE,pairB,smul_mulVec,add_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
    dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm x u,dotProduct_comm x v]
  constructor <;> ring

def ShapeAt (k : ℕ) (g : Cube ι → Bool) : Prop :=
  ∃ (p : ι) (b : Bool) (l : List (ι × Bool)), l.length + 1 = k ∧
    ∀ x, g x = ((x p ^^ b) ^^ l.all (fun i => x i.1 ^^ i.2))

private theorem spins (l : List Bool) :
    let w := (l.length : ℚ) - 1 + (l.map sign).sum
    1 ≤ sign (l.all id) * w ∧ sign (l.all id) * w ≤ max 1 (2*l.length-1 : ℚ) := by
  have h : let w := (l.length : ℚ) + (l.map sign).sum
           (l.all id = true → w = 0) ∧ (l.all id = false → 2 ≤ w) ∧ w ≤ 2*l.length := by
    induction l with
    | nil => simp
    | cons b l ih =>
      cases b <;> cases e : l.all id <;> simp [sign,e] at ih ⊢ <;> grind
  cases e : l.all id <;> simp [e,sign] at h ⊢ <;> grind

theorem factor [Fintype ι] {g : Cube ι → Bool} {k : ℕ}
    (hk : 2 ≤ k) (hg : ShapeAt k g) {a : ℚ} (ha : 0 < a) :
    ∃ u v : Vec (Option ι), Major (pairB a u v) (pairE u v) ∧ ∀ x,
      let z := liftSign x
      let t := sign (g x) * (z ⬝ᵥ pairE u v *ᵥ z)
      1 ≤ t ∧ t ≤ 2*(k:ℚ)-3 ∧ z ⬝ᵥ pairB a u v *ᵥ z = shell a t := by
  classical
  obtain ⟨p,b,l,hk',hg⟩ := hg
  let u := sign b • unitV (some p)
  let v := ((l.length : ℚ)-1) • unitV (none : Option ι) +
    (l.map fun i => sign i.2 • unitV (some i.1)).sum
  refine ⟨u,v,(rank_two ha u v).1,fun x => ?_⟩
  let z := liftSign x
  let y := l.map (fun i => x i.1 ^^ i.2)
  have hu : u ⬝ᵥ z = sign (x p ^^ b) := by
    simp [u,z,smul_dotProduct,unitV,liftSign,Atlas.signed_xor,mul_comm]
  have hv : v ⬝ᵥ z = (y.length:ℚ) - 1 + (y.map sign).sum := by
    have hs (r : List (ι × Bool)) :
        (r.map fun i => sign i.2 • unitV (some i.1)).sum ⬝ᵥ z =
        (r.map fun i => sign (x i.1 ^^ i.2)).sum := by
      induction r with
      | nil => simp
      | cons i r ih =>
        simp only [List.map_cons,List.sum_cons,add_dotProduct,ih]
        rw [smul_dotProduct,unitV,single_one_dotProduct,Atlas.signed_xor,smul_eq_mul]
        change sign i.2 * sign (x i.1) + _ = _
        rw [mul_comm]
    simp only [v,add_dotProduct,hs,smul_dotProduct,y,List.length_map,List.map_map,
      Function.comp_def,smul_eq_mul]
    simp [z,unitV,liftSign]
  have e : g x = ((x p ^^ b) ^^ y.all id) := by simp [hg,y]
  have len : (y.length:ℚ)+1 = k := by exact_mod_cast (by simp [y,hk'] : y.length+1 = k)
  obtain ⟨he,hb⟩ := (rank_two ha u v).2 z
  dsimp only
  rw [he,hb,e,Atlas.signed_xor,hu,sign_square,← mul_assoc,mul_right_comm (sign (x p ^^ b)),
    ← sq,sign_square,one_mul,mul_one]
  have h := spins y
  have hkq : (2:ℚ) ≤ k := by exact_mod_cast hk
  rw [hv]
  exact ⟨h.1,h.2.trans (max_le (by linarith) (by linarith)),by
    rw [shell,mul_pow,sign_square,one_mul]⟩
