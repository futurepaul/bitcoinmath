module

public import RhoFloor.Frontier.Track66AndXor
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track60 RangeAvoidanceDeepFloor

def telescoping (N d : ℕ) (t : ℕ) : ℚ :=
  1/12 + 246*d/5 * (1/((N:ℚ)-t) - 1/N)

theorem telescope_step {N d t : ℕ} (ht : t+1 < N) :
    telescoping N d (t+1) - telescoping N d t =
      246*d/(5*((N:ℚ)-t)*((N:ℚ)-t-1)) := by
  have hn : (t:ℚ)+1 < N := by exact_mod_cast ht
  have h1 : (N:ℚ)-t-1 ≠ 0 := by linarith
  have h2 : (N:ℚ)-t ≠ 0 := by linarith
  unfold telescoping
  rw [Nat.cast_add, Nat.cast_one, ← sub_sub]
  have h3 : (N:ℚ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) t]
  field_simp
  ring

theorem andXor_telescoping_avoid {N m : ℕ} (G : AndXorGen m N) (he : Even N)
    (hN : 650*(2*m+1) ≤ N) : ∃ y, Avoids G.eval y := by
  obtain ⟨T,hT⟩ := he
  let d := 2*m+1
  let u := telescoping N d
  have hd : 0 < (d:ℚ) := by unfold d; positivity
  have hn : (650:ℚ)*d ≤ N := by exact_mod_cast hN
  have he' : (N:ℚ) = T + T := by exact_mod_cast hT
  have ht : (0:ℚ) < T := by linarith
  have hz : u 0 = 1/12 := by simp [u,telescoping]
  have hc : Fintype.card (Coord m) = d := by simp [d,Coord]; omega
  have hstep (t : ℕ) (hlt : t < T) :
      let n := (Fintype.card (Fin N) : ℚ) - t
      0 < u (t+1) - u t ∧ 2 * (12*d : ℚ) ≤ 1/5*n ∧
        (12*d : ℚ) ≤ (1-(1/5)^2) * (u (t+1) - u t) * n^2 := by
    simp only [Fintype.card_fin, u]
    rw [telescope_step (by omega : t+1 < N)]
    have hl : (t : ℚ) < T := by exact_mod_cast hlt
    have h1 : 0 < (N:ℚ)-t-1 := by
      have hh : (t:ℚ)+1 ≤ T := by exact_mod_cast hlt
      linarith
    have h2 : 0 < (N:ℚ)-t := by linarith
    refine ⟨by positivity,by linarith,?_⟩
    field_simp
    nlinarith
  have hs : (Fintype.card (Coord m) : ℚ)/u 0 ≤ 12*d := by rw [hz,hc]; exact le_of_eq (by ring)
  obtain ⟨L,hL,s,hs',hp,_⟩ := bss_schedule (left G) (right G)
    (regularized_cov_posDef _ _) (reg_dominates _ _) u T
    (by rw [Fintype.card_fin]; omega) (by positivity)
    (by rw [hz]; norm_num) hs (fun t ht => ⟨1/5, by norm_num, by norm_num, hstep t ht⟩)
  have hu : u T = 1/12 + 246*d/(5*(N:ℚ)) := by
    unfold u telescoping
    rw [he',add_sub_cancel_right]
    field_simp
    ring
  have hn' : 0 < (N:ℚ) := by linarith
  have hb : u T ≤ 4/25 := by rw [hu]; field_simp; linarith
  refine certificate_avoid G (by rw [hu]; positivity) ?_ hL hs' hp
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (by positivity))
  unfold d at hn
  push_cast at hn
  linarith

variable {m N : ℕ}
def flipRight (x : Vec (Coord m)) : Vec (Coord m) :=
  Sum.elim (fun i => x (.inl i)) (fun i => -x (.inr i))

/-- Bipartite reflection exchanges both signs of the selected matrix. -/
theorem two_sided_certificate (G : AndXorGen m N) (L : Finset (Fin N)) (s : Fin N → ℚ)
    (u : ℚ) (hp : (u • reg (left G) (right G) - signedSum (left G) (right G) L s).PosDef) :
    (u • reg (left G) (right G) + signedSum (left G) (right G) L s).PosDef := by
  have hm : (signedSum (left G) (right G) L s).IsHermitian := by
    unfold signedSum IsHermitian
    rw [conjTranspose_sum]
    exact sum_congr rfl fun i _ => by rw [conjTranspose_smul,star_trivial,(cross_symm _ _).eq]
  have hd : (u • reg (left G) (right G)).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,(regularized_cov_posDef _ _).1.eq]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hd.add hm,fun x hx => ?_⟩
  rw [star_trivial]
  have hn : flipRight x ≠ 0 := by
    intro he
    apply hx
    funext j
    cases j with
    | inl i => exact congrFun he (.inl i)
    | inr i => simpa [flipRight] using congrFun he (.inr i)
  have hl (i) : left G i ⬝ᵥ flipRight x = left G i ⬝ᵥ x := by simp [left,flipRight]
  have hr (i) : right G i ⬝ᵥ flipRight x = -(right G i ⬝ᵥ x) := by
    simp [right,flipRight,add_dotProduct,single_dotProduct]
    ring
  have he : flipRight x ⬝ᵥ flipRight x = x ⬝ᵥ x := by
    simp [dotProduct,flipRight,Fintype.sum_sum_type]
  have hc (i) : flipRight x ⬝ᵥ cross (left G i) (right G i) *ᵥ flipRight x =
      -(x ⬝ᵥ cross (left G i) (right G i) *ᵥ x) := by
    simp only [cross_mv,dotProduct_add,dotProduct_smul,smul_eq_mul,hl,hr,
      dotProduct_comm (flipRight x) (left G i),dotProduct_comm (flipRight x) (right G i),
      dotProduct_comm x (left G i),dotProduct_comm x (right G i)]
    ring
  have hq := qpos hp hn
  simp only [sub_mulVec,add_mulVec,smul_mulVec,dotProduct_sub,dotProduct_add,dotProduct_smul,
    smul_eq_mul,reg,one_mulVec,signedSum,sum_mulVec,dotProduct_sum,cov_q,hl,hr,he,hc,
    neg_sq,mul_neg,sum_neg_distrib,sub_neg_eq_add] at hq ⊢
  exact hq
