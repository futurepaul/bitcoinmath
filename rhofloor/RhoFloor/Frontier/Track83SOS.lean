module

public import RhoFloor.Frontier.Track83Avoid

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

def polyCert (a t u p r q : ℚ) :=
  p*q*(1+q+q^2)^2 - ((u*shell a t-t+r)*(1+q+q^2) +
    shell a t*(q+q^2))*(1+2*q+3*q^2+2*q^3)

theorem sos_sound {a t u p r q : ℚ} (hq : 0 ≤ q)
    (h : 0 ≤ polyCert a t u p r q) :
    (u+tilt q)*shell a t - t ≤ -r+p*payment false q := by
  have e : payment false q = q*(1+q+q^2)/(1+2*q+3*q^2+2*q^3) := by
    change charge q (tilt q) = _
    have hp : 0 < 1+(1+tilt q)*q := by have := (tilt_identity hq).1; positivity
    rw [charge,div_eq_div_iff hp.ne' (by positivity)]
    unfold tilt; field_simp; ring
  rw [e,tilt]
  field_simp
  unfold polyCert at h
  linarith only [h]

private theorem one_pass {a T u p r : ℚ} {C : ℕ} (hu : 0 < u) (hp : 0 ≤ p)
    (hc : p < C*r*u)
    (h : ∀ q : ℚ, 0 ≤ q → 0 ≤ polyCert a 1 u p r q ∧ 0 ≤ polyCert a T u p r q) :
    Plan false C u p (envelope a T u) := by
  refine ⟨hu,fun d hd => ⟨fun n => -(n:ℚ)*r,⟨hp,by simp,?_⟩,?_⟩⟩
  · intro n q hq _
    have he := max_le (sos_sound hq (h q hq).1) (sos_sound hq (h q hq).2)
    rw [envelope,Nat.cast_add,Nat.cast_one]
    linarith only [he]
  push_cast
  field_simp
  linarith only [mul_lt_mul_of_pos_left hc (show (0:ℚ) < d by positivity)]

private theorem sos3_1 {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ polyCert (5/2) 1 (7/25) (31/10) (297/500) q := by
  have eq : polyCert (5/2) 1 (7/25) (31/10) (297/500) q =
      0 + 33/20*q + (37/20 - 1000*(0))*q^2 +
      (0)*q^2*(q-10)^2*(2*q+10) +
      q^3*(1/5*(q-21/8)^2 + (43/64)) := by
    unfold polyCert shell
    ring
  rw [eq]
  norm_num
  positivity

private theorem sos3_3 {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ polyCert (5/2) 3 (7/25) (31/10) (297/500) q := by
  have eq : polyCert (5/2) 3 (7/25) (31/10) (297/500) q =
      194/125 + 2353/500*q + (3181/500 - 1000*(0))*q^2 +
      (0)*q^2*(q-10)^2*(2*q+10) +
      q^3*(13/125*(q-645/104)^2 + (95031/104000)) := by
    unfold polyCert shell
    ring
  rw [eq]
  norm_num
  positivity

theorem arbitrary3 : Plan false 19 (7/25) (31/10) (envelope (5/2) 3 (7/25)) :=
  one_pass (r := 297/500) (by norm_num) (by norm_num) (by norm_num)
    fun _ h => ⟨sos3_1 h,sos3_3 h⟩

private theorem sos4_1 {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ polyCert (7/2) 1 (1/5) (41/10) (87/140) q := by
  have eq : polyCert (7/2) 1 (1/5) (41/10) (87/140) q =
      0 + 309/140*q + (353/140 - 1000*(0))*q^2 +
      (0)*q^2*(q-10)^2*(2*q+10) +
      q^3*(11/35*(q-177/88)^2 + (38543/24640)) := by
    unfold polyCert shell
    ring
  rw [eq]
  norm_num
  positivity

private theorem sos4_5 {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ polyCert (7/2) 5 (1/5) (41/10) (87/140) q := by
  have eq : polyCert (7/2) 5 (1/5) (41/10) (87/140) q =
      116/35 + 1221/140*q + (1697/140 - 1000*(32243/2800000))*q^2 +
      (32243/2800000)*q^2*(q-10)^2*(2*q+10) +
      q^3*(87757/1400000*(q-2086355/175514)^2 + (249/28 - 87757/1400000*(2086355/175514)^2)) := by
    unfold polyCert shell
    ring
  rw [eq]
  norm_num
  positivity

theorem arbitrary4 : Plan false 33 (1/5) (41/10) (envelope (7/2) 5 (1/5)) :=
  one_pass (r := 87/140) (by norm_num) (by norm_num) (by norm_num)
    fun _ h => ⟨sos4_1 h,sos4_5 h⟩

private theorem sos5_1 {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ polyCert (9/2) 1 (4/25) (53/10) (28/45) q := by
  have eq : polyCert (9/2) 1 (4/25) (53/10) (28/45) q =
      0 + 529/180*q + (211/60 - 1000*(0))*q^2 +
      (0)*q^2*(q-10)^2*(2*q+10) +
      q^3*(26/45*(q-217/208)^2 + (86501/24960)) := by
    unfold polyCert shell
    ring
  rw [eq]
  norm_num
  positivity

private theorem sos5_7 {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ polyCert (9/2) 7 (4/25) (53/10) (28/45) q := by
  have eq : polyCert (9/2) 7 (4/25) (53/10) (28/45) q =
      386/75 + 11741/900*q + (5519/300 - 1000*(0))*q^2 +
      (0)*q^2*(q-10)^2*(2*q+10) +
      q^3*(46/225*(q-1925/368)^2 + (578511/73600)) := by
    unfold polyCert shell
    ring
  rw [eq]
  norm_num
  positivity

theorem arbitrary5 : Plan false 54 (4/25) (53/10) (envelope (9/2) 7 (4/25)) :=
  one_pass (r := 28/45) (by norm_num) (by norm_num) (by norm_num)
    fun _ h => ⟨sos5_1 h,sos5_7 h⟩
