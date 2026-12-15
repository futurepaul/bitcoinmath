module

public import RhoFloor.Frontier.Track76Optima

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Wall
open Track76 Track76.Matus Filter Topology

def upper (s : ℝ) := 6*s^2 + 22*s + 6
def lower (s : ℝ) := 6*s^2 + 21*s + 6

variable (h : Rank 4) (s : ℝ)

def pos := s*(h 3+h 5+h 6+h 9+h 10) + (h 3+h 6) +
  s*(s+1)/2*(h 3+2*h 5+h 6)
def neg := s*(h 1+h 2+h 7+h 11+h 12) + (h 2+h 7) +
  s*(s+1)/2*(h 1+h 4+2*h 7)

theorem track76 (n : ℕ) : pos h n - neg h n = test h n 1 2 4 8 := by
  unfold pos neg test cmi
  ring!

theorem value_link (f : Rank 5) (n : ℕ)
    (agree : ∀ i : BitVec 4, f (i.setWidth 5) = h i) :
    pos h n - neg h n = value f n := by
  unfold pos neg value ing sigma cmi
  simp only [← agree]
  ring!

def certificate :=
  (6*s^4+31*s^3+41*s^2+10*s)*cmi h 1 2 4 +
  (6*s^4+31*s^3+39*s^2+10*s)*cmi h 2 4 1 +
  (8*s^3+28*s^2+8*s)*cmi h 1 2 12 +
  (4*s^3+14*s^2+4*s)*cmi h 1 2 8 +
  (4*s^3+14*s^2+4*s)*cmi h 4 8 0 +
  (6*s^3+20*s^2+4*s)*cmi h 4 8 1 +
  (5*s^3+19*s^2+6*s)*cmi h 4 8 2 +
  (4*s^3+24*s^2+46*s+12)*cmi h 1 4 2 +
  (3*s^3+11*s^2+2*s)*cmi h 1 8 2 +
  (2*s^3+10*s^2+4*s)*cmi h 2 8 1 +
  (4*s^2)*(h 15-h 7) +
  (3*s^3+7*s^2+2*s)*(h 15-h 11) +
  (2*s^3+8*s^2+4*s)*(h 15-h 13) +
  (3*s^3+9*s^2+2*s)*(h 15-h 14)

theorem fourteen (hz : h 0 = 0) :
    2*upper s*pos h s - 2*lower s*neg h s = certificate h s := by
  unfold certificate upper lower pos neg cmi
  rw [hz]
  ring!

theorem universal (p : Poly h) (hs : 0 ≤ s) :
    lower s * neg h s ≤ upper s * pos h s := by
  have hn : 0 ≤ certificate h s := by
    unfold certificate
    repeat' apply add_nonneg
    all_goals apply mul_nonneg (by positivity)
    all_goals first | exact p.sub .. | apply sub_nonneg.mpr
    · exact p.mono 7 8
    · exact p.mono 11 4
    · exact p.mono 13 2
    · exact p.mono 14 1
  linarith [fourteen h s p.zero]

theorem ceiling (hs : 0 ≤ s) : upper s / lower s ≤ 34/33 := by
  unfold upper lower
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (s-1)]

theorem ratio (p : Poly h) (hs : 0 ≤ s) (hp : 0 < pos h s) :
    neg h s / pos h s ≤ upper s / lower s ∧ upper s / lower s ≤ 34/33 := by
  refine ⟨(div_le_div_iff₀ hp (by unfold lower; positivity)).mpr ?_,ceiling s hs⟩
  linarith [universal h s p hs]

theorem sharp : ∃ f : Rank 4, Poly f ∧ ∀ t : ℝ, pos f t = lower t ∧ neg f t = upper t := by
  refine ⟨mix 1 1 0,mix_poly 1 (by norm_num) le_rfl,?_⟩
  intro t
  obtain ⟨_,a,b,c,_,d,e,f,g,j,l,m,u,_⟩ := tight1 1
  norm_num at a b c d e f g j l m u
  unfold pos neg lower upper
  rw [a,b,c,d,e,f,g,j,l,m,u]
  constructor <;> ring

theorem decay : Tendsto (fun n : ℕ => upper n / lower n) atTop (𝓝 1) := by
  have h := v1_limit.inv₀ one_ne_zero
  simpa only [v1,inv_one,inv_div,upper,lower] using h

end RhoFloor.Track85.Wall
