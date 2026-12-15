module

public import RhoFloor.Frontier.Track79Double
public import RhoFloor.Frontier.Track79Partial

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]

theorem fourth_pos (f : BoolFn V) : 0 < fourth f := by
  unfold fourth avg
  refine div_pos (sum_pos' (by intros; positivity) ⟨0,mem_univ _,?_⟩) (by positivity)
  refine sum_pos' (by intros; positivity) ⟨0,mem_univ _,?_⟩
  have h : Xi f (0,0) ^ 2 = 1 := mass_zero f
  rw [show 4 = 2*2 by decide,pow_mul,h]
  norm_num

theorem strict_normalization {n : ℕ} (hn : 0 < n) (f : BoolFn (Fin n → Bit)) :
    (∑ a, ∑ b, weyl f a b ^ 4) / (2:ℝ)^(2*n) < (u3pow f : ℝ) := by
  rw [(pauli_normalization f).2,← magic_gowers]
  exact div_lt_self (by exact_mod_cast fourth_pos f) (one_lt_pow₀ (by norm_num) hn.ne')

namespace Games

abbrev Pair := Bit × Bit
def xy (p : Pair) := p.1*p.2
def channel : Circuit Pair := ⟨[(Prod.fst,Prod.snd)],trivial,
  by intro y x; simp [cube],by intro y x; simp [cube]⟩

theorem chsh_cost : Budget 1 xy ∧ ¬ Budget 0 xy := by
  refine ⟨⟨channel,le_rfl,Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩,?_⟩
  rintro ⟨⟨l,hl⟩,hs,hf⟩
  have hn : l = [] := by simpa [Circuit.mcSize] using hs
  subst l
  exact chsh_signal.2 hf

/-- The high bit marks question 2 in the encoding 00,01,10.
Bob can share the same AND across all three output wires. -/
def out (i : Fin 3) : BoolFn Pair := ![xy,0,Prod.snd + xy] i

theorem square_cost : channel.mcSize ≤ 2 ∧ (∀ i, out i ∈ wires channel.gates) ∧
    ∀ m i j, out i (m,mark j) = reply m i j := by
  have h : xy ∈ wires channel.gates := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hy : (Prod.snd : BoolFn Pair) ∈ wires channel.gates :=
    Submodule.mem_sup_left (by intro y x; simp [cube])
  refine ⟨by decide,?_,?_⟩
  · intro i; fin_cases i
    · exact h
    · exact zero_mem _
    · exact add_mem hy h
  · intro m i j
    fin_cases i <;> simp [out,xy,reply,add_mul]

section
variable {A : Type} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

theorem tsirelson_state (x y u v : A) (hx : x*x = 1) (hy : y*y = 1)
    (hu : u*u = 1) (hv : v*v = 1) (h0 : (u+v)*x = x*(u+v)) (h1 : (u-v)*y = y*(u-v))
    (sx : star x = x) (sy : star y = y) (su : star u = u) (sv : star v = v)
    (E : A →ₗ[ℝ] ℝ) (he : E 1 = 1) (hp : ∀ a, 0 ≤ E (star a * a)) :
    E (beta x y u v) ≤ 2*Real.sqrt 2 := by
  apply tsirelson_bound x y u v hx hy hu hv h0 h1 E he
  · simpa [sx,su,sv,star_smul,sq] using hp (x - r • (u+v))
  · simpa [sy,su,sv,star_smul,sq] using hp (y - r • (u-v))

end
end Games

end
end RhoFloor.Track79
