module
public import RhoFloor.Frontier.Track108Base
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

abbrev Four := GaloisField 2 2

theorem root_exists : ∃ z : Four, z ≠ 0 ∧ z ≠ 1 ∧ z^3 = 1 := by
  let _ := Fintype.ofFinite Four
  have card : Fintype.card Four = 4 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide)]
    norm_num
  have h : ({0,1} : Finset Four).card < (univ : Finset Four).card := by simp [card]
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card h
  simp at hz
  exact ⟨z,hz.1,hz.2,by simpa [card] using FiniteField.pow_card_sub_one_eq_one z hz.1⟩

theorem cancel_outside (z : Four) (cube : z^3 = 1) (u v : ℕ) :
    ((z^(v+u)*(z^v)^2)^2)^2 = z^u := by
  rw [pow_add,show z^v*z^u*(z^v)^2 = (z^v)^3*z^u by ring,← pow_mul z v,mul_comm v,
    pow_mul z 3,cube,one_pow,one_mul,← pow_mul (z^u),← pow_mul z]
  rw [show u*(2*2) = 3*u+u by ring,pow_add,pow_mul,cube,one_pow,one_mul]

variable {n : ℕ} {T : Type} [Fintype T] (x : T → Fin n → Bool)

theorem character_span (inj : Function.Injective x) (a : ℕ) (odd : n = 2*a+1)
    (z : Four) (nz : z ≠ 0) (diff : z ≠ 1) (W : Submodule Four (T → Four))
    (small : lowSpace x Four a ≤ W)
    (large : ∀ f ∈ lowSpace x Four a, character x z univ * f ∈ W) : W = ⊤ := by
  apply character_spanning x inj z diff 1 (by simp)
  intro S
  rw [one_mul]
  by_cases h : S.card ≤ a
  · exact small (low_mono x h (character_low x z S))
  have le : (univ \ S).card ≤ a := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  rw [large_character x z nz]
  exact large _ (low_mono x le (character_low x z⁻¹ _))

theorem tail_contradiction (inj : Function.Injective x) (a e : ℕ) (odd : n = 2*a+1)
    (z : Four) (nz : z ≠ 0) (diff : z ≠ 1) (N c : ℝ) (pos : 0 < N)
    (slack : Real.log 16 ≤ c*Real.log N) (width : c*Real.log N ≤ n)
    (small : (e:ℝ) < Real.sqrt (c*n*Real.log N)/8)
    (agreement : character x z univ ∈ lowSpace x Four e) :
    (2:ℝ)^n/N^c < 2^n - Fintype.card T := by
  have den : (1 : T → Four) ∈ lowSpace x Four e := by
    rw [show (1 : T → Four) = mon x ∅ by ext; simp [mon]]
    exact mon_low x ∅ _ (by simp)
  have h := rational_agreement x inj a e odd z nz diff _ 1 agreement den (by simp) (one_mul _).symm
  by_contra! bad
  apply small.not_ge
  apply polynomial_error n a e odd N c pos slack width
  have le : (Fintype.card T : ℝ) ≤ ∑ j ∈ range (a+e+1), (n.choose j : ℝ) := by exact_mod_cast h
  linarith

def tritPhase (z : Four) (f : T → ZMod 3) : T → Four := fun y => z^(f y).val

def tritTest (a : ZMod 3) (f : T → ZMod 3) : T → Four := fun y => if f y = a then 1 else 0

omit [Fintype T] in
theorem interpolate_trit (d : ℕ) (z : Four) (f : T → ZMod 3)
    (a : ZMod 3) (ne : a ≠ 0)
    (zero : tritTest 0 f ∈ lowSpace x Four d) (other : tritTest a f ∈ lowSpace x Four d) :
    tritPhase z f ∈ lowSpace x Four d := by
  have one : (1 : T → Four) ∈ lowSpace x Four d := by
    rw [show (1 : T → Four) = mon x ∅ by ext; simp [mon]]
    exact mon_low x ∅ _ (by simp)
  let u := z^(-a).val
  have h := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ u one)
    (Submodule.smul_mem _ (1-u) zero)) (Submodule.smul_mem _ (z^a.val-u) other)
  convert h using 1
  funext y
  have split : ∀ a r : ZMod 3, a ≠ 0 → r ≠ 0 → r ≠ a → r = -a := by decide
  simp only [tritPhase,tritTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
  split_ifs with e k k
  · exact (ne (k.symm.trans e)).elim
  · rw [e]; simp
  · rw [k]; ring
  rw [split a (f y) ne e k]
  unfold u
  ring

omit [Fintype T] in
theorem four_test_recovery (d : ℕ) (z : Four) (cube : z^3 = 1)
    (r t : T → ZMod 3) (a b : ZMod 3) (na : a ≠ 0) (nb : b ≠ 0)
    (R₀ : tritTest 0 r ∈ lowSpace x Four d) (R₁ : tritTest a r ∈ lowSpace x Four d)
    (T₀ : tritTest 0 t ∈ lowSpace x Four d) (T₁ : tritTest b t ∈ lowSpace x Four d)
    (offset : ℕ) (comp : ∀ y, (r y).val + 2*(t y).val + offset ≡
      2*#{i | x y i} [MOD 3]) :
    character x z univ ∈ lowSpace x Four (6*d) := by
  have hr := interpolate_trit x d z r a na R₀ R₁
  have ht := interpolate_trit x d z t b nb T₀ T₁
  have hp := Submodule.smul_mem _ (z^offset) (multiply_low x hr (multiply_low x ht ht))
  rw [show 6*d = d+(d+d)+(d+(d+d)) by omega]
  convert multiply_low x hp hp using 1
  funext y
  have cyc (k : ℕ) : z^k = z^(k%3) := by
    calc
      _ = z^(k%3+3*(k/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,cube,one_pow,mul_one]
  have e := congrArg (fun k => z^k) (show _ % 3 = _ % 3 from comp y)
  simp only [← cyc] at e
  simp only [character,Pi.mul_apply,Pi.smul_apply,tritPhase,smul_eq_mul,
    ← prod_filter (fun i => x y i = true) (fun _ => z),prod_const]
  rw [← sq,mul_comm (z^offset),← sq,← pow_mul,mul_comm (t y).val,← pow_add,← pow_add,e,
    ← pow_mul,show 2*#{i | x y i}*2 = 3*#{i | x y i}+#{i | x y i} by omega,
    pow_add,pow_mul,cube,one_pow,one_mul]

/-- Local data after restriction and fixing the four coin strings. The two
residues include the common outside weight. -/
def fourTests (N c : ℝ) : Prop :=
  ∃ (n a d : ℕ) (S : Finset (Fin n → Bool)) (r t : S → ZMod 3) (i j : ZMod 3) (o : ℕ),
    let V := lowSpace (fun y : S => y.val) Four d
    n = 2*a+1 ∧ c*Real.log N ≤ n ∧ ((6*d : ℕ):ℝ) < Real.sqrt (c*n*Real.log N)/8 ∧
    (2:ℝ)^n - S.card ≤ 2^n/N^c ∧ i ≠ 0 ∧ j ≠ 0 ∧
    tritTest 0 r ∈ V ∧ tritTest i r ∈ V ∧ tritTest 0 t ∈ V ∧ tritTest j t ∈ V ∧
    ∀ y, (r y).val + 2*(t y).val + o ≡ 2*#{l | y.val l} [MOD 3]

theorem easy_cosets {Z : Type} [Fintype Z] [Nonempty Z] (N c k ε mass : ℝ)
    (pos : 0 < N) (slack : Real.log 16 ≤ c*Real.log N)
    (offsets : Z → ℝ) (avg : ∑ z, offsets z = Fintype.card Z * (2:ℝ)^k * mass)
    (recover : ∀ z, (2:ℝ)^(ε*k) < offsets z → fourTests N c) :
    mass ≤ (2:ℝ)^(-(1-ε)*k) := by
  by_contra! h
  have le : ∑ _ : Z, (2:ℝ)^(ε*k) < ∑ z, offsets z := by
    rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    convert mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < 2^k) using 1
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  obtain ⟨z,_,hz⟩ := exists_lt_of_sum_lt le
  obtain ⟨d,a,e,S,r,t,i,j,o,odd,width,small,err,ni,nj,A,B,C,D,hp⟩ := recover z hz
  obtain ⟨w,nz,diff,cube⟩ := root_exists
  have poly := four_test_recovery (fun y : S => y.val) e w cube r t i j ni nj A B C D o hp
  rw [← Fintype.card_coe] at err
  exact (tail_contradiction _ Subtype.val_injective a (6*e) odd w nz diff N c pos slack width
    small poly).not_ge err

theorem direction_count {I : Type} [Fintype I] (h ε mass : ℝ) (cover : I → ℝ)
    (covered : mass ≤ ∑ i, cover i)
    (each : ∀ i, cover i ≤ (2:ℝ)^(-(1-ε)*h)) :
    mass * 2^((1-ε)*h) ≤ Fintype.card I := by
  have le := covered.trans (sum_le_card_nsmul univ cover _ (fun i _ => each i))
  rw [card_univ,nsmul_eq_mul,neg_mul,Real.rpow_neg (by norm_num),← div_eq_mul_inv] at le
  exact (le_div_iff₀ (by positivity)).mp le

end
end RhoFloor.Track108
