module
public import RhoFloor.Frontier.Track112Depth

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

open Real

theorem lexicographic_repeat (d : ℕ) (f : Fin (2^(d-6)) → Bool) (i : Fin (2^(d-6))) :
    f ⟨i.val % 2^(d-6),Nat.mod_lt _ (by positivity)⟩ = f i := by
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem order_counterexample (d : ℕ) (big : 6 ≤ d) :
    0 < 2^(d-6) ∧ 2^(d-6) < 2^d ∧
      ∀ f : ℕ → Bool, ¬ (f (0 % 2^(d-6)) = false ∧ f (2^(d-6) % 2^(d-6)) = true) := by
  refine ⟨by positivity,Nat.pow_lt_pow_right (by decide) (by omega),?_⟩
  simp

theorem high_zero (x L : ℕ) (pos : 0 < L) (data : ℕ → Bool) :
    (if x/L = 0 then data (x%L) else false) = (if x < L then data x else false) := by
  by_cases h : x < L
  · simp [h,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  simp [h,show x/L ≠ 0 from Nat.ne_of_gt ((Nat.le_div_iff_mul_le pos).mpr (by omega))]

theorem majority_default {X : Type} [Fintype X] (f : X → Bool) :
    ∃ b, 2*#{x | f x ≠ b} ≤ Fintype.card X := by
  have e := card_filter_add_card_filter_not (s := univ) (fun x => f x = true)
  rw [card_univ] at e
  by_cases h : 2*#{x | f x ≠ true} ≤ Fintype.card X
  · exact ⟨true,h⟩
  simp only [ne_eq] at h
  exact ⟨false,by simpa using (show 2*#{x | f x = true} ≤ Fintype.card X by omega)⟩

-- I indexes high row / low packet pairs. The last packet may have dummy columns.
def exceptionSet {I X : Type} [Fintype X] {L : ℕ}
    (pos : X ↪ I × Fin L) (f : X → Bool) (b : Bool) :=
  (univ.filter fun x => f x ≠ b).image pos

def packetSets {I : Type} {L : ℕ} (E : Finset (I × Fin L)) (i : I) :=
  univ.filter fun z => (i,z) ∈ E

theorem packet_total {I : Type} [Fintype I] {L : ℕ} (E : Finset (I × Fin L)) :
    ∑ i, #(packetSets E i) = #E := by
  simp only [packetSets,card_filter]
  rw [← Fintype.sum_prod_type (fun p : I × Fin L => if p ∈ E then 1 else (0:ℕ))]
  simp

def packetValue {L : ℕ} (gs : List (Finset (Fin L))) (z : Fin L) : Bit :=
  (gs.map fun s => ∑ j ∈ s, if j = z then (1:Bit) else 0).sum

theorem arbitrary_positions {X I : Type} [Fintype X] [Fintype I] (d : ℕ) (large : 12 ≤ d)
    (pos : X ↪ I × Fin (64*d)) (f : X → Bool) :
    ∃ b : Bool, ∃ G : I → List (Finset (Fin (64*d))),
      (∀ i s, s ∈ G i → 1 ≤ #s ∧ #s ≤ d/12) ∧
      (∑ i, (G i).length) ≤ Fintype.card I + (Fintype.card X/2)/(d/12) ∧
      ∀ x, (b ^^ decide (packetValue (G (pos x).1) (pos x).2 = 1)) = f x := by
  obtain ⟨b,minor⟩ := majority_default f
  let E := exceptionSet pos f b
  have le : #E ≤ Fintype.card X/2 := by
    unfold E exceptionSet
    rw [card_image_of_injective _ pos.injective]; omega
  have h : 0 < d/12 := by omega
  choose G len good eq using fun i => Track107.split_groups (d/12) h (packetSets E i)
  refine ⟨b,G,good,?_,?_⟩
  · apply le_trans (sum_le_sum (fun i _ => len i))
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ]
    exact Nat.add_le_add_left (Track107.floors _ _ _ h ((packet_total E).le.trans le)) _
  intro x
  have mem : pos x ∈ E ↔ f x ≠ b := by simp [E,exceptionSet,pos.injective.eq_iff]
  unfold packetValue
  rw [eq]
  simp [packetSets,mem]
  cases b <;> cases f x <;> simp

theorem occupancy_card {X I : Type} [Fintype X] [Fintype I] (d : ℕ) (large : 12 ≤ d)
    (pos : X ↪ I × Fin (64*d)) :
    let library := fun g : Bool × (I → List (Finset (Fin (64*d)))) =>
      fun x => g.1 ^^ decide (packetValue (g.2 (pos x).1) (pos x).2 = 1)
    ∃ codes : Finset (Bool × (I → List (Finset (Fin (64*d))))),
      (∀ g ∈ codes, ∑ i, (g.2 i).length ≤ Fintype.card I+(Fintype.card X/2)/(d/12)) ∧
      #(codes.image library) = 2^Fintype.card X := by
  intro library
  choose b G _ size correct using fun f => arbitrary_positions d large pos f
  let code := fun f => (b f,G f)
  refine ⟨univ.image code,?_,?_⟩
  · intro g hg
    obtain ⟨f,_,rfl⟩ := mem_image.mp hg
    exact size f
  have e : (univ.image code).image library = univ :=
    eq_univ_of_forall fun f => mem_image.mpr ⟨code f,mem_image_of_mem _ (mem_univ f),funext (correct f)⟩
  simp [e]

theorem library_cost (d : ℕ) :
    Track107.masks (64*d) (d/12) ≤ d*2^(10*(d/12)+2*(d/16+1)) := by
  have bound : (Track107.masks (64*d) (d/12) : ℝ) ≤
      (d:ℝ)*(∑ j ∈ range (d/12+1), ((64*d).choose j:ℝ)) := by
    rw [mul_sum,Track107.masks,Nat.cast_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show Icc 1 (d/12) ⊆ range (d/12+1) from fun i hi =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro j hj
    have h := (mem_Icc.mp hj).2
    rw [Nat.cast_mul]
    gcongr; omega
  have e : exp (((64*d:ℕ):ℝ)*((2:ℝ)^10)⁻¹) ≤ (2:ℝ)^(2*(d/16+1)) := by
    calc
      _ ≤ exp (((d/16+1:ℕ):ℝ)*1) := by
        apply exp_le_exp.mpr
        have h : (d:ℝ) ≤ 16*((d/16+1:ℕ):ℝ) := by exact_mod_cast (by omega : d ≤ 16*(d/16+1))
        push_cast at *; linarith
      _ ≤ _ := by
        rw [exp_nat_mul,pow_mul]
        exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have h := bound.trans (mul_le_mul_of_nonneg_left
    ((weighted_ball (64*d) (d/12) (by omega) (2^10) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left e (by positivity))) (by positivity))
  rw [← pow_mul,← pow_add] at h
  exact_mod_cast h

-- Keep the rounding error separate. The main numerator is 14/128.
theorem sparse_slack (M d s rows extra : ℕ)
    (scale : 8*M ≤ 65*s*d) (pos : 0 < M)
    (packets : 64*d*rows ≤ M+64*d*extra)
    (reserve : 4096*d*extra ≤ M) (rounding : 256 ≤ d/12) :
    let T := rows+(M/128)/(d/12)+extra
    64*d*T ≤ 7*M+128*d*extra+64*12*((M/128)/(d/12)) ∧ T < s := by
  let E := (M/128)/(d/12)
  have h : E*(d/12) ≤ M/128 := Nat.div_mul_le_self ..
  have r : d ≤ 12*(d/12)+12 := by omega
  have e : E*d ≤ 12*(M/128)+12*E := by nlinarith
  have u : 256*E ≤ M/128 := by nlinarith
  change 64*d*(rows+E+extra) ≤ 7*M+128*d*extra+64*12*E ∧ rows+E+extra < s
  constructor
  · nlinarith [Nat.div_mul_le_self M 128]
  by_contra! bad
  nlinarith [Nat.div_mul_le_self M 128]

end RhoFloor.Track112
