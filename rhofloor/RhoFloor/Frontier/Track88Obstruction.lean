module

public import RhoFloor.Frontier.Track88Flats

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open scoped Classical
variable {n d h : ℕ}

def dependentPairs (d : ℕ) :=
  univ.filter fun p : Cube d × Cube d => p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2

theorem dependent_count (d : ℕ) : (dependentPairs d).card + 2 = 3*2^d := by
  let N := Fintype.card (Cube d)
  have row (a : Cube d) : (∑ b : Cube d,
      if a = 0 ∨ b = 0 ∨ a = b then (1:ℕ) else 0) = if a = 0 then N else 2 := by
    by_cases ha : a = 0
    · simp [ha,N]
    · have e : (univ.filter fun b : Cube d => a = 0 ∨ b = 0 ∨ a = b) = {a,0} := by
        ext; simp [ha,or_comm,eq_comm]
      rw [sum_boole,e,card_pair ha,ite_eq_right ha,Nat.cast_id]
  have e : (dependentPairs d).card =
      ∑ p : Cube d × Cube d, if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 then (1:ℕ) else 0 := by
    simp [dependentPairs]
  rw [e,Fintype.sum_prod_type]
  simp_rw [row]
  rw [← sum_erase_add _ _ (mem_univ 0)]
  have k : (∑ a ∈ univ.erase (0 : Cube d), if a = 0 then N else 2) =
      (2^d-1)*2 := by
    rw [sum_ite_of_false (fun a ha => (mem_erase.mp ha).1)]
    simp
  rw [k]
  simp [N]
  have := Nat.one_le_pow d 2 (by decide)
  omega

abbrev FlatIndex (n d : ℕ) := Directions n d × Cube (n-d)

theorem flat_budget (hd : d ≤ n) :
    Nat.card (FlatIndex n d) ≤ 4*2^((n-d)*(d+1)) := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Cube _),cube_size,
    Nat.mul_succ,pow_add,← mul_assoc,Nat.mul_comm (n-d) d]
  exact Nat.mul_le_mul_right _ (direction_bound hd)

variable {Ω : Type} [Fintype Ω]

def alive (draw : ℕ → Ω → Cube d × Cube d) (h : ℕ) :=
  univ.filter fun x => ∀ i < h, draw i x ∈ dependentPairs d

/-- Conditional uniformity in counting form, including empty prefixes. -/
def Fresh (h : ℕ) (draw : ℕ → Ω → Cube d × Cube d) :=
  ∀ i < h, ∀ (s : Finset (Cube d × Cube d)),
    ((alive draw i).filter fun x => draw i x ∈ s).card * 4^d = (alive draw i).card*s.card

omit [Fintype Ω] in
theorem uniform_coordinates {T : Type} [Fintype T] (S : Finset Ω) (u : Ω → Cube d × Cube d)
    (e : ↥S ≃ (Cube d × Cube d) × T) (he : ∀ x, u x.val = (e x).1)
    (s : Finset (Cube d × Cube d)) :
    (S.filter fun x => u x ∈ s).card * 4^d = S.card*s.card := by
  have c : Fintype.card (Cube d × Cube d) = 4^d := by
    rw [Fintype.card_prod,cube_size,← mul_pow]; rfl
  have h : (S.filter fun x => u x ∈ s).card = s.card*Fintype.card T := by
    have r := Fintype.sum_equiv e (fun x => if u x.val ∈ s then (1:ℕ) else 0)
      (fun p => if p.1 ∈ s then 1 else 0) (by simp [he])
    rw [Fintype.sum_prod_type_right] at r
    rw [← sum_subtype S (fun x => Iff.rfl) (fun x => if u x ∈ s then (1:ℕ) else 0)] at r
    simpa [mul_comm] using r
  have k := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_prod,c] at k
  rw [h,k]; ring

theorem prefix_probability (draw : ℕ → Ω → Cube d × Cube d) (h : ℕ) (hf : Fresh h draw) :
    ((alive draw h).card : ℝ) = Fintype.card Ω * ((3*2^d-2:ℝ)/4^d)^h := by
  induction h with
  | zero => simp [alive]
  | succ h ih =>
    have e : alive draw (h+1) =
        (alive draw h).filter fun x => draw h x ∈ dependentPairs d := by
      ext x; simp only [alive,mem_filter,mem_univ,true_and,Nat.forall_lt_succ_right]
    have k := hf h (by omega) (dependentPairs d)
    rw [← e] at k
    have r : ((alive draw (h+1)).card : ℝ) * 4^d =
        (alive draw h).card * (dependentPairs d).card := by exact_mod_cast k
    have j : ((dependentPairs d).card : ℝ)+2 = 3*2^d := by exact_mod_cast dependent_count d
    rw [pow_succ,← mul_assoc,← ih (fun i hi => hf i (by omega)),← j,add_sub_cancel_right,← mul_div_assoc]
    exact (eq_div_iff (by positivity)).mpr r

theorem flat_union [Nonempty Ω] (hd : d ≤ n)
    (draw : FlatIndex n d → ℕ → Ω → Cube d × Cube d) (h : ℕ) (hf : ∀ i, Fresh h (draw i)) :
    ((univ.biUnion fun i => alive (draw i) h).card : ℝ) / Fintype.card Ω ≤
      4*2^((n-d)*(d+1))*((3*2^d-2:ℝ)/4^d)^h := by
  rw [div_le_iff₀ (by positivity)]
  have e := card_biUnion_le (s := univ) (t := fun i => alive (draw i) h)
  refine (Nat.cast_le.mpr e).trans ?_
  rw [Nat.cast_sum]
  simp_rw [fun i => prefix_probability _ h (hf i),sum_const,card_univ,nsmul_eq_mul]
  have b : (Fintype.card (FlatIndex n d) : ℝ) ≤ 4*2^((n-d)*(d+1)) := by
    exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using flat_budget hd :
      Fintype.card (FlatIndex n d) ≤ 4*2^((n-d)*(d+1)))
  have hr : (0:ℝ) ≤ 3*2^d-2 := by
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)]
  apply (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq
  ring

theorem leaf_floor (hd : 1 ≤ d) (hn : d ≤ n) (l : ℕ) (cover : 2^n ≤ l*2^(d-1)) :
    2^(n-d+1) ≤ l := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(d-1))
  rw [← pow_add,show n-d+1+(d-1) = n by omega]
  exact cover

end RhoFloor.Track88
