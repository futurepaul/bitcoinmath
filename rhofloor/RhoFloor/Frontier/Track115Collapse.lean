module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

def gates (a b : Fin 4 → Bit) : Bit × Bit × Bit × Bit :=
  let A := a 0*b 0
  let B := a 1*b 1
  let C := (A+a 2)*(B+b 2)
  (A,B,C,(C+a 3)*(A+B+b 3))

theorem collapse_pins {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
    (a b : Fin 4 → V → Bit) (ha : ∀ i, Degree 1 (a i)) (hb : ∀ i, Degree 1 (b i))
    (S : Slice V) :
    ∃ T : Slice V, pts T ⊆ pts S ∧ dim S ≤ dim T+3 ∧
      let G := fun x => gates (fun i => a i x) (fun i => b i x)
      small T 1 (fun x => (G x).1) ∧ small T 1 (fun x => (G x).2.1) ∧
      small T 1 (fun x => (G x).2.2.1) ∧ small T 2 (fun x => (G x).2.2.2) := by
  have A (T : Slice V) (i) : small T 1 (a i) := ⟨_,ha i,fun _ _ => rfl⟩
  have B (T : Slice V) (i) : small T 1 (b i) := ⟨_,hb i,fun _ _ => rfl⟩
  obtain ⟨U,p,h,_,_,u⟩ := two_point (A S 0) (B S 0) (anchor S) (anchor S)
  obtain ⟨W,q,d,_,_,v⟩ := two_point (A U 1) (B U 1) (anchor U) (anchor U)
  obtain ⟨T,r,c,_,_,t⟩ := two_point (add_small (restrict_small u q) (A W 2))
    (add_small v (B W 2)) (anchor W) (anchor W)
  have l := restrict_small u (r.trans q)
  have m := restrict_small v r
  exact ⟨T,r.trans (q.trans p),by omega,l,m,t,
    mul_small (add_small t (A T 3)) (add_small (add_small l m) (B T 3))⟩

theorem small_block_probabilities :
    (1308491776:ℚ)/4294967296*8^3 = 9983/64 ∧ (9983:ℚ)/64 < 512 ∧
    (38583402496:ℚ)/1099511627776*16^3 = 9199/64 ∧ (9199:ℚ)/64 < 512 ∧
    (512:ℕ) < 16^3 := by norm_num

theorem block_cases (L z o e m : ℝ) (pos : 0 < L)
    (bothZero : z ≤ 9/L^2*(3/L+4/L))
    (one : o ≤ 6/L*(4/L)^2) (equal : e ≤ 6/L^2*(4/L))
    (meet : m ≤ 9/L*(4/L)^2) :
    z+o+e+m ≤ 327/L^3 ∧ z+o+e+m < 512/L^3 := by
  have h : z+o+e+m ≤ 327/L^3 := by
    field_simp at *
    linarith
  exact ⟨h,h.trans_lt (by gcongr; norm_num)⟩

def blocksNeeded (d N : ℕ) := ((d+1)*N)/(3*d-9)+1

theorem union_exponent (d N : ℕ) (large : 3 < d) :
    (d+1)*N+9*blocksNeeded d N < 3*d*blocksNeeded d N ∧
    (3*d-9)*(4*blocksNeeded d N) ≤ 4*(d+1)*N+4*(3*d-9) := by
  have a : (d+1)*N < blocksNeeded d N*(3*d-9) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*d-9)).mp (Nat.lt_succ_self _)
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt] at a
  have h := Nat.div_mul_le_self ((d+1)*N) (3*d-9)
  unfold blocksNeeded at *
  constructor <;> nlinarith

/-- The per-flat count is for a single block, before taking independent powers. -/
theorem no_quadratic_collapse {F B : Type} [Fintype F] [Fintype B] [Nonempty B]
    (d N : ℕ) (large : 3 < d) (flats : Fintype.card F ≤ 2^((d+1)*N))
    (good : F → Finset B)
    (perFlat : ∀ f, (good f).card * 2^(3*d) ≤ Fintype.card B * 2^9) :
    ∃ coeff : Fin (blocksNeeded d N) → B, ∀ f, ∃ i, coeff i ∉ good f := by
  let b := blocksNeeded d N
  let event (f : F) := Fintype.piFinset (fun _ : Fin b => good f)
  have cap (f) : (event f).card * 2^(3*d*b) ≤ Fintype.card B ^ b * 2^(9*b) := by
    have h := Nat.pow_le_pow_left (perFlat f) b
    simpa [event,mul_pow,pow_mul] using h
  by_contra! all
  have cover : (univ : Finset (Fin b → B)) ⊆ univ.biUnion event := by
    intro x _
    obtain ⟨f,hf⟩ := all x
    exact mem_biUnion.mpr ⟨f,mem_univ _,Fintype.mem_piFinset.mpr hf⟩
  have h := (card_le_card cover).trans card_biUnion_le
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at h
  have upper := Nat.mul_le_mul_right (2^(3*d*b)) h
  rw [sum_mul] at upper
  have le := upper.trans (sum_le_sum fun f _ => cap f)
  rw [sum_const,card_univ,smul_eq_mul] at le
  have strict := Nat.pow_lt_pow_right (by decide : 1 < 2) (union_exponent d N large).1
  change 2^((d+1)*N+9*b) < 2^(3*d*b) at strict
  rw [pow_add] at strict
  have t := Nat.mul_lt_mul_of_pos_left strict (show 0 < Fintype.card B ^ b by positivity)
  nlinarith [Nat.mul_le_mul_right (Fintype.card B^b*2^(9*b)) flats]



abbrev Forms (N : ℕ) := Fin 4 → Cube N × Bit

def readForm {N : ℕ} (a : Forms N) (x : Cube N) := fun i => dot (a i).1 x+(a i).2

def passesBlock {N d : ℕ} (flat : Cube d → Cube N) (p : Forms N × Forms N) :=
  let G := fun x => gates (readForm p.1 (flat x)) (readForm p.2 (flat x))
  Degree 2 (fun x => (G x).1) ∧ Degree 2 (fun x => (G x).2.1) ∧
    Degree 2 (fun x => (G x).2.2.1) ∧ Degree 2 (fun x => (G x).2.2.2)

/-- Single-chart conditional counts, in the order zero, one, equal, meeting.
The chart list may have repetitions. The estimates are on integer counts. -/
theorem simultaneous_blocks {d N : ℕ} {F : Type} [Fintype F]
    (chart : F → Cube d → Cube N) (large : 3 < d)
    (charts : Fintype.card F ≤ 2^((d+1)*N))
    (partition : ∀ f, ∃ z o e m : ℕ,
      #{p | passesBlock (chart f) p} ≤ z+o+e+m ∧
      z*2^(3*d) ≤ 63*Fintype.card (Forms N × Forms N) ∧
      o*2^(3*d) ≤ 96*Fintype.card (Forms N × Forms N) ∧
      e*2^(3*d) ≤ 24*Fintype.card (Forms N × Forms N) ∧
      m*2^(3*d) ≤ 144*Fintype.card (Forms N × Forms N)) :
    ∃ c : Fin (blocksNeeded d N) → Forms N × Forms N,
      ∀ f, ∃ i, ¬ passesBlock (chart f) (c i) := by
  let ok (f : F) := univ.filter (passesBlock (chart f))
  have per (f) : (ok f).card * 2^(3*d) ≤ Fintype.card (Forms N × Forms N)*2^9 := by
    obtain ⟨z,o,e,m,h,u,v,w,t⟩ := partition f
    exact (Nat.mul_le_mul_right _ h).trans (by rw [add_mul,add_mul,add_mul]; omega)
  simpa [ok] using no_quadratic_collapse d N large charts ok per

theorem leading_boundary (d N : ℕ) (large : 3 < d) :
    3*(4*blocksNeeded d N) ≤ 4*N+12+48*N/(3*d-9) := by
  have e := (union_exponent d N large).2
  have pos : 0 < 3*d-9 := by omega
  apply Nat.sub_le_iff_le_add'.mp
  apply (Nat.le_div_iff_mul_le pos).mpr
  by_cases h : 4*N+12 ≤ 3*(4*blocksNeeded d N)
  · rw [Nat.sub_mul]
    have eq : 3*d-9+9 = 3*d := by omega
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith [congrArg (fun t => 4*N*t) eq]
  rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
  omega

end
end RhoFloor.Track115
