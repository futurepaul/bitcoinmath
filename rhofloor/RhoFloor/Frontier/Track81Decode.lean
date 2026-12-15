module

public import RhoFloor.Frontier.Track81Dual

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section


def decode (d : ℕ) (p : Raw) : Poly (Fin 4) :=
  p.map fun z => ((z.2:ℚ) / d,slots z.1)

private theorem cast_abs (n : ℤ) : (n.natAbs : ℚ) = |(n:ℚ)| := by
  cases n <;> simp [Int.negSucc_eq,abs_of_nonneg]

theorem decode_cost (d : ℕ) (p : Raw) : cost (decode d p) = (mass p : ℚ) / d := by
  simp only [cost,decode,mass,List.map_map,Function.comp_def,Nat.cast_list_sum,cast_abs,
    div_eq_mul_inv,abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) d),List.sum_map_mul_right]

private theorem decode_run (t d : ℕ) (x : Four) (p : Raw)
    (h : ∀ z ∈ p, z.1 ∈ quadratic) :
    sign (table t x) * evalQ (decode d p) x = (runRaw t p (encode x) : ℚ) / d := by
  induction p with
  | nil => simp [runRaw,decode,evalQ,value]
  | cons z p ih =>
    specialize ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have he := column x (h z (by simp))
    change sign (table t x) * ((z.2 / (d:ℚ)) * liftSign x (slots z.1).1 *
      liftSign x (slots z.1).2 + evalQ (decode d p) x) =
      ((signed (t ^^^ z.1) (encode x) z.2 + runRaw t p (encode x) : ℤ) : ℚ) / d
    rw [mul_add,ih,Int.cast_add,signed_cast,Nat.testBit_xor,signed_xor]
    unfold table at *
    rw [he]; ring

theorem decode_offset (r : Record) (h : primalOK r = true) :
    Offset (table r.t) (decode r.den r.q) (decode r.den r.a) ∧
    cost (decode r.den r.q) ≤ 14 ∧ Centered (decode r.den r.a) := by
  simp only [primalOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,hq⟩,ha⟩,hc⟩,hm⟩ := h
  have hd' : 0 < (r.den : ℚ) := by exact_mod_cast hd
  have he : quadratic.tail.all (fun c => decide ((slots c).1 ≠ (slots c).2)) = true :=
    by decide +kernel
  refine ⟨fun x => ?_,?_,?_⟩
  · have hx : ∀ y : Four, encode y ∈ points := by decide +kernel
    have e := decode_run 0 r.den x r.a (fun z hz => List.mem_of_mem_tail (ha z hz))
    rw [show sign (table 0 x) = 1 by simp [table,sign],one_mul] at e
    rw [decode_run _ _ _ _ hq,e,← add_div,le_div_iff₀ hd',one_mul]
    exact_mod_cast hm _ (hx x)
  · rw [decode_cost,div_le_iff₀ hd']
    exact_mod_cast hc
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact of_decide_eq_true (List.all_eq_true.mp he _ (ha w hw))

theorem decoded_is_linear (r : Record) (h : linearOK r = true) :
    IsLin (decode r.den r.a) := by
  simp only [linearOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  have he : linear.tail.all (fun c => decide (∃ i, slots c = (none,some i))) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp he _ (h.1 w hw))

theorem decode_linear (r : Record) (h : linearOK r = true) (hp : primalOK r = true) :
    Primal (table r.t) r.tier := by
  have he := decoded_is_linear _ h
  simp only [linearOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  refine ⟨_,_,he,(decode_offset r hp).1,?_⟩
  have hd : r.den > 0 := by simp only [primalOK,Bool.and_eq_true,decide_eq_true_eq] at hp; exact hp.1.1.1.1
  rw [decode_cost,h.2,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

def input (n : ℕ) : Four := fun i => n.testBit i.val

def sampleLaw (w : List ℕ) (h : 0 < w.length) : Law Four where
  e f := (w.map fun n => f (input n)).sum / w.length
  const c := by
    rw [List.map_const',List.sum_replicate,nsmul_eq_mul,div_eq_iff (by positivity),mul_comm]
  add f g := by rw [List.sum_map_add,add_div]
  mul c f := by rw [List.sum_map_mul_left,mul_div_assoc]
  mono hfg := div_le_div_of_nonneg_right (List.sum_le_sum fun _ _ => hfg _) (by positivity)

private theorem sampled {w : List ℕ} (h : 0 < w.length)
    (hw : ∀ x ∈ w, x < 16) (c : ℕ) :
    (sampleLaw w h).e (fun x => sign (table c x)) = (moment w c : ℚ) / w.length := by
  have hx : points.all (fun n => encode (input n) == n) = true := by decide +kernel
  simp only [sampleLaw,moment,Int.cast_list_sum,List.map_map,Function.comp_def,signed_cast,
    Int.cast_one,mul_one]
  congr 2
  apply List.map_congr_left
  intro x h'
  have e := eq_of_beq (List.all_eq_true.mp hx x (List.mem_range.mpr (hw x h')))
  rw [table,e]

def radius (b : ℕ) : ℚ := 1 / (b:ℚ)

theorem decode_dual (r : Record) (h : dualOK r = true) :
    ∃ d, Dual (table r.t) d (radius r.tier) := by
  simp only [dualOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hw⟩,hz⟩,hb⟩ := h
  have hh : (0:ℚ) < r.sample.length := by positivity
  refine ⟨sampleLaw _ hp,by unfold radius; positivity,fun i j => ?_,fun i => ?_⟩
  · have he : (fun x => sign (table r.t x) * prodSpin i j x) =
        fun x => sign (table (r.t ^^^ pairCol i j) x) := by
      funext x
      have e (k) : sign (bit x k) = liftSign x k := by cases k <;> rfl
      change _ = sign ((r.t ^^^ pairCol i j).testBit (encode x))
      rw [Nat.testBit_xor,signed_xor,← table,← table,(pair_column i j).2,signed_xor,e,e]
      rfl
    rw [he,sampled hp hw,hz _ (pair_column i j).1,Int.cast_zero,zero_div]
  let c := pairCol none (some i)
  have hi : ∀ j, pairCol none (some j) ∈ linear.tail := by decide +kernel
  have he : spins i = fun x => sign (table c x) := by
    funext x; rw [show c = pairCol none (some i) from rfl,(pair_column ..).2]; simp [bit,spins]
  rw [he,sampled hp hw,abs_div,abs_of_pos hh,← cast_abs,radius]
  specialize hb c (hi i)
  by_cases h0 : r.tier = 0
  · simp [h0] at hb
    simp [hb,h0]
  have h1 : 0 < (r.tier : ℚ) := by positivity
  simp [h0] at hb
  rw [div_le_div_iff₀ hh h1,one_mul,mul_comm]
  exact_mod_cast hb

theorem exact_law (r : Record) (hr : r ∈ records) :
    (r.tier = 0 ∧ (∃ d, Dual (table r.t) d 0) ∧ ∀ b, ¬Primal (table r.t) b) ∨
    Optimum (table r.t) r.tier (radius r.tier) := by
  have hv := List.all_eq_true.mp certificates.2.1 r hr
  simp only [verified,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hv
  obtain ⟨d,hd⟩ := decode_dual _ hv.1.1
  by_cases h0 : r.tier = 0
  · have he : Dual (table r.t) d 0 := by simpa [radius,h0] using hd
    exact Or.inl ⟨h0,⟨d,he⟩,zero_bias_barrier he⟩
  have he : records.all (fun w => w.tier == 0 || primalOK w) = true := by decide +kernel
  have hp : primalOK r = true := by simpa [h0] using List.all_eq_true.mp he r hr
  refine Or.inr (matching_bounds (decode_linear r (hv.1.2.resolve_left h0) hp) hd ?_ ?_)
  · exact_mod_cast (show 1 ≤ r.tier by omega)
  unfold radius; field_simp
