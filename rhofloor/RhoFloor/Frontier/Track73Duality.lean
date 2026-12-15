module

public import RhoFloor.Frontier.Track73Atlas
public import RhoFloor.Frontier.Track73Threshold

@[expose] public section
namespace RhoFloor.Track73.Atlas
noncomputable section

/-- Signed margin of a rational linear combination of Walsh columns. -/
def margin (t : ℕ) (p : List (ℕ × ℚ)) (x : ℕ) :=
  (p.map fun z => sign ((t ^^^ z.1).testBit x) * z.2).sum

def Threshold (t : ℕ) (basis : List ℕ) (L : ℕ) :=
  ∃ p : List (ℕ × ℚ), (∀ z ∈ p, z.1 ∈ basis) ∧
    (p.map fun z => |z.2|).sum ≤ L ∧ ∀ x ∈ points, 1 ≤ margin t p x

theorem zip_map {α β γ : Type} (f : α → β → γ) (s : List α) (t : List β) :
    s.zipWith f t = (s.zip t).map fun z => f z.1 z.2 := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih => cases t <;> simp [ih]

theorem signed_cast (t x : ℕ) (a : ℤ) :
    (signed t x a : ℚ) = sign (t.testBit x) * a := by
  unfold signed sign
  split <;> simp

theorem primal_sound {r : Row} (h : primal r = true) :
    Threshold r.rep (if r.quad then quadratic else cubic)
      (if r.hard then 7 else if bent r.rep then 9 else 19) := by
  let basis := if r.quad then quadratic else cubic
  let L : ℕ := if r.hard then 7 else if bent r.rep then 9 else 19
  simp only [primal,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hd,hlen⟩,hc⟩,hm⟩ := h
  have hp : (0:ℚ) < r.den := by exact_mod_cast hd
  let ps := basis.zip r.coeff
  refine ⟨ps.map (fun z => (z.1,(z.2:ℚ) * (r.den:ℚ)⁻¹)),?_,?_,?_⟩
  · intro z hz
    obtain ⟨⟨i,a⟩,h,rfl⟩ := List.mem_map.mp hz
    exact (List.of_mem_zip h).1
  · have he : (ps.map fun z => |(z.2:ℚ)|).sum = ((r.coeff.map Int.natAbs).sum : ℚ) := by
      have e : ps.map Prod.snd = r.coeff := List.map_snd_zip hlen.le
      conv => rhs; rw [← e]
      have castAbs (z : ℤ) : (z.natAbs : ℚ) = |(z:ℚ)| := by
        cases z <;> simp [Int.negSucc_eq,abs_of_nonneg]
      simp only [Nat.cast_list_sum,List.map_map,Function.comp_def,castAbs]
    simp only [List.map_map,Function.comp_def,abs_mul,abs_inv,abs_of_pos hp,
      List.sum_map_mul_right,he]
    rw [mul_inv_le_iff₀ hp]
    exact_mod_cast hc
  intro x hx
  specialize hm x hx
  rw [zip_map] at hm
  have hh := (Int.cast_le (R := ℚ)).mpr hm
  simp only [Int.cast_natCast,Int.cast_list_sum,List.map_map,Function.comp_def,signed_cast] at hh
  simp only [margin,List.map_map,Function.comp_def,← mul_assoc,List.sum_map_mul_right]
  rw [le_mul_inv_iff₀ hp,one_mul]
  exact hh

theorem dual_sound {t L : ℕ} {basis mu : List ℕ} (h : obstruction t basis mu = true) :
    ¬ Threshold t basis L := by
  simp only [obstruction,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hlen,hpos⟩,hz⟩ := h
  let w := points.zip mu
  have ws : w.map Prod.snd = mu := List.map_snd_zip (by rw [hlen]; decide)
  have van (p : List (ℕ × ℚ)) (hp : ∀ z ∈ p, z.1 ∈ basis) :
      (w.map fun z => (z.2:ℚ) * margin t p z.1).sum = 0 := by
    induction p with
    | nil => simp [margin]
    | cons z p ih =>
      have he := hz z.1 (hp z (by simp))
      rw [zip_map] at he
      have he' := congrArg Int.cast (α := ℤ) (β := ℚ) he
      simp only [Int.cast_list_sum,List.map_map,Function.comp_def,signed_cast,
        Int.cast_natCast,Int.cast_zero] at he'
      specialize ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      have eq (a : ℕ × ℕ) : (a.2:ℚ) * margin t (z :: p) a.1 =
          sign ((t ^^^ z.1).testBit a.1) * (a.2:ℚ) * z.2 + (a.2:ℚ) * margin t p a.1 := by
        simp only [margin,List.map_cons,List.sum_cons]; ring
      simp_rw [eq,List.sum_map_add,ih, List.sum_map_mul_right]
      unfold w
      rw [he',zero_mul,zero_add]
  rintro ⟨p,hp,_,hm⟩
  have low : (w.map fun z => (z.2:ℚ)).sum ≤
      (w.map fun z => (z.2:ℚ) * margin t p z.1).sum :=
    List.sum_le_sum fun z hz' => le_mul_of_one_le_right (Nat.cast_nonneg _)
      (hm _ (List.of_mem_zip hz').1)
  rw [van p hp] at low
  have he : (w.map fun z => (z.2:ℚ)).sum = (mu.sum:ℚ) := by
    rw [Nat.cast_list_sum,← ws,List.map_map]; rfl
  rw [he] at low
  exact (not_lt.mpr low) (by exact_mod_cast hpos)

theorem representative (r : Row) (hr : r ∈ rows) :
    (r.quad = true ↔ ∃ L, Threshold r.rep quadratic L) ∧
    (r.rep ≠ 0x6996 → ∃ L, Threshold r.rep cubic L) ∧
    (r.hard = true → Threshold r.rep cubic 7) := by
  have h := List.all_eq_true.mp checks.1 r hr
  have special : r.rep = 0x6996 → r.quad = false ∧ r.hard = false := by
    have h' : rows.all (fun a => a.rep != 0x6996 || (!a.quad && !a.hard)) = true := by
      decide +kernel
    intro he
    simpa [he] using List.all_eq_true.mp h' r hr
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true] at h
  have primary (he : r.rep ≠ 0x6996) : primal r = true := by
    simpa [he] using h.1.1.1.2
  refine ⟨⟨fun q => ?_,?_⟩,fun he => ?_,fun hh => ?_⟩
  · have ht := primal_sound (primary (fun e => by rw [(special e).1] at q; contradiction))
    rw [ite_eq_left q] at ht
    exact ⟨_,ht⟩
  · rintro ⟨L,hL⟩
    exact h.1.1.1.1.resolve_right (fun ho => dual_sound ho hL)
  · have ht := primal_sound (primary he)
    obtain ⟨p,hp,hc,hm⟩ := ht
    refine ⟨_,p,fun z hz => ?_,hc,hm⟩
    specialize hp z hz
    split at hp
    · exact List.mem_append_left _ hp
    exact hp
  · have ht := primal_sound (primary (fun e => by rw [(special e).2] at hh; contradiction))
    have hq : r.quad = false := by
      by_cases e : r.quad = true
      · simp [Row.hard,Row.covered,e] at hh
      exact Bool.eq_false_iff.mpr e
    simpa [hq,hh] using ht
