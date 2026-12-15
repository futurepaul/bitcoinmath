module

public import RhoFloor.Frontier.Track73Duality

@[expose] public section
namespace RhoFloor.Track73.Atlas
noncomputable section

/-- Integer LP dual, normalized by two. -/
def bounded (t : ℕ) (basis mu : List ℕ) (M : ℕ) :=
  mu.length == 16 && mu.sum == 2*M &&
  basis.all fun c =>
    (points.zipWith (fun x (a : Nat) => signed (t ^^^ c) x a) mu).sum.natAbs ≤ 2

theorem norm_floor {t L M : ℕ} {basis mu : List ℕ} (h : bounded t basis mu M = true)
    (ht : Threshold t basis L) : M ≤ L := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hlen,hpos⟩,hz⟩ := h
  let w := points.zip mu
  have ws : w.map Prod.snd = mu := List.map_snd_zip (by rw [hlen]; decide)
  have upper (p : List (ℕ × ℚ)) (hp : ∀ z ∈ p, z.1 ∈ basis) :
      (w.map fun z => (z.2:ℚ) * margin t p z.1).sum ≤ 2 * (p.map fun z => |z.2|).sum := by
    induction p with
    | nil => simp [margin]
    | cons z p ih =>
      have he := hz z.1 (hp z (by simp))
      rw [zip_map] at he
      have castAbs (a : ℤ) (ha : a.natAbs ≤ 2) : |(a : ℚ)| ≤ 2 := by
        have eq : (a.natAbs : ℚ) = |(a:ℚ)| := by
          cases a <;> simp [Int.negSucc_eq,abs_of_nonneg]
        rw [← eq]; exact_mod_cast ha
      have he' := castAbs _ he
      simp only [Int.cast_list_sum,List.map_map,Function.comp_def,signed_cast,Int.cast_natCast] at he'
      specialize ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      have eq (a : ℕ × ℕ) : (a.2:ℚ) * margin t (z :: p) a.1 =
          sign ((t ^^^ z.1).testBit a.1) * (a.2:ℚ) * z.2 + (a.2:ℚ) * margin t p a.1 := by
        simp only [margin,List.map_cons,List.sum_cons]; ring
      simp_rw [eq,List.sum_map_add,List.sum_map_mul_right,List.map_cons,List.sum_cons,mul_add]
      refine add_le_add ((le_abs_self _).trans ?_) ih
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right he' (abs_nonneg _)
  obtain ⟨p,hp,hc,hm⟩ := ht
  have low : (w.map fun z => (z.2:ℚ)).sum ≤
      (w.map fun z => (z.2:ℚ) * margin t p z.1).sum :=
    List.sum_le_sum fun z hz' => le_mul_of_one_le_right (Nat.cast_nonneg _)
      (hm _ (List.of_mem_zip hz').1)
  have he : (w.map fun z => (z.2:ℚ)).sum = (mu.sum:ℚ) := by
    rw [Nat.cast_list_sum,← ws,List.map_map]; rfl
  rw [he,hpos] at low
  push_cast at low
  have hlo : (M : ℚ) ≤ L := by linarith only [low,upper p hp,hc]
  exact_mod_cast hlo

theorem sharp_norms (L : ℕ) :
    (Threshold 0x06bd quadratic L → 19 ≤ L) ∧ (Threshold 0x0359 quadratic L → 9 ≤ L) ∧
    (Threshold 0x0679 cubic L → 7 ≤ L) :=
  ⟨norm_floor (mu := [2,4,0,2,2,0,4,2,5,7,3,5,0,2,0,0]) (by decide +kernel),
   norm_floor (mu := [1,2,2,3,1,0,1,2,1,1,0,2,2,0,0,0]) (by decide +kernel),
   norm_floor (mu := [1,1,1,1,0,1,1,2,1,1,1,1,0,1,1,0]) (by decide +kernel)⟩
