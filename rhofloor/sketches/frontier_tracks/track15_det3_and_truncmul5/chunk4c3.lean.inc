/-! ### Case B-rk2 (`Micro-corner #1`), Headline `mc_det3_rk2_a1_ge_6`, and Section 4.4 Headline `mc_det3_ge_7` -/

/-- If a product of four affine functions over `𝔽₂` is cubic (degree ≤ 3), then their linear parts
are linearly dependent over `𝔽₂`! -/
private lemma four_aff_mul_isCubic_imp_dep {n : ℕ} (c₀ c₁ c₂ c₃ : ZMod 2) (w₀ w₁ w₂ w₃ : Vec n)
    (hcub : IsCubic (fun y : Vec n => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y))) :
    ∃ a : Vec 4, a ≠ 0 ∧ a 0 • w₀ + a 1 • w₁ + a 2 • w₂ + a 3 • w₃ = 0 := by
  let M : Matrix (Fin 4) (Fin n) (ZMod 2) := Matrix.of ![w₀, w₁, w₂, w₃]
  by_cases htop : LinearMap.range M.mulVecLin = ⊤
  · exfalso
    have hsurj : ∀ k : Fin 4, ∃ d : Vec n, M.mulVecLin d = Pi.single k 1 := fun k => by
      have hm : Pi.single k (1 : ZMod 2) ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
      exact hm
    rcases hsurj 0 with ⟨d₀, hd₀⟩
    rcases hsurj 1 with ⟨d₁, hd₁⟩
    rcases hsurj 2 with ⟨d₂, hd₂⟩
    rcases hsurj 3 with ⟨d₃, hd₃⟩
    have hdot : ∀ (k : Fin 4) (d : Vec n), M.mulVecLin d = Pi.single k 1 →
        w₀ ⬝ᵥ d = (if k = 0 then 1 else 0) ∧ w₁ ⬝ᵥ d = (if k = 1 then 1 else 0) ∧
        w₂ ⬝ᵥ d = (if k = 2 then 1 else 0) ∧ w₃ ⬝ᵥ d = (if k = 3 then 1 else 0) := by
      intro k d hd
      have h0 := congr_fun hd 0; have h1 := congr_fun hd 1
      have h2 := congr_fun hd 2; have h3 := congr_fun hd 3
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.single_apply, eq_comm] at h0 h1 h2 h3
      exact ⟨h0, h1, h2, h3⟩
    have h0 := hdot 0 d₀ hd₀; have h1 := hdot 1 d₁ hd₁
    have h2 := hdot 2 d₂ hd₂; have h3 := hdot 3 d₃ hd₃
    let F : BFun n := fun y => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y)
    have hD3 : f2Deriv d₃ F = fun y => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) := by
      ext y; simp only [f2Deriv, F, dotProduct_add, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hne : (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 := by decide
      simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte, add_zero]
      calc (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + (w₃ ⬝ᵥ y + 1)) +
            (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y)
          = (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) +
            2 * ((c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y)) := by ring
        _ = _ := by rw [htwo, zero_mul, add_zero]
    have hD2 : f2Deriv d₂ (f2Deriv d₃ F) = fun y => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) := by
      rw [hD3]; ext y; simp only [f2Deriv, dotProduct_add, h2.1, h2.2.1, h2.2.2.1]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hne : (2 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 1 := by decide
      simp only [hne.1, hne.2, ↓reduceIte, add_zero]
      calc (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + (w₂ ⬝ᵥ y + 1)) +
            (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y)
          = (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) + 2 * ((c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y)) := by ring
        _ = _ := by rw [htwo, zero_mul, add_zero]
    have hD1 : f2Deriv d₁ (f2Deriv d₂ (f2Deriv d₃ F)) = fun y => c₀ + w₀ ⬝ᵥ y := by
      rw [hD2]; ext y; simp only [f2Deriv, dotProduct_add, h1.1, h1.2.1]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hne : (1 : Fin 4) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, add_zero]
      calc (c₀ + w₀ ⬝ᵥ y) * (c₁ + (w₁ ⬝ᵥ y + 1)) + (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y)
          = (c₀ + w₀ ⬝ᵥ y) + 2 * ((c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y)) := by ring
        _ = _ := by rw [htwo, zero_mul, add_zero]
    have hD0 : f2Deriv d₀ (f2Deriv d₁ (f2Deriv d₂ (f2Deriv d₃ F))) 0 = 1 := by
      rw [hD1]; simp only [f2Deriv, zero_add, dotProduct_zero, add_zero, h0.1, ↓reduceIte]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c₀ + 1 + c₀ = 1 + 2 * c₀ := by ring
        _ = 1 := by rw [htwo, zero_mul, add_zero]
    have hz : f2Deriv d₀ (f2Deriv d₁ (f2Deriv d₂ (f2Deriv d₃ F))) 0 = 0 := congr_fun (hcub d₀ d₁ d₂ d₃) 0
    rw [hD0] at hz; exact one_ne_zero hz
  · have hlt : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) < 4 := by
      have hle := Submodule.finrank_le (LinearMap.range M.mulVecLin)
      rw [Module.finrank_fin_fun] at hle
      by_contra hge
      have heq : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = 4 := by omega
      exact htop (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq))
    have hMTrk : Mᵀ.rank < 4 := by rwa [Matrix.rank_transpose]
    have hker := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hker
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
      have : Mᵀ.rank = Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) := rfl; omega
    have hex_a : ∃ a : Vec 4, a ≠ 0 ∧ Mᵀ.mulVec a = 0 := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
        ext a; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
        exact ⟨fun ha => by by_contra hne; exact h0 a hne ha, fun ha => ha ▸ Matrix.mulVec_zero _⟩
      rw [hbot, finrank_bot] at hker_pos; omega
    rcases hex_a with ⟨a, hane, hMa0⟩
    refine ⟨a, hane, ?_⟩
    ext j; have hj := congr_fun hMa0 j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    rw [← hj]; ring

/-- Any non-affine quadratic Boolean function `B` of polar rank `≤ 2` equals `(u ⬝ᵥ y) * (v ⬝ᵥ y) + aff`
with `u, v` linearly independent and `polarMat B = wedgeMat u v`! -/
private lemma isQuad_rank_le_two_eq_mul_add_aff {n : ℕ} {B : BFun n} (hBq : IsQuad B)
    (hBrk : quadRank B ≤ 2) (hne : polarMat B ≠ 0) :
    ∃ (u v : Vec n) (aff : BFun n), u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ IsAffine aff ∧
      polarMat B = wedgeMat u v ∧ B = (fun y => (u ⬝ᵥ y) * (v ⬝ᵥ y)) + aff := by
  have hex : ∃ i₀ j₀ : Fin n, polarMat B i₀ j₀ = 1 := by
    by_contra h0; push Not at h0; apply hne; ext i j
    exact (zmod2_eq_zero_or_one (polarMat B i j)).resolve_right (h0 i j)
  rcases hex with ⟨i₀, j₀, hij⟩
  let u : Vec n := (polarMat B).mulVec (Pi.single j₀ 1)
  let v : Vec n := (polarMat B).mulVec (Pi.single i₀ 1)
  have hui : u i₀ = 1 := by simp [u, Matrix.mulVec_single, hij]
  have huj : u j₀ = 0 := by simp [u, Matrix.mulVec_single, polarMat, polarForm_self]
  have hvi : v i₀ = 0 := by simp [v, Matrix.mulVec_single, polarMat, polarForm_self]
  have hvj : v j₀ = 1 := by simp [v, Matrix.mulVec_single, polarMat, polarForm_symm, hij]
  have hune : u ≠ 0 := fun h => by rw [h] at hui; exact zero_ne_one hui
  have hvne : v ≠ 0 := fun h => by rw [h] at hvj; exact zero_ne_one hvj
  have huvne : u ≠ v := fun h => by rw [h, hvi] at hui; exact zero_ne_one hui
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congr_fun hc i₀; have hc1 := congr_fun hc j₀
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hui, huj, hvi, hvj, mul_one, mul_zero,
      add_zero, zero_add, Pi.zero_apply] at hc0 hc1
    intro i; fin_cases i <;> assumption
  let S : Submodule (ZMod 2) (Vec n) := Submodule.span (ZMod 2) ({u, v} : Set (Vec n))
  have hS_le : S ≤ LinearMap.range (polarMat B).mulVecLin := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · exact ⟨Pi.single j₀ 1, rfl⟩
    · exact ⟨Pi.single i₀ 1, rfl⟩
  have hS_dim : Module.finrank (ZMod 2) S = 2 := by
    have hset : ({u, v} : Set (Vec n)) = Set.range ![u, v] := by ext x; simp [Fin.exists_fin_two]
    dsimp only [S]; rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
  have hS_eq : S = LinearMap.range (polarMat B).mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hS_le (by change Module.finrank (ZMod 2) (LinearMap.range (polarMat B).mulVecLin) ≤ 2 at hBrk; omega)
  have hle_sp : LinearMap.range (polarMat B).mulVecLin ≤ S := hS_eq ▸ le_refl _
  rcases alt_matrix_range_le_span2 hBq u v (Pi.single i₀ 1) (Pi.single j₀ 1)
      (by simp [dotProduct_single, hui]) (by simp [dotProduct_single, huj])
      (by simp [dotProduct_single, hvi]) (by simp [dotProduct_single, hvj]) hle_sp with h0 | hw
  · exact (hne h0).elim
  · have hq_uv : IsQuad (fun y : Vec n => (u ⬝ᵥ y) * (v ⬝ᵥ y)) :=
      isAffine_mul_isQuad ⟨0, u, fun _ => by simp⟩ ⟨0, v, fun _ => by simp⟩
    have hpm_uv : polarMat (fun y : Vec n => (u ⬝ᵥ y) * (v ⬝ᵥ y)) = wedgeMat u v := by
      ext a b; simp only [polarMat, polarForm, wedgeMat, dotProduct_add, dotProduct_zero, dotProduct_single, mul_one, add_zero]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (u a + u b) * (v a + v b) + u a * v a + (u b * v b + 0 * 0)
          = u a * v b + v a * u b + 2 * (u a * v a + u b * v b) := by ring
        _ = u a * v b + v a * u b := by rw [h2, zero_mul, add_zero]
    have haff : IsAffine (B + fun y : Vec n => (u ⬝ᵥ y) * (v ⬝ᵥ y)) := by
      rw [isAffine_iff_isQuad_polarMat_zero]
      refine ⟨isQuad_add hBq hq_uv, ?_⟩
      rw [polarMat_add, hw, hpm_uv]; ext a b; exact zmod2_add_self _
    refine ⟨u, v, B + fun y => (u ⬝ᵥ y) * (v ⬝ᵥ y), hune, hvne, huvne, haff, hw, ?_⟩
    ext y; simp only [Pi.add_apply]
    rw [add_comm (B y), ← add_assoc, zmod2_add_self, zero_add]

/-- 6-var Bool evaluator on `(a, c, f, g, h, d)` for `emb6 mode` (`b = 1` or `b = d`, `i = 0`). -/
def rk2F6Bool (mode : Bool) (z : Nat) : Bool :=
  let a := bit8 z 0; let c := bit8 z 1; let f := bit8 z 2
  let g := bit8 z 3; let h := bit8 z 4; let d := bit8 z 5
  let b := if mode then d else true
  xor (xor (a && f && h) (b && f && g)) (xor (c && d && h) (c && (!a) && g))

def rk2Q1Bool (mode : Bool) (h5 y : Nat) : Bool :=
  xor (rk2F6Bool mode (y ^^^ (h5 + 32))) (rk2F6Bool mode y)

def rk2Q1PolarBool (mode : Bool) (h5 : Nat) (i j : Fin 5) : Bool :=
  let ei := 1 <<< i.val
  let ej := 1 <<< j.val
  xor (xor (rk2Q1Bool mode h5 (ei ^^^ ej)) (rk2Q1Bool mode h5 ei))
      (xor (rk2Q1Bool mode h5 ej) (rk2Q1Bool mode h5 0))

private lemma rk2_Q1_4x4_props_dec :
    ([false, true] : List Bool).all (fun mode =>
      (List.finRange 32).all fun h5 =>
        let p (i j : Fin 5) := rk2Q1PolarBool mode h5.val i j
        let pt (i j : Fin 5) := (i.val == 1 && j.val == 3) || (i.val == 3 && j.val == 1) ||
                                (i.val == 2 && j.val == 4) || (i.val == 4 && j.val == 2)
        let nz4 := ([1, 2, 3, 4] : List (Fin 5)).any fun i => ([1, 2, 3, 4] : List (Fin 5)).any fun j => p i j
        let nePT4 := ([1, 2, 3, 4] : List (Fin 5)).any fun i => ([1, 2, 3, 4] : List (Fin 5)).any fun j => p i j != pt i j
        let pfQ := xor (xor (p 1 2 && p 3 4) (p 1 3 && p 2 4)) (p 1 4 && p 2 3)
        let pfS := xor (xor (xor (p 1 2) (pt 1 2) && xor (p 3 4) (pt 3 4))
                            (xor (p 1 3) (pt 1 3) && xor (p 2 4) (pt 2 4)))
                       (xor (p 1 4) (pt 1 4) && xor (p 2 3) (pt 2 3))
        nz4 && nePT4 && (pfQ || pfS)) = true := by decide

/-- Pure-algebra refutation of any 3-gate 5-var program computing BOTH `F₀` (`a*(f*h+c*g) + ...`) and `Q₁`! -/
private lemma no_3gate_F0_and_Q1 (mode : Bool) (P5 : MCProgram 5 3) (Q₁ : BFun 5)
    (F₀ : BFun 5) (hF0_def : F₀ = fun y => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 +
      (if mode then 0 else y 2 * y 3))
    (hF0_mem : F₀ ∈ wireSpan P5 3) (hQ1_mem : Q₁ ∈ wireSpan P5 3) (hQ1_q : IsQuad Q₁)
    (hQ1_nz4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ polarMat Q₁ i j = 1)
    (hQ1_nePT4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧
      polarMat Q₁ i j ≠ (if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then 1 else 0))
    (hQ1_pf : pf4 (polarMat Q₁) 1 2 3 4 = 1 ∨
      pf4 (polarMat Q₁ + Matrix.of fun i j : Fin 5 =>
        if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then (1 : ZMod 2) else 0) 1 2 3 4 = 1) :
    False := by
  let PT : Matrix (Fin 5) (Fin 5) (ZMod 2) := Matrix.of fun i j =>
    if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then 1 else 0
  have hF0_cub : IsCubic F₀ := by
    rw [hF0_def]
    have h01 : IsCubic (fun y : Vec 5 => y 0 * (y 2 * y 4)) := by
      have : (fun y : Vec 5 => y 0 * (y 2 * y 4)) = (fun y => y 0) * ((fun y => y 2) * (fun y => y 4)) := rfl
      rw [this]; exact isCubic_of_aff_mul_quad (isAffine_coord 0) (isAffine_mul_isQuad (isAffine_coord 2) (isAffine_coord 4))
    have h02 : IsCubic (fun y : Vec 5 => y 0 * (y 1 * y 3)) := by
      have : (fun y : Vec 5 => y 0 * (y 1 * y 3)) = (fun y => y 0) * ((fun y => y 1) * (fun y => y 3)) := rfl
      rw [this]; exact isCubic_of_aff_mul_quad (isAffine_coord 0) (isAffine_mul_isQuad (isAffine_coord 1) (isAffine_coord 3))
    have hq1 : IsQuad (fun y : Vec 5 => y 1 * y 3) := isAffine_mul_isQuad (isAffine_coord 1) (isAffine_coord 3)
    have hq2 : IsQuad (fun y : Vec 5 => if mode then (0 : ZMod 2) else y 2 * y 3) := by
      cases mode
      · exact isAffine_mul_isQuad (isAffine_coord 2) (isAffine_coord 3)
      · exact isQuad_of_isAffine (isAffine_const 0)
    have heq : (fun y : Vec 5 => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3)) =
        (fun y => y 0 * (y 2 * y 4)) + (fun y => y 0 * (y 1 * y 3)) +
        (fun y => y 1 * y 3) + (fun y => if mode then 0 else y 2 * y 3) := by ext y; simp only [Pi.add_apply]; ring
    rw [heq]
    exact isCubic_add (isCubic_add (isCubic_add h01 h02) (isCubic_of_isQuad hq1)) (isCubic_of_isQuad hq2)
  have hF0_nq : ¬ IsQuad F₀ := by
    intro hq; have h0 := congr_fun (hq (Pi.single 0 1) (Pi.single 2 1) (Pi.single 4 1)) 0
    rw [hF0_def] at h0; cases mode <;> exact absurd h0 (by decide)
  have hF0_d0_pm : ∀ i j : Fin 5, polarMat (f2Deriv (Pi.single 0 1) F₀) i j = PT i j := by
    have hd0 : f2Deriv (Pi.single 0 1) F₀ = fun y : Vec 5 => y 2 * y 4 + y 1 * y 3 := by
      ext y; rw [hF0_def]; simp only [f2Deriv, Pi.add_apply, Pi.single_apply, ↓reduceIte]
      have hne : (1 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 0 := by decide
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte, add_zero]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (y 0 + 1) * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3) +
            (y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3))
          = y 2 * y 4 + y 1 * y 3 +
            2 * (y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3)) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    intro i j; rw [hd0]; revert i j; decide
  -- Key property 1: `F₀` is NEVER quadratic on any hyperplane `{u ⬝ᵥ y + cu = 0}` with `u ∉ {0, e_0}`!
  have hF0_not_quad_hp : ∀ (u : Vec 5) (cu : ZMod 2), (u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1) →
      ¬ ∃ Qq : BFun 5, IsQuad Qq ∧ ∀ y : Vec 5, u ⬝ᵥ y + cu = 0 → F₀ y = Qq y := by
    intro u cu hu ⟨Qq, hQqq, hQeq⟩
    have hkill_j : ∀ (j p q : Fin 5), u j = 1 →
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => F₀ (cu • Pi.single j 1 +
            (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
              (u 0 * v 0 + u p * v 1 + u q * v 2) • Pi.single j 1))))) 0 = 1 → False := by
      intro j p q huj h3
      let ι : Vec 3 →ₗ[ZMod 2] Vec 5 :=
        { toFun := fun v => v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
            (u 0 * v 0 + u p * v 1 + u q * v 2) • Pi.single j 1
          map_add' := fun x y => by ext k; simp [Pi.single_apply]; ring
          map_smul' := fun r x => by ext k; simp [Pi.single_apply]; ring }
      have hcomp_eq : (fun v : Vec 3 => F₀ (cu • Pi.single j 1 + ι v)) = fun v => Qq (cu • Pi.single j 1 + ι v) := by
        ext v; apply hQeq
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add, dotProduct_smul, dotProduct_single,
          smul_eq_mul, mul_one, huj]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc cu + (u 0 * v 0 + u p * v 1 + u q * v 2 + (u 0 * v 0 + u p * v 1 + u q * v 2)) + cu
            = 2 * (cu + u 0 * v 0 + u p * v 1 + u q * v 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
      have hq3 : IsQuad (fun v : Vec 3 => F₀ (cu • Pi.single j 1 + ι v)) := by
        rw [hcomp_eq]; exact isQuad_comp_affine _ ι hQqq
      have h0 := congr_fun (hq3 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
      rw [h3] at h0; exact one_ne_zero h0
    have h3_eval : ∀ (m' : Bool) (j p q : Fin 5),
        ((j = 1 ∨ j = 3) ∧ p = 2 ∧ q = 4) ∨ ((j = 2 ∨ j = 4) ∧ p = 1 ∧ q = 3) →
        ∀ (c' a0 ap aq : ZMod 2),
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => (fun y : Vec 5 => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 +
            (if m' then 0 else y 2 * y 3)) (c' • Pi.single j 1 +
              (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
                (a0 * v 0 + ap * v 1 + aq * v 2) • Pi.single j 1))))) 0 = 1 := by
      intro m' j p q hc; cases m' <;> rcases hc with ⟨rfl | rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩ <;> decide
    rcases hu with h1 | h2 | h3 | h4
    · exact hkill_j 1 2 4 h1 (by rw [hF0_def]; exact h3_eval mode 1 2 4 (Or.inl ⟨Or.inl rfl, rfl, rfl⟩) cu (u 0) (u 2) (u 4))
    · exact hkill_j 2 1 3 h2 (by rw [hF0_def]; exact h3_eval mode 2 1 3 (Or.inr ⟨Or.inl rfl, rfl, rfl⟩) cu (u 0) (u 1) (u 3))
    · exact hkill_j 3 2 4 h3 (by rw [hF0_def]; exact h3_eval mode 3 2 4 (Or.inl ⟨Or.inr rfl, rfl, rfl⟩) cu (u 0) (u 2) (u 4))
    · exact hkill_j 4 1 3 h4 (by rw [hF0_def]; exact h3_eval mode 4 1 3 (Or.inr ⟨Or.inr rfl, rfl, rfl⟩) cu (u 0) (u 1) (u 3))
  -- Key property 2: if `F₀ = (y 0 + cm) * B + Qq` (`IsQuad B`, `IsQuad Qq`), then `polarMat B = PT` on `{1..4}`!
  have hF0_e0_mul : ∀ (cm : ZMod 2) (B Qq : BFun 5), IsQuad B → IsQuad Qq →
      F₀ = (fun y => (y 0 + cm) * B y + Qq y) →
      ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → polarMat B i j = PT i j := by
    intro cm B Qq hBq hQqq hEq i j hi hj
    have hd0 : f2Deriv (Pi.single 0 1) F₀ = fun y => B y + (y 0 + cm + 1) * f2Deriv (Pi.single 0 1) B y +
        f2Deriv (Pi.single 0 1) Qq y := by
      ext y; rw [hEq]; simp only [f2Deriv, Pi.add_apply, Pi.single_apply, ↓reduceIte]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (y 0 + 1 + cm) * B (y + Pi.single 0 1) + Qq (y + Pi.single 0 1) + ((y 0 + cm) * B y + Qq y)
          = B y + (y 0 + cm + 1) * (B (y + Pi.single 0 1) + B y) + (Qq (y + Pi.single 0 1) + Qq y) +
            2 * ((y 0 + cm) * B y) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    have hpm_eq : polarMat (f2Deriv (Pi.single 0 1) F₀) i j = polarMat B i j := by
      have h1 : f2Deriv (Pi.single 0 1) F₀ = B + ((fun y => y 0 + cm + 1) * f2Deriv (Pi.single 0 1) B) +
          f2Deriv (Pi.single 0 1) Qq := hd0
      rw [h1, polarMat_add, polarMat_add,
        (isAffine_iff_isQuad_polarMat_zero _).mp (isQuad_f2Deriv_isAffine hQqq (Pi.single 0 1)) |>.2,
        add_zero, Matrix.add_apply]
      rcases isQuad_f2Deriv_isAffine hBq (Pi.single 0 1) with ⟨cB, wB, hwB⟩
      have hterm0 : polarMat ((fun y : Vec 5 => y 0 + cm + 1) * f2Deriv (Pi.single 0 1) B) i j = 0 := by
        simp only [polarMat, polarForm, Pi.mul_apply, Pi.add_apply, Pi.zero_apply, zero_add,
          Pi.single_apply, Ne.symm hi, Ne.symm hj, ↓reduceIte, add_zero, hwB, dotProduct_add,
          dotProduct_zero, dotProduct_single, mul_one]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (cm + 1) * (cB + (wB i + wB j)) + (cm + 1) * (cB + wB i) + ((cm + 1) * (cB + wB j) + (cm + 1) * cB)
            = 2 * ((cm + 1) * (cB + wB i + wB j)) := by ring
          _ = 0 := by rw [h2, zero_mul]
      rw [hterm0, add_zero]
    rw [← hpm_eq, hF0_d0_pm]
  -- Key property 3: `F₀ ≠ m * B + Qq` whenever `IsAffine m`, `IsQuad B`, `quadRank B ≤ 2`, `IsQuad Qq`!
  have hF0_not_m_rk2 : ∀ (m B Qq : BFun 5), IsAffine m → IsQuad B → quadRank B ≤ 2 → IsQuad Qq →
      F₀ ≠ m * B + Qq := by
    intro m B Qq ⟨cm, u, hu⟩ hBq hBrk hQqq hEq
    by_cases hout : u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1
    · exact hF0_not_quad_hp u cm hout ⟨Qq, hQqq, fun y hy => by
        have hm0 : m y = 0 := by rw [hu, add_comm]; exact hy
        rw [hEq]; simp [hm0]⟩
    · push Not at hout
      have hu14 : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 :=
        ⟨(zmod2_eq_zero_or_one _).resolve_right hout.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.1,
         (zmod2_eq_zero_or_one _).resolve_right hout.2.2.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.2.2⟩
      rcases zmod2_eq_zero_or_one (u 0) with hu0 | hu0
      · have hm_c : m = fun _ => cm := funext fun y => by
          rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2]
        apply hF0_nq; rw [hEq, hm_c]
        exact isQuad_add (isQuad_smul cm hBq) hQqq
      · have hm_e0 : ∀ y, m y = y 0 + cm := fun y => by
          rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2, add_comm]
        have hB_PT := hF0_e0_mul cm B Qq hBq hQqq (by ext y; rw [hEq]; simp [hm_e0 y])
        have hpf1 : pf4 (polarMat B) 1 2 3 4 = 1 := by
          simp only [pf4, hB_PT (by decide) (by decide)]; decide
        have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpf1
        unfold quadRank at hBrk; omega
  -- Basic setup for `P5`!
  have hwa0 := wireSpan_zero_isAffine P5
  have hL0 := hwa0 _ (gateLhs_mem_wireSpan P5 0)
  have hR0 := hwa0 _ (gateRhs_mem_wireSpan P5 0)
  have hg0q : IsQuad (P5.gateFun 0) := (P5.gateFun_eq_mul 0) ▸ isAffine_mul_isQuad hL0 hR0
  have hg0rk : quadRank (P5.gateFun 0) ≤ 2 := (P5.gateFun_eq_mul 0) ▸ quadRank_aff_mul_le_two hL0 hR0
  have hws1 : ∀ g ∈ wireSpan P5 1, ∃ (a' : BFun 5) (d : ZMod 2), IsAffine a' ∧ g = a' + d • P5.gateFun 0 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 1 (by decide), hc' 2 (by decide), zero_smul, zero_smul, add_zero, add_zero]
  have hws2 : ∀ g ∈ wireSpan P5 2, ∃ (a' : BFun 5) (d0 d1 : ZMod 2),
      IsAffine a' ∧ g = a' + d0 • P5.gateFun 0 + d1 • P5.gateFun 1 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, c' 1, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero, add_assoc]
  rcases hws1 _ (gateLhs_mem_wireSpan P5 1) with ⟨l1, d1, hl1, hL1⟩
  rcases hws1 _ (gateRhs_mem_wireSpan P5 1) with ⟨r1, d2, hr1, hR1⟩
  let m1 : BFun 5 := d1 • r1 + d2 • l1 + fun _ => d1 * d2
  have hm1 : IsAffine m1 := isAffine_add (isAffine_add (isAffine_smul _ hr1) (isAffine_smul _ hl1)) (isAffine_const _)
  have hg1_exp : P5.gateFun 1 = m1 * P5.gateFun 0 + l1 * r1 := by
    rw [P5.gateFun_eq_mul 1, hL1, hR1]; ext y
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1]
    have hgsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
    calc (l1 y + d1 * P5.gateFun 0 y) * (r1 y + d2 * P5.gateFun 0 y)
        = l1 y * r1 y + (d1 * r1 y + d2 * l1 y) * P5.gateFun 0 y +
          (d1 * d2) * (P5.gateFun 0 y * P5.gateFun 0 y) := by ring
      _ = _ := by rw [hgsq]; ring
  rw [wireSpan_mem_iff_exists_comb] at hF0_mem hQ1_mem
  rcases hF0_mem with ⟨aF, fC, haF, _, hFeq⟩
  rcases hQ1_mem with ⟨aQ, qC, haQ, _, hQeq⟩
  -- 1. Show `fC 2 = 1` and `qC 2 = 0` via `hF0_not_m_rk2`!
  have hf2 : fC 2 = 1 := by
    rcases zmod2_eq_zero_or_one (fC 2) with h0 | h1
    · exfalso
      apply hF0_not_m_rk2 (fC 1 • m1) (P5.gateFun 0) (aF + fC 0 • P5.gateFun 0 + fC 1 • (l1 * r1))
        (isAffine_smul _ hm1) hg0q hg0rk
        (isQuad_add (isQuad_add (isQuad_of_isAffine haF) (isQuad_smul _ hg0q)) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1)))
      rw [hFeq, Fin.sum_univ_three, h0, zero_smul, add_zero, hg1_exp]
      ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; ring
    · exact h1
  have hq2 : qC 2 = 0 := by
    rcases zmod2_eq_zero_or_one (qC 2) with h0 | h1; exact h0
    exfalso
    apply hF0_not_m_rk2 ((fC 1 + qC 1) • m1) (P5.gateFun 0)
      (Q₁ + aF + aQ + (fC 0 + qC 0) • P5.gateFun 0 + (fC 1 + qC 1) • (l1 * r1))
      (isAffine_smul _ hm1) hg0q hg0rk
      (isQuad_add (isQuad_add (isQuad_add (isQuad_add hQ1_q (isQuad_of_isAffine haF)) (isQuad_of_isAffine haQ))
        (isQuad_smul _ hg0q)) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1)))
    ext y
    have hF' := congr_fun hFeq y; have hQ' := congr_fun hQeq y
    rw [Fin.sum_univ_three, hf2, one_smul] at hF'
    rw [Fin.sum_univ_three, h1, one_smul] at hQ'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hg1_exp] at hF' hQ' ⊢
    rw [hF', hQ']
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc aF y + (fC 0 * P5.gateFun 0 y + fC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y) + P5.gateFun 2 y)
        = (fC 1 + qC 1) * m1 y * P5.gateFun 0 y +
          (aQ y + (qC 0 * P5.gateFun 0 y + qC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y) + P5.gateFun 2 y) +
            aF y + aQ y + (fC 0 + qC 0) * P5.gateFun 0 y + (fC 1 + qC 1) * (l1 y * r1 y)) +
          2 * (aQ y + qC 0 * P5.gateFun 0 y + qC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y) + P5.gateFun 2 y) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  -- 2. Split on `IsQuad (P5.gateFun 1)`!
  by_cases hq1 : IsQuad (P5.gateFun 1)
  · -- Subcase 2B: `IsQuad g1`! Extract `B₀ = g0` and `B₁ = g1 + d • g0` (both rk ≤ 2)!
    have hws1_q : ∀ g ∈ wireSpan P5 1, IsQuad g := fun g hg => by
      rcases hws1 g hg with ⟨a', d, ha', rfl⟩; exact isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q)
    rcases deg2_product_polar_rank_le_2 (hws1_q _ (gateLhs_mem_wireSpan P5 1))
      (hws1_q _ (gateRhs_mem_wireSpan P5 1)) ((P5.gateFun_eq_mul 1) ▸ hq1) with ⟨p, q, hpq⟩
    rcases hws1 _ (Submodule.add_mem _ (Submodule.smul_mem _ p (gateLhs_mem_wireSpan P5 1))
        (Submodule.smul_mem _ q (gateRhs_mem_wireSpan P5 1))) with ⟨aff1, d, haff1, haff1_eq⟩
    let B₀ : BFun 5 := P5.gateFun 0
    let B₁ : BFun 5 := P5.gateFun 1 + d • P5.gateFun 0
    have hB0q : IsQuad B₀ := hg0q
    have hB1q : IsQuad B₁ := isQuad_add hq1 (isQuad_smul _ hg0q)
    have hB0r : quadRank B₀ ≤ 2 := hg0rk
    have hB1r : quadRank B₁ ≤ 2 := by
      have heq : P5.gateLhs 1 * P5.gateRhs 1 + p • P5.gateLhs 1 + q • P5.gateRhs 1 = B₁ + aff1 := by
        rw [← P5.gateFun_eq_mul 1, add_assoc, haff1_eq]; abel
      rwa [heq, quadRank_add_affine _ _ haff1] at hpq
    have hpm_Q1 : ∃ e0 e1 : ZMod 2, polarMat Q₁ = e0 • polarMat B₀ + e1 • polarMat B₁ := by
      refine ⟨qC 0 + qC 1 * d, qC 1, ?_⟩
      rw [hQeq, Fin.sum_univ_three, hq2, zero_smul, add_zero, polarMat_add,
        (isAffine_iff_isQuad_polarMat_zero aQ).mp haQ |>.2, zero_add]
      have hg1_eq : P5.gateFun 1 = B₁ + d • B₀ := by
        ext y; simp only [B₁, B₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [add_assoc, zmod2_add_self, add_zero]
      rw [hg1_eq]; ext i j
      simp only [polarMat_add, polarMat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B₀]; ring
    rcases hpm_Q1 with ⟨e0, e1, hpmQ1_eq⟩
    have hws2_B : ∀ g ∈ wireSpan P5 2, ∃ (a' : BFun 5) (c0 c1 : ZMod 2),
        IsAffine a' ∧ g = a' + c0 • B₀ + c1 • B₁ := fun g hg => by
      rcases hws2 g hg with ⟨a', c0, c1, ha', rfl⟩
      refine ⟨a', c0 + c1 * d, c1, ha', ?_⟩
      ext y; simp only [B₀, B₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc a' y + c0 * P5.gateFun 0 y + c1 * P5.gateFun 1 y
          = a' y + (c0 + c1 * d) * P5.gateFun 0 y + c1 * (P5.gateFun 1 y + d * P5.gateFun 0 y) +
            2 * (c1 * d * P5.gateFun 0 y) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    rcases hws2_B _ (gateLhs_mem_wireSpan P5 2) with ⟨l2, α0, α1, hl2, hL2⟩
    rcases hws2_B _ (gateRhs_mem_wireSpan P5 2) with ⟨r2, β0, β1, hr2, hR2⟩
    let Q_L : BFun 5 := α0 • B₀ + α1 • B₁
    let Q_R : BFun 5 := β0 • B₀ + β1 • B₁
    have hQ2_quad : IsQuad (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1) :=
      isQuad_add (isQuad_add (isQuad_of_isAffine haF) (isQuad_smul _ hg0q)) (isQuad_smul _ hq1)
    have hF0_g2 : F₀ = P5.gateFun 2 + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1) := by
      rw [hFeq, Fin.sum_univ_three, hf2, one_smul]; abel
    -- Helper for linear-times-quad collapse `F₀ = m * Q_M + quad` with `Q_M ∈ {Q_L, Q_R}`!
    have hkill_lin_quad : ∀ (m : BFun 5) (c0 c1 : ZMod 2) (Qq : BFun 5), IsAffine m → IsQuad Qq →
        F₀ = m * (c0 • B₀ + c1 • B₁) + Qq → False := by
      intro m c0 c1 Qq ⟨cm, u, hu⟩ hQqq hEq
      by_cases hout : u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1
      · exact hF0_not_quad_hp u cm hout ⟨Qq, hQqq, fun y hy => by
          have hm0 : m y = 0 := by rw [hu, add_comm]; exact hy
          rw [hEq]; simp [hm0]⟩
      · push Not at hout
        have hu14 : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 :=
          ⟨(zmod2_eq_zero_or_one _).resolve_right hout.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.1,
           (zmod2_eq_zero_or_one _).resolve_right hout.2.2.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.2.2⟩
        rcases zmod2_eq_zero_or_one (u 0) with hu0 | hu0
        · apply hF0_nq; rw [hEq]
          have hm_c : m = fun _ => cm := funext fun y => by
            rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2]
          rw [hm_c]; exact isQuad_add (isQuad_smul cm (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))) hQqq
        · have hm_e0 : ∀ y, m y = y 0 + cm := fun y => by
            rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2, add_comm]
          have hQM_PT := hF0_e0_mul cm (c0 • B₀ + c1 • B₁) Qq (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))
            hQqq (by ext y; rw [hEq]; simp [hm_e0 y])
          have hc01 : c0 = 1 ∧ c1 = 1 := by
            have hrk4 : 4 ≤ quadRank (c0 • B₀ + c1 • B₁) := by
              refine pf4_eq_one_imp_rank_ge_4 _ (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 ?_
              simp only [pf4, hQM_PT (by decide) (by decide)]; decide
            rcases zmod2_eq_zero_or_one c0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one c1 with rfl | rfl
            · simp only [zero_smul, add_zero] at hrk4; unfold quadRank at hrk4
              have hz : polarMat (0 : BFun 5) = 0 := by ext i j; simp [polarMat, polarForm]
              rw [hz, Matrix.rank_zero] at hrk4; omega
            · simp only [zero_smul, zero_add, one_smul] at hrk4; omega
            · simp only [zero_smul, add_zero, one_smul] at hrk4; omega
            · exact ⟨rfl, rfl⟩
          have hB01_PT : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → polarMat B₀ i j + polarMat B₁ i j = PT i j := by
            intro i j hi hj
            have h := hQM_PT i j hi hj
            simpa [hc01.1, hc01.2, polarMat_add] using h
          rcases zmod2_eq_zero_or_one e0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one e1 with rfl | rfl
          · rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
            rw [hpmQ1_eq] at hij; simp at hij
          · rcases hQ1_pf with hpf1 | hpf2
            · have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₁) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4
                (by simpa [hpmQ1_eq] using hpf1)
              unfold quadRank at hB1r; omega
            · have hpfB0 : pf4 (polarMat B₀) 1 2 3 4 = 1 := by
                have heq : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → (polarMat Q₁ + PT) i j = polarMat B₀ i j := fun i j hi hj => by
                  simp only [Matrix.add_apply, hpmQ1_eq, zero_smul, zero_add, one_smul, ← hB01_PT i j hi hj]
                  rw [add_comm (polarMat B₀ i j), ← add_assoc, zmod2_add_self, zero_add]
                simpa only [pf4, heq (by decide) (by decide)] using hpf2
              have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₀) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpfB0
              unfold quadRank at hB0r; omega
          · rcases hQ1_pf with hpf1 | hpf2
            · have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₀) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4
                (by simpa [hpmQ1_eq] using hpf1)
              unfold quadRank at hB0r; omega
            · have hpfB1 : pf4 (polarMat B₁) 1 2 3 4 = 1 := by
                have heq : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → (polarMat Q₁ + PT) i j = polarMat B₁ i j := fun i j hi hj => by
                  simp only [Matrix.add_apply, hpmQ1_eq, zero_smul, add_zero, one_smul, ← hB01_PT i j hi hj]
                  rw [← add_assoc, zmod2_add_self, zero_add]
                simpa only [pf4, heq (by decide) (by decide)] using hpf2
              have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₁) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpfB1
              unfold quadRank at hB1r; omega
          · rcases hQ1_nePT4 with ⟨i, j, hi, hj, hne⟩
            apply hne
            have h := hB01_PT i j hi hj
            simpa [hpmQ1_eq, PT] using h
    -- Check if `Q_L`, `Q_R`, or `Q_L + Q_R` has zero polar matrix (i.e. is affine)!
    by_cases hL0' : polarMat Q_L = 0
    · have hL_aff : IsAffine (P5.gateLhs 2) := by
        rw [hL2]; refine isAffine_add hl2 ?_
        exact (isAffine_iff_isQuad_polarMat_zero Q_L).mpr ⟨isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q), hL0'⟩
      refine hkill_lin_quad (P5.gateLhs 2) β0 β1
        (P5.gateLhs 2 * r2 + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1))
        hL_aff (isQuad_add (isAffine_mul_isQuad hL_aff hr2) hQ2_quad) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hR2]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
    · by_cases hR0' : polarMat Q_R = 0
      · have hR_aff : IsAffine (P5.gateRhs 2) := by
          rw [hR2]; refine isAffine_add hr2 ?_
          exact (isAffine_iff_isQuad_polarMat_zero Q_R).mpr ⟨isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q), hR0'⟩
        refine hkill_lin_quad (P5.gateRhs 2) α0 α1
          (l2 * P5.gateRhs 2 + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1))
          hR_aff (isQuad_add (isAffine_mul_isQuad hl2 hR_aff) hQ2_quad) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
      · by_cases hLR0 : polarMat (Q_L + Q_R) = 0
        · have hdiff_aff : IsAffine (Q_L + Q_R) :=
            (isAffine_iff_isQuad_polarMat_zero _).mpr
              ⟨isQuad_add (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))
                (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q)), hLR0⟩
          let a' : BFun 5 := Q_L + Q_R
          have hQR_eq : Q_R = Q_L + a' := by ext y; simp only [a', Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
          refine hkill_lin_quad (l2 + r2 + a' + fun _ => 1) α0 α1
            (l2 * (r2 + a') + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1))
            (isAffine_add (isAffine_add (isAffine_add hl2 hr2) hdiff_aff) (isAffine_const 1))
            (isQuad_add (isAffine_mul_isQuad hl2 (isAffine_add hr2 hdiff_aff)) hQ2_quad) ?_
          rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]
          ext y; have hQReq := congr_fun hQR_eq y
          simp only [Q_L, Q_R, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hQReq ⊢
          have hsq : (α0 * B₀ y + α1 * B₁ y) * (α0 * B₀ y + α1 * B₁ y) = α0 * B₀ y + α1 * B₁ y := zmod2_mul_self _
          calc (l2 y + α0 * B₀ y + α1 * B₁ y) * (r2 y + β0 * B₀ y + β1 * B₁ y) +
                (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y)
              = (l2 y + (α0 * B₀ y + α1 * B₁ y)) * (r2 y + (α0 * B₀ y + α1 * B₁ y + a' y)) +
                (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y) := by rw [add_assoc (r2 y), hQReq]; ring
            _ = (α0 * B₀ y + α1 * B₁ y) * (α0 * B₀ y + α1 * B₁ y) +
                (l2 y + r2 y + a' y) * (α0 * B₀ y + α1 * B₁ y) + l2 y * (r2 y + a' y) +
                (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y) := by ring
            _ = _ := by rw [hsq]; ring
        · -- Both `polarMat B₀ ≠ 0`, `polarMat B₁ ≠ 0`, AND `IsCubic (B₀ * B₁)`!
          have hB0_ne : polarMat B₀ ≠ 0 := by
            intro h0
            have hL1' : α1 = 1 := by
              rcases zmod2_eq_zero_or_one α1 with rfl | rfl
              · exfalso; apply hL0'; simp [Q_L, polarMat_add, polarMat_smul, h0]
              · rfl
            have hR1' : β1 = 1 := by
              rcases zmod2_eq_zero_or_one β1 with rfl | rfl
              · exfalso; apply hR0'; simp [Q_R, polarMat_add, polarMat_smul, h0]
              · rfl
            apply hLR0; rw [polarMat_add]; simp [Q_L, Q_R, hL1', hR1', polarMat_add, polarMat_smul, h0]; ext i j; exact zmod2_add_self _
          have hB1_ne : polarMat B₁ ≠ 0 := by
            intro h0
            have hL0'' : α0 = 1 := by
              rcases zmod2_eq_zero_or_one α0 with rfl | rfl
              · exfalso; apply hL0'; simp [Q_L, polarMat_add, polarMat_smul, h0]
              · rfl
            have hR0'' : β0 = 1 := by
              rcases zmod2_eq_zero_or_one β0 with rfl | rfl
              · exfalso; apply hR0'; simp [Q_R, polarMat_add, polarMat_smul, h0]
              · rfl
            apply hLR0; rw [polarMat_add]; simp [Q_L, Q_R, hL0'', hR0'', polarMat_add, polarMat_smul, h0]; ext i j; exact zmod2_add_self _
          have hQLR_cub : IsCubic (Q_L * Q_R) := by
            have heq : Q_L * Q_R = F₀ + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1) +
                (l2 * Q_R + r2 * Q_L + l2 * r2) := by
              rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
              simp only [Q_L, Q_R, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc (α0 * B₀ y + α1 * B₁ y) * (β0 * B₀ y + β1 * B₁ y)
                  = (l2 y + α0 * B₀ y + α1 * B₁ y) * (r2 y + β0 * B₀ y + β1 * B₁ y) +
                    (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y) +
                    (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y) +
                    (l2 y * (β0 * B₀ y + β1 * B₁ y) + r2 y * (α0 * B₀ y + α1 * B₁ y) + l2 y * r2 y) +
                    2 * (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y +
                      l2 y * (β0 * B₀ y + β1 * B₁ y) + r2 y * (α0 * B₀ y + α1 * B₁ y) + l2 y * r2 y) := by ring
                _ = _ := by rw [h2, zero_mul, add_zero]
            rw [heq]
            exact isCubic_add (isCubic_add hF0_cub (isCubic_of_isQuad hQ2_quad))
              (isCubic_add (isCubic_add (isCubic_of_aff_mul_quad hl2 (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q)))
                (isCubic_of_aff_mul_quad hr2 (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))))
                (isCubic_of_isQuad (isAffine_mul_isQuad hl2 hr2)))
          have hB01_cub : IsCubic (B₀ * B₁) := by
            have hdet : α0 * β1 + α1 * β0 = 1 := by
              rcases zmod2_eq_zero_or_one α0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one α1 with rfl | rfl <;>
                rcases zmod2_eq_zero_or_one β0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one β1 with rfl | rfl
              all_goals
                try (exfalso; apply hL0'; simp [Q_L, polarMat_add, polarMat_smul])
                try (exfalso; apply hR0'; simp [Q_R, polarMat_add, polarMat_smul])
                try (exfalso; apply hLR0; simp [Q_L, Q_R, polarMat_add, polarMat_smul]; ext i j; exact zmod2_add_self _)
                try decide
            have heq : B₀ * B₁ = Q_L * Q_R + (α0 * β0) • B₀ + (α1 * β1) • B₁ := by
              ext y; simp only [Q_L, Q_R, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
              have hsq0 : B₀ y * B₀ y = B₀ y := zmod2_mul_self _
              have hsq1 : B₁ y * B₁ y = B₁ y := zmod2_mul_self _
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc B₀ y * B₁ y = (α0 * β1 + α1 * β0) * (B₀ y * B₁ y) := by rw [hdet, one_mul]
                _ = (α0 * B₀ y + α1 * B₁ y) * (β0 * B₀ y + β1 * B₁ y) + α0 * β0 * (B₀ y * B₀ y) +
                    α1 * β1 * (B₁ y * B₁ y) + 2 * (α0 * β0 * (B₀ y * B₀ y) + α1 * β1 * (B₁ y * B₁ y)) := by ring
                _ = _ := by rw [hsq0, hsq1, h2, zero_mul, add_zero]
            rw [heq]; exact isCubic_add (isCubic_add hQLR_cub (isCubic_of_isQuad (isQuad_smul _ hB0q)))
              (isCubic_of_isQuad (isQuad_smul _ hB1q))
          rcases isQuad_rank_le_two_eq_mul_add_aff hB0q hB0r hB0_ne with ⟨u0, v0, a0, hu0ne, hv0ne, huv0ne, ha0, hpmB0, hB0eq⟩
          rcases isQuad_rank_le_two_eq_mul_add_aff hB1q hB1r hB1_ne with ⟨u1, v1, a1, hu1ne, hv1ne, huv1ne, ha1, hpmB1, hB1eq⟩
          have h4cub : IsCubic (fun y : Vec 5 => (0 + u0 ⬝ᵥ y) * (0 + v0 ⬝ᵥ y) * (0 + u1 ⬝ᵥ y) * (0 + v1 ⬝ᵥ y)) := by
            have heq : (fun y : Vec 5 => (0 + u0 ⬝ᵥ y) * (0 + v0 ⬝ᵥ y) * (0 + u1 ⬝ᵥ y) * (0 + v1 ⬝ᵥ y)) =
                B₀ * B₁ + a1 * (fun y => (u0 ⬝ᵥ y) * (v0 ⬝ᵥ y)) + a0 * (fun y => (u1 ⬝ᵥ y) * (v1 ⬝ᵥ y)) + a0 * a1 := by
              rw [hB0eq, hB1eq]; ext y; simp only [Pi.add_apply, Pi.mul_apply, zero_add]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc u0 ⬝ᵥ y * (v0 ⬝ᵥ y) * (u1 ⬝ᵥ y) * (v1 ⬝ᵥ y)
                  = (u0 ⬝ᵥ y * (v0 ⬝ᵥ y) + a0 y) * (u1 ⬝ᵥ y * (v1 ⬝ᵥ y) + a1 y) +
                    a1 y * (u0 ⬝ᵥ y * (v0 ⬝ᵥ y)) + a0 y * (u1 ⬝ᵥ y * (v1 ⬝ᵥ y)) + a0 y * a1 y +
                    2 * (a1 y * (u0 ⬝ᵥ y * (v0 ⬝ᵥ y)) + a0 y * (u1 ⬝ᵥ y * (v1 ⬝ᵥ y)) + a0 y * a1 y) := by ring
                _ = _ := by rw [h2, zero_mul, add_zero]
            rw [heq]
            exact isCubic_add (isCubic_add (isCubic_add hB01_cub
              (isCubic_of_aff_mul_quad ha1 (isAffine_mul_isQuad ⟨0, u0, fun _ => by simp⟩ ⟨0, v0, fun _ => by simp⟩)))
              (isCubic_of_aff_mul_quad ha0 (isAffine_mul_isQuad ⟨0, u1, fun _ => by simp⟩ ⟨0, v1, fun _ => by simp⟩)))
              (isCubic_of_isQuad (isAffine_mul_isQuad ha0 ha1))
          rcases four_aff_mul_isCubic_imp_dep 0 0 0 0 u0 v0 u1 v1 h4cub with ⟨c, hcne, hdep⟩
          let s : Vec 5 := c 0 • u0 + c 1 • v0
          have hs_eq1 : s = c 2 • u1 + c 3 • v1 := by
            calc s = (c 0 • u0 + c 1 • v0 + c 2 • u1 + c 3 • v1) + (c 2 • u1 + c 3 • v1) := by
                  ext k; simp only [s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
                  calc c 0 * u0 k + c 1 * v0 k = c 0 * u0 k + c 1 * v0 k + 2 * (c 2 * u1 k + c 3 * v1 k) := by
                        rw [h2, zero_mul, add_zero]
                    _ = _ := by ring
              _ = c 2 • u1 + c 3 • v1 := by rw [hdep, zero_add]
          have hsne : s ≠ 0 := by
            intro hs0
            have h01 : c 0 = 0 ∧ c 1 = 0 := by
              rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
              · exact ⟨h0, h1⟩
              · exfalso; apply hv0ne; simpa [s, h0, h1] using hs0
              · exfalso; apply hu0ne; simpa [s, h0, h1] using hs0
              · exfalso; apply huv0ne; have : u0 + v0 = 0 := by simpa [s, h0, h1] using hs0
                calc u0 = (u0 + v0) + v0 := by rw [add_assoc, vec_add_self, add_zero]
                  _ = v0 := by rw [this, zero_add]
            have h23 : c 2 = 0 ∧ c 3 = 0 := by
              rw [hs0] at hs_eq1
              rcases zmod2_eq_zero_or_one (c 2) with h2 | h2 <;> rcases zmod2_eq_zero_or_one (c 3) with h3 | h3
              · exact ⟨h2, h3⟩
              · exfalso; apply hv1ne; simpa [h2, h3] using hs_eq1.symm
              · exfalso; apply hu1ne; simpa [h2, h3] using hs_eq1.symm
              · exfalso; apply huv1ne; have : u1 + v1 = 0 := by simpa [h2, h3] using hs_eq1.symm
                calc u1 = (u1 + v1) + v1 := by rw [add_assoc, vec_add_self, add_zero]
                  _ = v1 := by rw [this, zero_add]
            exact hcne (by ext i; fin_cases i <;> [exact h01.1; exact h01.2; exact h23.1; exact h23.2])
          -- On `{s ⬝ᵥ y = 0}`, BOTH `B₀` and `B₁` agree with affine functions, so `F₀` agrees with a quadratic!
          have hB_aff_on_s : ∀ (u v : Vec 5) (a : BFun 5) (p0 p1 : ZMod 2), IsAffine a →
              s = p0 • u + p1 • v →
              ∃ A : BFun 5, IsAffine A ∧ ∀ y : Vec 5, s ⬝ᵥ y = 0 → ((u ⬝ᵥ y) * (v ⬝ᵥ y) + a y) = A y := by
            intro u v a p0 p1 ha hsp
            rcases zmod2_eq_zero_or_one p0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one p1 with rfl | rfl
            · exfalso; exact hsne (by simpa using hsp)
            · refine ⟨a, ha, fun y hy => ?_⟩
              have hv0 : v ⬝ᵥ y = 0 := by simpa [hsp] using hy
              rw [hv0, mul_zero, zero_add]
            · refine ⟨a, ha, fun y hy => ?_⟩
              have hu0 : u ⬝ᵥ y = 0 := by simpa [hsp] using hy
              rw [hu0, zero_mul, zero_add]
            · refine ⟨(fun y => u ⬝ᵥ y) + a, isAffine_add ⟨0, u, fun _ => by simp⟩ ha, fun y hy => ?_⟩
              have huv : u ⬝ᵥ y + v ⬝ᵥ y = 0 := by simpa [hsp, add_dotProduct] using hy
              have hv_eq : v ⬝ᵥ y = u ⬝ᵥ y := by
                calc v ⬝ᵥ y = u ⬝ᵥ y + (u ⬝ᵥ y + v ⬝ᵥ y) := by rw [← add_assoc, zmod2_add_self, zero_add]
                  _ = u ⬝ᵥ y := by rw [huv, add_zero]
              rw [hv_eq, zmod2_mul_self]; rfl
          rcases hB_aff_on_s u0 v0 a0 (c 0) (c 1) ha0 rfl with ⟨A0, hA0, hB0s⟩
          rcases hB_aff_on_s u1 v1 a1 (c 2) (c 3) ha1 hs_eq1 with ⟨A1, hA1, hB1s⟩
          have hs_e0 : s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 0 := by
            by_contra hnot
            have hor : s 1 = 1 ∨ s 2 = 1 ∨ s 3 = 1 ∨ s 4 = 1 := by
              by_cases h1 : s 1 = 1; · exact Or.inl h1
              by_cases h2 : s 2 = 1; · exact Or.inr (Or.inl h2)
              by_cases h3 : s 3 = 1; · exact Or.inr (Or.inr (Or.inl h3))
              by_cases h4 : s 4 = 1; · exact Or.inr (Or.inr (Or.inr h4))
              exact (hnot ⟨(zmod2_eq_zero_or_one _).resolve_right h1, (zmod2_eq_zero_or_one _).resolve_right h2,
                (zmod2_eq_zero_or_one _).resolve_right h3, (zmod2_eq_zero_or_one _).resolve_right h4⟩).elim
            refine hF0_not_quad_hp s 0 hor ⟨(l2 + α0 • A0 + α1 • A1) * (r2 + β0 • A0 + β1 • A1) +
                (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1),
              isQuad_add (isAffine_mul_isQuad (isAffine_add (isAffine_add hl2 (isAffine_smul _ hA0)) (isAffine_smul _ hA1))
                (isAffine_add (isAffine_add hr2 (isAffine_smul _ hA0)) (isAffine_smul _ hA1))) hQ2_quad, fun y hy => ?_⟩
            rw [add_zero] at hy
            rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]
            have h0y : B₀ y = A0 y := by rw [hB0eq]; exact hB0s y hy
            have h1y : B₁ y = A1 y := by rw [hB1eq]; exact hB1s y hy
            simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h0y, h1y]
          -- Since `s ∈ {e_0}` and `s ∈ span{u0, v0} ∩ span{u1, v1}`, BOTH `polarMat B₀` and `polarMat B₁` vanish on `{1..4}`!
          have hwedge_zero : ∀ (u v : Vec 5) (p0 p1 : ZMod 2), s = p0 • u + p1 • v →
              ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → wedgeMat u v i j = 0 := by
            intro u v p0 p1 hsp i j hi hj
            have hsi : s i = 0 := by fin_cases i <;> [exact (hi rfl).elim; exact hs_e0.1; exact hs_e0.2.1; exact hs_e0.2.2.1; exact hs_e0.2.2.2]
            have hsj : s j = 0 := by fin_cases j <;> [exact (hj rfl).elim; exact hs_e0.1; exact hs_e0.2.1; exact hs_e0.2.2.1; exact hs_e0.2.2.2]
            rcases zmod2_eq_zero_or_one p0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one p1 with rfl | rfl
            · exact (hsne (by simpa using hsp)).elim
            · have hvi : v i = 0 := by simpa [hsp] using hsi
              have hvj : v j = 0 := by simpa [hsp] using hsj
              simp [wedgeMat, hvi, hvj]
            · have hui : u i = 0 := by simpa [hsp] using hsi
              have huj : u j = 0 := by simpa [hsp] using hsj
              simp [wedgeMat, hui, huj]
            · have hui : u i = v i := by
                have h : u i + v i = 0 := by simpa [hsp] using hsi
                calc u i = (u i + v i) + v i := by rw [add_assoc, zmod2_add_self, add_zero]
                  _ = v i := by rw [h, zero_add]
              have huj : u j = v j := by
                have h : u j + v j = 0 := by simpa [hsp] using hsj
                calc u j = (u j + v j) + v j := by rw [add_assoc, zmod2_add_self, add_zero]
                  _ = v j := by rw [h, zero_add]
              simp only [wedgeMat, Matrix.of_apply, hui, huj]; rw [mul_comm (v j), zmod2_add_self]
          rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
          rw [hpmQ1_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
            hpmB0, hpmB1, hwedge_zero u0 v0 (c 0) (c 1) rfl i j hi hj,
            hwedge_zero u1 v1 (c 2) (c 3) hs_eq1 i j hi hj] at hij
          simp at hij
  · -- Subcase 2A: `¬ IsQuad (P5.gateFun 1)`!
    have hq1_zero : qC 1 = 0 := by
      rcases zmod2_eq_zero_or_one (qC 1) with h0 | h1; exact h0
      exfalso; apply hq1
      have heq : P5.gateFun 1 = Q₁ + aQ + qC 0 • P5.gateFun 0 := by
        rw [hQeq, Fin.sum_univ_three, hq2, h1]; ext y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc P5.gateFun 1 y = P5.gateFun 1 y + 2 * (aQ y + qC 0 * P5.gateFun 0 y) := by rw [h2, zero_mul, add_zero]
          _ = _ := by ring
      rw [heq]; exact isQuad_add (isQuad_add hQ1_q (isQuad_of_isAffine haQ)) (isQuad_smul _ hg0q)
    have hq0_one : qC 0 = 1 := by
      rcases zmod2_eq_zero_or_one (qC 0) with h0 | h1
      · exfalso; rcases hQ1_nz4 with ⟨i, j, _, _, hij⟩
        have hQaff : IsAffine Q₁ := by rw [hQeq, Fin.sum_univ_three, h0, hq1_zero, hq2]; simpa using haQ
        rw [(isAffine_iff_isQuad_polarMat_zero Q₁).mp hQaff |>.2] at hij; exact zero_ne_one hij
      · exact h1
    have hpm_g0_Q1 : polarMat (P5.gateFun 0) = polarMat Q₁ := by
      rw [hQeq, Fin.sum_univ_three, hq0_one, hq1_zero, hq2, zero_smul, zero_smul, add_zero, add_zero, one_smul,
        polarMat_add, (isAffine_iff_isQuad_polarMat_zero aQ).mp haQ |>.2, zero_add]
    have hdne : d1 ≠ 0 ∨ d2 ≠ 0 := by
      by_contra h0; push Not at h0; apply hq1
      have : P5.gateFun 1 = l1 * r1 := by rw [hg1_exp]; ext y; simp [m1, h0.1, h0.2]
      rw [this]; exact isAffine_mul_isQuad hl1 hr1
    -- Factor `l1 * r1 = m1 * u1` identically!
    have hex_u1 : ∃ u1 : BFun 5, IsAffine u1 ∧ l1 * r1 = m1 * u1 := by
      rcases zmod2_eq_zero_or_one d1 with rfl | rfl <;> rcases zmod2_eq_zero_or_one d2 with rfl | rfl
      · exact (hdne.elim (fun h => h rfl) (fun h => h rfl)).elim
      · exact ⟨r1, hr1, by ext y; simp [m1]⟩
      · exact ⟨l1, hl1, by ext y; simp [m1, mul_comm]⟩
      · refine ⟨l1, hl1, ?_⟩; ext y; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, m1]
        have hsq : l1 y * l1 y = l1 y := zmod2_mul_self _
        calc l1 y * r1 y = (r1 y + l1 y + 1) * l1 y + (l1 y * l1 y + l1 y) := by ring
          _ = (r1 y + l1 y + 1) * l1 y := by rw [hsq, zmod2_add_self, add_zero]
    rcases hex_u1 with ⟨u1, hu1, hlr1_eq⟩
    have hg1_fac : P5.gateFun 1 = m1 * (P5.gateFun 0 + u1) := by
      rw [hg1_exp, hlr1_eq]; ext y; simp only [Pi.add_apply, Pi.mul_apply]; ring
    rcases hL0 with ⟨cL0, wL0, hwL0⟩
    rcases hR0 with ⟨cR0, wR0, hwR0⟩
    rcases hm1 with ⟨cm1, wm1, hwm1⟩
    rcases hu1 with ⟨cu1, wu1, hwu1⟩
    have hpm_g0_w : polarMat (P5.gateFun 0) = wedgeMat wL0 wR0 := by
      rw [P5.gateFun_eq_mul 0]; ext a b
      simp only [polarMat, polarForm, Pi.mul_apply, hwL0, hwR0, wedgeMat, Matrix.of_apply,
        dotProduct_add, dotProduct_zero, dotProduct_single, mul_one, add_zero]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (cL0 + (wL0 a + wL0 b)) * (cR0 + (wR0 a + wR0 b)) + (cL0 + wL0 a) * (cR0 + wR0 a) +
            ((cL0 + wL0 b) * (cR0 + wR0 b) + cL0 * cR0)
          = wL0 a * wR0 b + wR0 a * wL0 b +
            2 * (cL0 * cR0 + cL0 * wR0 a + cL0 * wR0 b + cR0 * wL0 a + cR0 * wL0 b + wL0 a * wR0 a + wL0 b * wR0 b) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    -- Show `{wm1, wL0, wR0}` are linearly independent (since `¬ IsQuad g1`)!
    have hli3 : ∀ (a b c : ZMod 2), a • wm1 + b • wL0 + c • wR0 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c hsum
      have hbad : ∀ (a b c : ZMod 2), a • wm1 + b • wL0 + c • wR0 = 0 → (a = 1 ∨ b = 1 ∨ c = 1) → False := by
        intro a b c hsum hor
        have hq : IsQuad (m1 * P5.gateFun 0) := by
          have hrel : ∀ y : Vec 5, a * (wm1 ⬝ᵥ y) + b * (wL0 ⬝ᵥ y) + c * (wR0 ⬝ᵥ y) = 0 := fun y => by
            have := congrArg (fun v => v ⬝ᵥ y) hsum
            simpa [add_dotProduct, smul_dotProduct, zero_dotProduct] using this
          have hquad_of : ∀ (f1 f2 f3 : BFun 5) (p q r : ZMod 2), IsAffine f1 → IsAffine f2 → IsAffine f3 →
              (∀ y, f1 y = p + q * f2 y + r * f3 y) → IsQuad (f1 * (f2 * f3)) := by
            intro f1 f2 f3 p q r _ hf2' hf3' hf1eq
            have heq : f1 * (f2 * f3) = (p + q + r) • (f2 * f3) := by
              ext y; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hf1eq y]
              have hsq2 : f2 y * f2 y = f2 y := zmod2_mul_self _
              have hsq3 : f3 y * f3 y = f3 y := zmod2_mul_self _
              calc (p + q * f2 y + r * f3 y) * (f2 y * f3 y)
                  = p * (f2 y * f3 y) + q * ((f2 y * f2 y) * f3 y) + r * (f2 y * (f3 y * f3 y)) := by ring
                _ = (p + q + r) * (f2 y * f3 y) := by rw [hsq2, hsq3]; ring
            rw [heq]; exact isQuad_smul _ (isAffine_mul_isQuad hf2' hf3')
          rw [P5.gateFun_eq_mul 0]
          rcases hor with rfl | rfl | rfl
          · refine hquad_of m1 (P5.gateLhs 0) (P5.gateRhs 0) (cm1 + b * cL0 + c * cR0) b c ⟨cm1, wm1, hwm1⟩ ⟨cL0, wL0, hwL0⟩ ⟨cR0, wR0, hwR0⟩ (fun y => ?_)
            have h := hrel y; simp only [one_mul] at h
            rw [hwm1, hwL0, hwR0]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc cm1 + wm1 ⬝ᵥ y = cm1 + (wm1 ⬝ᵥ y + b * wL0 ⬝ᵥ y + c * wR0 ⬝ᵥ y) + b * wL0 ⬝ᵥ y + c * wR0 ⬝ᵥ y +
                  2 * (b * wL0 ⬝ᵥ y + c * wR0 ⬝ᵥ y + b * cL0 + c * cR0) := by ring
              _ = (cm1 + b * cL0 + c * cR0) + b * (cL0 + wL0 ⬝ᵥ y) + c * (cR0 + wR0 ⬝ᵥ y) := by rw [h, h2]; ring
          · have : m1 * (P5.gateLhs 0 * P5.gateRhs 0) = P5.gateLhs 0 * (m1 * P5.gateRhs 0) := by ext y; simp only [Pi.mul_apply]; ring
            rw [this]
            refine hquad_of (P5.gateLhs 0) m1 (P5.gateRhs 0) (cL0 + a * cm1 + c * cR0) a c ⟨cL0, wL0, hwL0⟩ ⟨cm1, wm1, hwm1⟩ ⟨cR0, wR0, hwR0⟩ (fun y => ?_)
            have h := hrel y; simp only [one_mul] at h
            rw [hwm1, hwL0, hwR0]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc cL0 + wL0 ⬝ᵥ y = cL0 + (a * wm1 ⬝ᵥ y + wL0 ⬝ᵥ y + c * wR0 ⬝ᵥ y) + a * wm1 ⬝ᵥ y + c * wR0 ⬝ᵥ y +
                  2 * (a * wm1 ⬝ᵥ y + c * wR0 ⬝ᵥ y + a * cm1 + c * cR0) := by ring
              _ = (cL0 + a * cm1 + c * cR0) + a * (cm1 + wm1 ⬝ᵥ y) + c * (cR0 + wR0 ⬝ᵥ y) := by rw [h, h2]; ring
          · have : m1 * (P5.gateLhs 0 * P5.gateRhs 0) = P5.gateRhs 0 * (m1 * P5.gateLhs 0) := by ext y; simp only [Pi.mul_apply]; ring
            rw [this]
            refine hquad_of (P5.gateRhs 0) m1 (P5.gateLhs 0) (cR0 + a * cm1 + b * cL0) a b ⟨cR0, wR0, hwR0⟩ ⟨cm1, wm1, hwm1⟩ ⟨cL0, wL0, hwL0⟩ (fun y => ?_)
            have h := hrel y; simp only [one_mul] at h
            rw [hwm1, hwL0, hwR0]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc cR0 + wR0 ⬝ᵥ y = cR0 + (a * wm1 ⬝ᵥ y + b * wL0 ⬝ᵥ y + wR0 ⬝ᵥ y) + a * wm1 ⬝ᵥ y + b * wL0 ⬝ᵥ y +
                  2 * (a * wm1 ⬝ᵥ y + b * wL0 ⬝ᵥ y + a * cm1 + b * cL0) := by ring
              _ = (cR0 + a * cm1 + b * cL0) + a * (cm1 + wm1 ⬝ᵥ y) + b * (cL0 + wL0 ⬝ᵥ y) := by rw [h, h2]; ring
        apply hq1; rw [hg1_exp]; exact isQuad_add hq (isAffine_mul_isQuad hl1 hr1)
      rcases zmod2_eq_zero_or_one a with ha | ha <;> rcases zmod2_eq_zero_or_one b with hb | hb <;>
        rcases zmod2_eq_zero_or_one c with hc | hc
      · exact ⟨ha, hb, hc⟩
      · exact (hbad a b c hsum (Or.inr (Or.inr hc))).elim
      · exact (hbad a b c hsum (Or.inr (Or.inl hb))).elim
      · exact (hbad a b c hsum (Or.inr (Or.inl hb))).elim
      · exact (hbad a b c hsum (Or.inl ha)).elim
      · exact (hbad a b c hsum (Or.inl ha)).elim
      · exact (hbad a b c hsum (Or.inl ha)).elim
      · exact (hbad a b c hsum (Or.inl ha)).elim
    -- Expand `L₂ = α • g1 + (aA + cA • g0)` and `R₂ = β • g1 + (aB + cB • g0)`!
    rcases hws2 _ (gateLhs_mem_wireSpan P5 2) with ⟨aA, cA, α, haA, hL2⟩
    rcases hws2 _ (gateRhs_mem_wireSpan P5 2) with ⟨aB, cB, β, haB, hR2⟩
    -- Helper: if `F₀` agrees with a quadratic on `{s ⬝ᵥ y + cs = 0}` for `s ∈ {wL0, wR0, wL0 + wR0}`, contradict `hQ1_nz4`!
    have hkill_s_in_g0 : ∀ (p0 p1 : ZMod 2) (cs : ZMod 2), (p0 = 1 ∨ p1 = 1) →
        (∃ Qq : BFun 5, IsQuad Qq ∧ ∀ y : Vec 5, (p0 • wL0 + p1 • wR0) ⬝ᵥ y + cs = 0 → F₀ y = Qq y) → False := by
      intro p0 p1 cs hp hquad
      let s : Vec 5 := p0 • wL0 + p1 • wR0
      have hs14 : s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 0 := by
        by_contra hnot
        have hor : s 1 = 1 ∨ s 2 = 1 ∨ s 3 = 1 ∨ s 4 = 1 := by
          by_cases h1 : s 1 = 1; · exact Or.inl h1
          by_cases h2 : s 2 = 1; · exact Or.inr (Or.inl h2)
          by_cases h3 : s 3 = 1; · exact Or.inr (Or.inr (Or.inl h3))
          by_cases h4 : s 4 = 1; · exact Or.inr (Or.inr (Or.inr h4))
          exact (hnot ⟨(zmod2_eq_zero_or_one _).resolve_right h1, (zmod2_eq_zero_or_one _).resolve_right h2,
            (zmod2_eq_zero_or_one _).resolve_right h3, (zmod2_eq_zero_or_one _).resolve_right h4⟩).elim
        exact hF0_not_quad_hp s cs hor hquad
      rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
      rw [← hpm_g0_Q1, hpm_g0_w] at hij
      have hsi : s i = 0 := by fin_cases i <;> [exact (hi rfl).elim; exact hs14.1; exact hs14.2.1; exact hs14.2.2.1; exact hs14.2.2.2]
      have hsj : s j = 0 := by fin_cases j <;> [exact (hj rfl).elim; exact hs14.1; exact hs14.2.1; exact hs14.2.2.1; exact hs14.2.2.2]
      rcases zmod2_eq_zero_or_one p0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one p1 with rfl | rfl
      · exact (hp.elim (fun h => zero_ne_one h) (fun h => zero_ne_one h)).elim
      · have hri : wR0 i = 0 := by simpa [s] using hsi
        have hrj : wR0 j = 0 := by simpa [s] using hsj
        simp [wedgeMat, hri, hrj] at hij
      · have hli' : wL0 i = 0 := by simpa [s] using hsi
        have hlj' : wL0 j = 0 := by simpa [s] using hsj
        simp [wedgeMat, hli', hlj'] at hij
      · have hli' : wL0 i = wR0 i := by
          have h : wL0 i + wR0 i = 0 := by simpa [s] using hsi
          calc wL0 i = (wL0 i + wR0 i) + wR0 i := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = wR0 i := by rw [h, zero_add]
        have hlj' : wL0 j = wR0 j := by
          have h : wL0 j + wR0 j = 0 := by simpa [s] using hsj
          calc wL0 j = (wL0 j + wR0 j) + wR0 j := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = wR0 j := by rw [h, zero_add]
        simp only [wedgeMat, Matrix.of_apply, hli', hlj'] at hij
        rw [mul_comm (wR0 j), zmod2_add_self] at hij; exact zero_ne_one hij
    -- Helper for `F₀ = g1 * (ã + c̃ • g0) + m_AB * g0 + Q_base`!
    -- Unified refutation of `F₀ = g1 * (ã + c̃ • g0) + m_AB * g0 + Q_base` when `c̃ = 1`, AND `F₀ = (y 0 + c_a) * (g1 + d' • g0) + Q_quad` when `c̃ = 0`!
    have hkill_c0_e0 : ∀ (ca d' : ZMod 2) (Qq : BFun 5), IsQuad Qq →
        F₀ = (fun y => (y 0 + ca) * (P5.gateFun 1 y + d' * P5.gateFun 0 y) + Qq y) → False := by
      intro ca d' Qq hQqq hEq
      -- Since `F₀` is cubic, `(y 0 + ca) * m1 * L0 * R0` is cubic, so `e_0 ∈ span {wm1, wL0, wR0}`!
      have h4cub : IsCubic (fun y : Vec 5 => (ca + (Pi.single 0 1 : Vec 5) ⬝ᵥ y) * (cm1 + wm1 ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) := by
        have heq : (fun y : Vec 5 => (ca + (Pi.single 0 1 : Vec 5) ⬝ᵥ y) * (cm1 + wm1 ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) =
            F₀ + Qq + (fun y => y 0 + ca) * (l1 * r1 + d' • P5.gateFun 0) := by
          rw [hEq, hg1_exp, P5.gateFun_eq_mul 0]; ext y
          simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, single_dotProduct, one_mul, hwm1, hwL0, hwR0]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc (ca + y 0) * (cm1 + wm1 ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)
              = (y 0 + ca) * ((cm1 + wm1 ⬝ᵥ y) * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) + l1 y * r1 y +
                  d' * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y))) + Qq y + Qq y +
                (y 0 + ca) * (l1 y * r1 y + d' * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y))) +
                2 * (Qq y + (y 0 + ca) * (l1 y * r1 y + d' * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)))) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [heq]
        exact isCubic_add (isCubic_add hF0_cub (isCubic_of_isQuad hQqq))
          (isCubic_of_aff_mul_quad (isAffine_add (isAffine_coord 0) (isAffine_const ca))
            (isQuad_add (isAffine_mul_isQuad hl1 hr1) (isQuad_smul _ hg0q)))
      rcases four_aff_mul_isCubic_imp_dep ca cm1 cL0 cR0 (Pi.single 0 1) wm1 wL0 wR0 h4cub with ⟨c, hcne, hdep⟩
      have hc0_one : c 0 = 1 := by
        rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
        · exfalso; rw [h0, zero_smul, zero_add] at hdep
          have ⟨h1, h2, h3⟩ := hli3 (c 1) (c 2) (c 3) hdep
          exact hcne (by ext i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3])
        · exact h1
      -- Check `c 1`: if `c 1 = 0`, `wL0, wR0` are dependent mod `e_0`, contradicting `hQ1_nz4`!
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
      · have hrel_LR : c 2 • wL0 + c 3 • wR0 = Pi.single 0 1 := by
          rw [hc0_one, one_smul, hc1, zero_smul, add_zero] at hdep
          calc c 2 • wL0 + c 3 • wR0 = (Pi.single 0 1 + (c 2 • wL0 + c 3 • wR0)) + Pi.single 0 1 := by
                ext k; simp only [Pi.add_apply]; rw [add_comm (Pi.single 0 1 k), add_assoc, zmod2_add_self, add_zero]
            _ = Pi.single 0 1 := by rw [← add_assoc, hdep, zero_add]
        have hc23 : c 2 = 1 ∨ c 3 = 1 := by
          rcases zmod2_eq_zero_or_one (c 2) with h2 | h2 <;> rcases zmod2_eq_zero_or_one (c 3) with h3 | h3
          · exfalso; rw [h2, h3] at hrel_LR; simp at hrel_LR
            have := congr_fun hrel_LR 0; simp at this
          · exact Or.inr h3
          · exact Or.inl h2
          · exact Or.inl h2
        rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
        rw [← hpm_g0_Q1, hpm_g0_w] at hij
        have hsi : (c 2 • wL0 + c 3 • wR0) i = 0 := by rw [hrel_LR]; simp [Pi.single_apply, hi]
        have hsj : (c 2 • wL0 + c 3 • wR0) j = 0 := by rw [hrel_LR]; simp [Pi.single_apply, hj]
        rcases zmod2_eq_zero_or_one (c 2) with h2 | h2 <;> rcases zmod2_eq_zero_or_one (c 3) with h3 | h3
        · exact (hc23.elim (fun h => zero_ne_one (h2.symm.trans h)) (fun h => zero_ne_one (h3.symm.trans h))).elim
        · rw [h2, h3] at hsi hsj; simp at hsi hsj; simp [wedgeMat, hsi, hsj] at hij
        · rw [h2, h3] at hsi hsj; simp at hsi hsj; simp [wedgeMat, hsi, hsj] at hij
        · rw [h2, h3] at hsi hsj; simp at hsi hsj
          have hli' : wL0 i = wR0 i := by
            calc wL0 i = (wL0 i + wR0 i) + wR0 i := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = wR0 i := by rw [hsi, zero_add]
          have hlj' : wL0 j = wR0 j := by
            calc wL0 j = (wL0 j + wR0 j) + wR0 j := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = wR0 j := by rw [hsj, zero_add]
          simp only [wedgeMat, Matrix.of_apply, hli', hlj'] at hij
          rw [mul_comm (wR0 j), zmod2_add_self] at hij; exact zero_ne_one hij
      · -- `c 1 = 1`: `wm1 = e_0 + c 2 • wL0 + c 3 • wR0`!
        -- Restrict `F₀ = (y 0 + ca) * (g1 + d' • g0) + Qq` to `y 0 = ca + 1` vs `y 0 = ca`:
        -- `f2Deriv e_0 F₀` at `(0, c, f, g, h)` equals `(g1 + d' • g0)(ca + 1, c, f, g, h) + aff`,
        -- whose 4×4 `{1..4}` polar matrix is a single rank-2 wedge `(c 2 • wL0 + c 3 • wR0) ∧ ...` ≠ PT!
        have hwm1_eq : wm1 = Pi.single 0 1 + c 2 • wL0 + c 3 • wR0 := by
          rw [hc0_one, hc1, one_smul, one_smul] at hdep
          ext k; have hk := congr_fun hdep k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc wm1 k = (Pi.single 0 1 k + wm1 k + c 2 * wL0 k + c 3 * wR0 k) + (Pi.single 0 1 k + c 2 * wL0 k + c 3 * wR0 k) +
                2 * (Pi.single 0 1 k + c 2 * wL0 k + c 3 * wR0 k) := by ring
            _ = _ := by rw [hk, h2]; ring
        -- Compute `G := (g1 + d' • g0) ∘ (y ↦ (ca + 1) • e_0 + (0, y 1, y 2, y 3, y 4))`!
        let proj : Vec 5 →ₗ[ZMod 2] Vec 5 :=
          { toFun := fun y => ![0, y 1, y 2, y 3, y 4]
            map_add' := fun x y => by ext i; fin_cases i <;> simp
            map_smul' := fun r x => by ext i; fin_cases i <;> simp }
        let xbase : Vec 5 := (ca + 1) • Pi.single 0 1
        let G : BFun 5 := fun y => P5.gateFun 1 (xbase + proj y) + d' * P5.gateFun 0 (xbase + proj y)
        have hG_eq_d0 : ∀ y : Vec 5, f2Deriv (Pi.single 0 1) F₀ (ca • Pi.single 0 1 + proj y) =
            G y + f2Deriv (Pi.single 0 1) Qq (ca • Pi.single 0 1 + proj y) := fun y => by
          have hstep : ca • Pi.single 0 1 + proj y + Pi.single 0 1 = xbase + proj y := by
            ext k; fin_cases k <;> simp [xbase, proj, Pi.single_apply] <;> ring
          simp only [f2Deriv, hEq, hstep]
          have hx0 : (xbase + proj y) 0 = ca + 1 := by simp [xbase, proj, Pi.single_apply]
          have hy0 : (ca • Pi.single 0 1 + proj y) 0 = ca := by simp [proj, Pi.single_apply]
          rw [hx0, hy0]
          have hca1 : ca + 1 + ca = 1 := by rw [add_comm ca 1, add_assoc, zmod2_add_self, add_zero]
          rw [hca1, zmod2_add_self, zero_mul, zero_add, one_mul]; dsimp only [G]; ring
        -- On `xbase + proj y`, `m1` equals `const + c 2 * L0 + c 3 * R0`, so `G` has polar rank ≤ 2!
        let cG : ZMod 2 := cm1 + (ca + 1) + c 2 * cL0 + c 3 * cR0
        have hm1_on : ∀ y : Vec 5, m1 (xbase + proj y) =
            cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y) := fun y => by
          rw [hwm1, hwL0, hwR0, hwm1_eq]
          simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul]
          have hx0 : (xbase + proj y) 0 = ca + 1 := by simp [xbase, proj, Pi.single_apply]
          rw [hx0]; dsimp only [cG]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc cm1 + (ca + 1 + c 2 * wL0 ⬝ᵥ (xbase + proj y) + c 3 * wR0 ⬝ᵥ (xbase + proj y))
              = cm1 + (ca + 1) + c 2 * cL0 + c 3 * cR0 + c 2 * (cL0 + wL0 ⬝ᵥ (xbase + proj y)) +
                c 3 * (cR0 + wR0 ⬝ᵥ (xbase + proj y)) + 2 * (c 2 * cL0 + c 3 * cR0) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        have hG_quad : IsQuad G ∧ quadRank G ≤ 2 := by
          let L0p : BFun 5 := fun y => P5.gateLhs 0 (xbase + proj y)
          let R0p : BFun 5 := fun y => P5.gateRhs 0 (xbase + proj y)
          let u1p : BFun 5 := fun y => u1 (xbase + proj y)
          let m1p : BFun 5 := fun y => m1 (xbase + proj y)
          have hL0p : IsAffine L0p := isAffine_comp_affine xbase proj ⟨cL0, wL0, hwL0⟩
          have hR0p : IsAffine R0p := isAffine_comp_affine xbase proj ⟨cR0, wR0, hwR0⟩
          have hu1p : IsAffine u1p := isAffine_comp_affine xbase proj ⟨cu1, wu1, hwu1⟩
          have hm1p : IsAffine m1p := isAffine_comp_affine xbase proj ⟨cm1, wm1, hwm1⟩
          have hG_rew : G = (cG + c 2 + c 3 + d') • (L0p * R0p) + m1p * u1p := by
            ext y; dsimp only [G, L0p, R0p, u1p, m1p]
            rw [hg1_exp, hlr1_eq, P5.gateFun_eq_mul 0]; simp only [Pi.add_apply, Pi.mul_apply]
            rw [hm1_on y]
            have hsqL : P5.gateLhs 0 (xbase + proj y) * P5.gateLhs 0 (xbase + proj y) = P5.gateLhs 0 (xbase + proj y) := zmod2_mul_self _
            have hsqR : P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y) = P5.gateRhs 0 (xbase + proj y) := zmod2_mul_self _
            calc (cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y)) *
                  (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
                  (cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y)) * u1 (xbase + proj y) +
                  d' * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))
                = cG * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
                  c 2 * ((P5.gateLhs 0 (xbase + proj y) * P5.gateLhs 0 (xbase + proj y)) * P5.gateRhs 0 (xbase + proj y)) +
                  c 3 * (P5.gateLhs 0 (xbase + proj y) * (P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))) +
                  d' * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
                  (cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y)) * u1 (xbase + proj y) := by ring
              _ = _ := by rw [hsqL, hsqR]; ring
          refine ⟨by rw [hG_rew]; exact isQuad_add (isQuad_smul _ (isAffine_mul_isQuad hL0p hR0p)) (isAffine_mul_isQuad hm1p hu1p), ?_⟩
          let k : ZMod 2 := cG + c 2 + c 3 + d'
          rcases zmod2_eq_zero_or_one (c 2) with h2' | h2' <;> rcases zmod2_eq_zero_or_one (c 3) with h3' | h3'
          · have hm1c : m1p = fun _ => cG := funext fun y => by simp [m1p, hm1_on y, h2', h3']
            have hG' : G = k • (L0p * R0p) + cG • u1p := by rw [hG_rew, hm1c]; rfl
            rw [hG', quadRank_add_affine _ _ (isAffine_smul cG hu1p)]
            exact le_trans (quadRank_smul_le k _) (quadRank_aff_mul_le_two hL0p hR0p)
          · have hG' : G = R0p * (k • L0p + u1p) + cG • u1p := by
              rw [hG_rew]; ext y; simp only [m1p, hm1_on y, h2', h3', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul, k, L0p, R0p, u1p]; ring
            rw [hG', quadRank_add_affine _ _ (isAffine_smul cG hu1p)]
            exact quadRank_aff_mul_le_two hR0p (isAffine_add (isAffine_smul k hL0p) hu1p)
          · have hG' : G = L0p * (k • R0p + u1p) + cG • u1p := by
              rw [hG_rew]; ext y; simp only [m1p, hm1_on y, h2', h3', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul, k, L0p, R0p, u1p]; ring
            rw [hG', quadRank_add_affine _ _ (isAffine_smul cG hu1p)]
            exact quadRank_aff_mul_le_two hL0p (isAffine_add (isAffine_smul k hR0p) hu1p)
          · have hG' : G = (L0p + R0p) * (k • R0p + u1p) + (cG • u1p + k • R0p) := by
              rw [hG_rew]; ext y; simp only [m1p, hm1_on y, h2', h3', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, one_mul, k, L0p, R0p, u1p]
              have hsqR : P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y) = P5.gateRhs 0 (xbase + proj y) := zmod2_mul_self _
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc k * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
                    (cG + P5.gateLhs 0 (xbase + proj y) + P5.gateRhs 0 (xbase + proj y)) * u1 (xbase + proj y)
                  = (P5.gateLhs 0 (xbase + proj y) + P5.gateRhs 0 (xbase + proj y)) * (k * P5.gateRhs 0 (xbase + proj y) + u1 (xbase + proj y)) +
                    (cG * u1 (xbase + proj y) + k * (P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))) +
                    2 * (k * (P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))) := by ring
                _ = _ := by rw [hsqR, h2, zero_mul, add_zero]
            rw [hG', quadRank_add_affine _ _ (isAffine_add (isAffine_smul cG hu1p) (isAffine_smul k hR0p))]
            exact quadRank_aff_mul_le_two (isAffine_add hL0p hR0p) (isAffine_add (isAffine_smul k hR0p) hu1p)
        -- Yet on `{1..4}`, `polarMat G = PT` (pf4 = 1), contradicting `quadRank G ≤ 2`!
        have hG_PT : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → polarMat G i j = PT i j := by
          intro i j hi hj
          have hfn : (fun y : Vec 5 => f2Deriv (Pi.single 0 1) F₀ (ca • Pi.single 0 1 + proj y)) =
              G + (fun y => f2Deriv (Pi.single 0 1) Qq (ca • Pi.single 0 1 + proj y)) := funext hG_eq_d0
          have haffQ : IsAffine (fun y => f2Deriv (Pi.single 0 1) Qq (ca • Pi.single 0 1 + proj y)) :=
            isAffine_comp_affine _ proj (isQuad_f2Deriv_isAffine hQqq (Pi.single 0 1))
          have hpm := congr_fun (congr_fun (congrArg polarMat hfn) i) j
          rw [polarMat_add, (isAffine_iff_isQuad_polarMat_zero _).mp haffQ |>.2, add_zero] at hpm
          have hproj_i : proj (Pi.single i 1) = Pi.single i 1 := by
            ext k; fin_cases i <;> [exact (hi rfl).elim; all_goals (fin_cases k <;> decide)]
          have hproj_j : proj (Pi.single j 1) = Pi.single j 1 := by
            ext k; fin_cases j <;> [exact (hj rfl).elim; all_goals (fin_cases k <;> decide)]
          have hlhs : polarMat (fun y => f2Deriv (Pi.single 0 1) F₀ (ca • Pi.single 0 1 + proj y)) i j =
              polarMat (f2Deriv (Pi.single 0 1) F₀) i j := by
            have hcomp := polarMat_comp_affine (ca • Pi.single 0 1) proj (hF0_cub (Pi.single 0 1))
            rw [hcomp]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, hproj_i, hproj_j]
            rw [Finset.sum_eq_single j]
            · simp only [Pi.single_apply, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single i]
              · simp
              · intro r _ hne; simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro r _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [← hpm, hlhs, hF0_d0_pm]
        have hpf1 : pf4 (polarMat G) 1 2 3 4 = 1 := by
          simp only [pf4, hG_PT (by decide) (by decide)]; decide
        have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat G) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpf1
        have hle2 := hG_quad.2; unfold quadRank at hle2; omega
    -- Helper for the `c̃ = 1` branch: `F₀ = g1 * (ã + g0) + m_AB * g0 + Q_base`!
    have hkill_c1 : ∀ (aT mAB Qbase : BFun 5), IsAffine aT → IsAffine mAB → IsQuad Qbase →
        F₀ = P5.gateFun 1 * (aT + P5.gateFun 0) + mAB * P5.gateFun 0 + Qbase → False := by
      intro aT mAB Qbase haT hmAB hQbase hEq
      -- Expand `g1 * (aT + g0) = m1 * (aT + u1 + 1) * g0 + m1 * u1 * aT`!
      have hprod : P5.gateFun 1 * (aT + P5.gateFun 0) =
          m1 * (aT + u1 + fun _ => 1) * P5.gateFun 0 + m1 * u1 * aT := by
        rw [hg1_fac]; ext y; simp only [Pi.mul_apply, Pi.add_apply]
        have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
        calc m1 y * (P5.gateFun 0 y + u1 y) * (aT y + P5.gateFun 0 y)
            = m1 y * (aT y + u1 y) * P5.gateFun 0 y + m1 y * (P5.gateFun 0 y * P5.gateFun 0 y) + m1 y * u1 y * aT y := by ring
          _ = _ := by rw [hsq]; ring
      rcases haT with ⟨caT, waT, hwaT⟩
      let wB : Vec 5 := waT + wu1
      let cB : ZMod 2 := caT + cu1 + 1
      have h4cub : IsCubic (fun y : Vec 5 => (cm1 + wm1 ⬝ᵥ y) * (cB + wB ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) := by
        have heq : (fun y : Vec 5 => (cm1 + wm1 ⬝ᵥ y) * (cB + wB ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) =
            F₀ + m1 * u1 * aT + mAB * P5.gateFun 0 + Qbase := by
          rw [hEq, hprod, P5.gateFun_eq_mul 0]; ext y
          simp only [Pi.add_apply, Pi.mul_apply, hwm1, hwaT, hwu1, hwL0, hwR0, wB, cB, add_dotProduct]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc (cm1 + wm1 ⬝ᵥ y) * (caT + cu1 + 1 + (waT ⬝ᵥ y + wu1 ⬝ᵥ y)) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)
              = (cm1 + wm1 ⬝ᵥ y) * (caT + waT ⬝ᵥ y + (cu1 + wu1 ⬝ᵥ y) + 1) * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) +
                2 * ((cm1 + wm1 ⬝ᵥ y) * (cu1 + wu1 ⬝ᵥ y) * (caT + waT ⬝ᵥ y) + mAB y * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) + Qbase y) := by
                  rw [h2, zero_mul, add_zero]; ring
            _ = _ := by ring
        rw [heq]
        exact isCubic_add (isCubic_add (isCubic_add hF0_cub
          (isCubic_of_aff_mul_quad ⟨cm1, wm1, hwm1⟩ (isAffine_mul_isQuad ⟨cu1, wu1, hwu1⟩ ⟨caT, waT, hwaT⟩)))
          (isCubic_of_aff_mul_quad hmAB hg0q)) (isCubic_of_isQuad hQbase)
      rcases four_aff_mul_isCubic_imp_dep cm1 cB cL0 cR0 wm1 wB wL0 wR0 h4cub with ⟨c, hcne, hdep⟩
      have hc1_one : c 1 = 1 := by
        rcases zmod2_eq_zero_or_one (c 1) with h0 | h1
        · exfalso; rw [h0, zero_smul, add_zero] at hdep
          have ⟨h0', h2', h3'⟩ := hli3 (c 0) (c 2) (c 3) hdep
          exact hcne (by ext i; fin_cases i <;> [exact h0'; exact h0; exact h2'; exact h3'])
        · exact h1
      -- Hence `aT = u1 + c_0 + c 0 * m1 + c 2 * L0 + c 3 * R0`!
      let c_0 : ZMod 2 := caT + cu1 + c 0 * cm1 + c 2 * cL0 + c 3 * cR0
      have haT_eq : ∀ y : Vec 5, aT y = u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y := fun y => by
        have hdot := congrArg (fun v => v ⬝ᵥ y) hdep
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, hc1_one, one_mul, wB] at hdot
        rw [hwaT, hwu1, hwm1, hwL0, hwR0]; dsimp only [c_0]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc caT + waT ⬝ᵥ y
            = caT + waT ⬝ᵥ y + (c 0 * wm1 ⬝ᵥ y + (waT ⬝ᵥ y + wu1 ⬝ᵥ y) + c 2 * wL0 ⬝ᵥ y + c 3 * wR0 ⬝ᵥ y) +
              2 * (waT ⬝ᵥ y + cu1 + c 0 * cm1 + c 2 * cL0 + c 3 * cR0) := by rw [hdot, h2]; ring
          _ = _ := by ring
      -- Simplify `m1 * u1 * aT = m1 * u1 * (1 + c_0 + c 0 + c 2 * L0 + c 3 * R0)` AND `m1 * (aT + u1 + 1) * g0 = const * m1 * g0`!
      have hF0_simp : ∀ y : Vec 5, F₀ y =
          ((1 + c_0 + c 0 + c 2 + c 3) * m1 y + mAB y) * P5.gateFun 0 y +
          (c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) * (m1 y * u1 y) +
          ((1 + c_0 + c 0) * (m1 y * u1 y) + Qbase y) := fun y => by
        rw [hEq, hprod]; simp only [Pi.add_apply, Pi.mul_apply, haT_eq y]
        have hsqm : m1 y * m1 y = m1 y := zmod2_mul_self _
        have hsqu : u1 y * u1 y = u1 y := zmod2_mul_self _
        have hsqL : P5.gateLhs 0 y * P5.gateLhs 0 y = P5.gateLhs 0 y := zmod2_mul_self _
        have hsqR : P5.gateRhs 0 y * P5.gateRhs 0 y = P5.gateRhs 0 y := zmod2_mul_self _
        have hg0p : P5.gateFun 0 y = P5.gateLhs 0 y * P5.gateRhs 0 y := congr_fun (P5.gateFun_eq_mul 0) y
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        have hp1 : m1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y + u1 y + 1) * P5.gateFun 0 y =
            (1 + c_0 + c 0 + c 2 + c 3) * m1 y * P5.gateFun 0 y := by
          rw [hg0p]
          calc m1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y + u1 y + 1) *
                (P5.gateLhs 0 y * P5.gateRhs 0 y)
              = (1 + c_0) * m1 y * (P5.gateLhs 0 y * P5.gateRhs 0 y) +
                c 0 * (m1 y * m1 y) * (P5.gateLhs 0 y * P5.gateRhs 0 y) +
                c 2 * m1 y * ((P5.gateLhs 0 y * P5.gateLhs 0 y) * P5.gateRhs 0 y) +
                c 3 * m1 y * (P5.gateLhs 0 y * (P5.gateRhs 0 y * P5.gateRhs 0 y)) +
                2 * (m1 y * u1 y * (P5.gateLhs 0 y * P5.gateRhs 0 y)) := by ring
            _ = _ := by rw [hsqm, hsqL, hsqR, h2, zero_mul, add_zero]; ring
        have hp2 : m1 y * u1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) =
            (c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) * (m1 y * u1 y) + (1 + c_0 + c 0) * (m1 y * u1 y) := by
          calc m1 y * u1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y)
              = m1 y * (u1 y * u1 y) + c_0 * (m1 y * u1 y) + c 0 * ((m1 y * m1 y) * u1 y) +
                (c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) * (m1 y * u1 y) := by ring
            _ = _ := by rw [hsqm, hsqu]; ring
        rw [hp1, hp2]; ring
      -- Split on `(c 2, c 3)`:
      rcases zmod2_eq_zero_or_one (c 2) with hc2 | hc2 <;> rcases zmod2_eq_zero_or_one (c 3) with hc3 | hc3
      · apply hF0_not_m_rk2 ((1 + c_0 + c 0) • m1 + mAB) (P5.gateFun 0) ((1 + c_0 + c 0) • (m1 * u1) + Qbase)
          (isAffine_add (isAffine_smul _ ⟨cm1, wm1, hwm1⟩) hmAB) hg0q hg0rk
          (isQuad_add (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩)) hQbase)
        ext y; rw [hF0_simp y, hc2, hc3]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
      · -- `c 2 = 0, c 3 = 1`: on `{R0 y = 0}` (`wR0 ⬝ᵥ y + cR0 = 0`), `F₀` is quadratic!
        refine hkill_s_in_g0 0 1 cR0 (Or.inr rfl) ⟨(1 + c_0 + c 0) • (m1 * u1) + Qbase,
          isQuad_add (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩)) hQbase, fun y hy => ?_⟩
        have hR0z : P5.gateRhs 0 y = 0 := by rw [hwR0]; simpa [add_comm] using hy
        have hg0z : P5.gateFun 0 y = 0 := by rw [P5.gateFun_eq_mul 0]; simp [hR0z]
        rw [hF0_simp y, hc2, hc3, hR0z, hg0z]; simp
      · -- `c 2 = 1, c 3 = 0`: on `{L0 y = 0}` (`wL0 ⬝ᵥ y + cL0 = 0`), `F₀` is quadratic!
        refine hkill_s_in_g0 1 0 cL0 (Or.inl rfl) ⟨(1 + c_0 + c 0) • (m1 * u1) + Qbase,
          isQuad_add (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩)) hQbase, fun y hy => ?_⟩
        have hL0z : P5.gateLhs 0 y = 0 := by rw [hwL0]; simpa [add_comm] using hy
        have hg0z : P5.gateFun 0 y = 0 := by rw [P5.gateFun_eq_mul 0]; simp [hL0z]
        rw [hF0_simp y, hc2, hc3, hL0z, hg0z]; simp
      · -- `c 2 = 1, c 3 = 1`: on `{L0 y + R0 y = 0}` (`(wL0+wR0)·y + (cL0+cR0) = 0`), `g0 = L0` (affine) & `L0+R0 = 0`!
        refine hkill_s_in_g0 1 1 (cL0 + cR0) (Or.inl rfl)
          ⟨((1 + c_0 + c 0) • m1 + mAB) * P5.gateLhs 0 + (1 + c_0 + c 0) • (m1 * u1) + Qbase,
           isQuad_add (isQuad_add (isAffine_mul_isQuad (isAffine_add (isAffine_smul _ ⟨cm1, wm1, hwm1⟩) hmAB) ⟨cL0, wL0, hwL0⟩)
             (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩))) hQbase, fun y hy => ?_⟩
        have hLRz : P5.gateLhs 0 y + P5.gateRhs 0 y = 0 := by
          rw [hwL0, hwR0]; simp only [one_smul, add_dotProduct] at hy
          calc cL0 + wL0 ⬝ᵥ y + (cR0 + wR0 ⬝ᵥ y) = wL0 ⬝ᵥ y + wR0 ⬝ᵥ y + (cL0 + cR0) := by ring
            _ = 0 := hy
        have hReqL : P5.gateRhs 0 y = P5.gateLhs 0 y := by
          calc P5.gateRhs 0 y = P5.gateLhs 0 y + (P5.gateLhs 0 y + P5.gateRhs 0 y) := by
                rw [← add_assoc, zmod2_add_self, zero_add]
            _ = P5.gateLhs 0 y := by rw [hLRz, add_zero]
        have hg0L : P5.gateFun 0 y = P5.gateLhs 0 y := by
          rw [P5.gateFun_eq_mul 0]; simp [hReqL, zmod2_mul_self]
        rw [hF0_simp y, hc2, hc3, one_mul, one_mul, hLRz, zero_mul, add_zero, hg0L]
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (1 + c_0 + c 0 + 1 + 1) = (1 + c_0 + c 0) + 2 := by ring
          _ = 1 + c_0 + c 0 := by rw [h2, add_zero]
        all_goals rfl
    -- Helper for the `c̃ = 0` branch: `F₀ = g1 * ã + (d' • ã) * g0 + Q_base`!
    have hkill_c0 : ∀ (aT : BFun 5) (d' : ZMod 2) (Qbase : BFun 5), IsAffine aT → IsQuad Qbase →
        F₀ = P5.gateFun 1 * aT + (d' • aT) * P5.gateFun 0 + Qbase → False := by
      intro aT d' Qbase ⟨ca, ua, hua⟩ hQbase hEq
      by_cases hout : ua 1 = 1 ∨ ua 2 = 1 ∨ ua 3 = 1 ∨ ua 4 = 1
      · exact hF0_not_quad_hp ua ca hout ⟨Qbase, hQbase, fun y hy => by
          have ha0 : aT y = 0 := by rw [hua, add_comm]; exact hy
          rw [hEq]; simp [ha0]⟩
      · push Not at hout
        have hu14 : ua 1 = 0 ∧ ua 2 = 0 ∧ ua 3 = 0 ∧ ua 4 = 0 :=
          ⟨(zmod2_eq_zero_or_one _).resolve_right hout.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.1,
           (zmod2_eq_zero_or_one _).resolve_right hout.2.2.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.2.2⟩
        rcases zmod2_eq_zero_or_one (ua 0) with hu0 | hu0
        · have ha_c : aT = fun _ => ca := funext fun y => by
            rw [hua]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2]
          apply hF0_not_m_rk2 (ca • m1) (P5.gateFun 0) ((d' * ca) • P5.gateFun 0 + ca • (l1 * r1) + Qbase)
            (isAffine_smul ca ⟨cm1, wm1, hwm1⟩) hg0q hg0rk
            (isQuad_add (isQuad_add (isQuad_smul _ hg0q) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1))) hQbase)
          rw [hEq, ha_c, hg1_exp]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
        · have ha_e0 : ∀ y, aT y = y 0 + ca := fun y => by
            rw [hua]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2, add_comm]
          exact hkill_c0_e0 ca d' Qbase hQbase (by
            rw [hEq]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ha_e0 y]; ring)
    -- Dispatch all 4 `(α, β)` cases of `g2 = (aA + cA • g0 + α • g1) * (aB + cB • g0 + β • g1)`!
    have hF0_g2 : F₀ = P5.gateFun 2 + fC 1 • P5.gateFun 1 + (aF + fC 0 • P5.gateFun 0) := by
      rw [hFeq, Fin.sum_univ_three, hf2, one_smul]; abel
    have hQbase0 : IsQuad (aF + fC 0 • P5.gateFun 0) := isQuad_add (isQuad_of_isAffine haF) (isQuad_smul _ hg0q)
    rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
    · -- (0, 0): `g2 = (aA + cA • g0) * (aB + cB • g0)` -> killed by `hF0_not_m_rk2`!
      apply hF0_not_m_rk2 (cA • aB + cB • aA + (fun _ => cA * cB) + fC 1 • m1) (P5.gateFun 0)
        (aA * aB + fC 1 • (l1 * r1) + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add (isAffine_add (isAffine_add (isAffine_smul _ haB) (isAffine_smul _ haA)) (isAffine_const _))
          (isAffine_smul _ ⟨cm1, wm1, hwm1⟩)) hg0q hg0rk
        (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1))) hQbase0)
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2, hg1_exp]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
      have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
      calc (aA y + cA * P5.gateFun 0 y) * (aB y + cB * P5.gateFun 0 y) +
            fC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y) + (aF y + fC 0 * P5.gateFun 0 y)
          = (cA * aB y + cB * aA y + fC 1 * m1 y) * P5.gateFun 0 y + (cA * cB) * (P5.gateFun 0 y * P5.gateFun 0 y) +
            (aA y * aB y + fC 1 * (l1 y * r1 y) + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
        _ = _ := by rw [hsq]; ring
    · -- (0, 1): `g2 = A * (g1 + B) = g1 * A + A * B`!
      rcases zmod2_eq_zero_or_one cA with rfl | rfl
      · refine hkill_c0 (aA + fun _ => fC 1) cB
          (aA * aB + (cB * fC 1) • P5.gateFun 0 + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add haA (isAffine_const _))
          (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ hg0q)) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc aA y * (aB y + cB * P5.gateFun 0 y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = P5.gateFun 1 y * (aA y + fC 1) + cB * (aA y + fC 1) * P5.gateFun 0 y +
              (aA y * aB y + cB * fC 1 * P5.gateFun 0 y + (aF y + fC 0 * P5.gateFun 0 y)) +
              2 * (cB * fC 1 * P5.gateFun 0 y) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      · refine hkill_c1 (aA + fun _ => fC 1) (aB + cB • aA + fun _ => cB) (aA * aB + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add haA (isAffine_const _))
          (isAffine_add (isAffine_add haB (isAffine_smul _ haA)) (isAffine_const _))
          (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
        calc (aA y + P5.gateFun 0 y) * (aB y + cB * P5.gateFun 0 y + P5.gateFun 1 y) +
              fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = P5.gateFun 1 y * (aA y + fC 1 + P5.gateFun 0 y) + (aB y + cB * aA y) * P5.gateFun 0 y +
              cB * (P5.gateFun 0 y * P5.gateFun 0 y) + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
          _ = _ := by rw [hsq]; ring
    · -- (1, 0): `g2 = (g1 + A) * B = g1 * B + A * B`!
      rcases zmod2_eq_zero_or_one cB with rfl | rfl
      · refine hkill_c0 (aB + fun _ => fC 1) cA
          (aA * aB + (cA * fC 1) • P5.gateFun 0 + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add haB (isAffine_const _))
          (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ hg0q)) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (aA y + cA * P5.gateFun 0 y + P5.gateFun 1 y) * aB y + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = P5.gateFun 1 y * (aB y + fC 1) + cA * (aB y + fC 1) * P5.gateFun 0 y +
              (aA y * aB y + cA * fC 1 * P5.gateFun 0 y + (aF y + fC 0 * P5.gateFun 0 y)) +
              2 * (cA * fC 1 * P5.gateFun 0 y) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      · refine hkill_c1 (aB + fun _ => fC 1) (aA + cA • aB + fun _ => cA) (aA * aB + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add haB (isAffine_const _))
          (isAffine_add (isAffine_add haA (isAffine_smul _ haB)) (isAffine_const _))
          (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
        calc (aA y + cA * P5.gateFun 0 y + P5.gateFun 1 y) * (aB y + P5.gateFun 0 y) +
              fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = P5.gateFun 1 y * (aB y + fC 1 + P5.gateFun 0 y) + (aA y + cA * aB y) * P5.gateFun 0 y +
              cA * (P5.gateFun 0 y * P5.gateFun 0 y) + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
          _ = _ := by rw [hsq]; ring
    · -- (1, 1): `g2 = (g1 + A) * (g1 + B) = g1 * (A + B + 1) + A * B`!
      rcases zmod2_eq_zero_or_one cA with rfl | rfl <;> rcases zmod2_eq_zero_or_one cB with rfl | rfl
      · refine hkill_c0 (aA + aB + fun _ => 1 + fC 1) 0 (aA * aB + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add (isAffine_add haA haB) (isAffine_const _)) (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have hsq : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
        calc (aA y + P5.gateFun 1 y) * (aB y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = P5.gateFun 1 y * P5.gateFun 1 y + P5.gateFun 1 y * (aA y + aB y + fC 1) +
              (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
          _ = _ := by rw [hsq]; ring
      · refine hkill_c1 (aA + aB + fun _ => 1 + fC 1) aA (aA * aB + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add (isAffine_add haA haB) (isAffine_const _)) haA (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have hsq : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
        calc (aA y + P5.gateFun 1 y) * (aB y + P5.gateFun 0 y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = P5.gateFun 1 y * P5.gateFun 1 y + P5.gateFun 1 y * (aA y + aB y + fC 1 + P5.gateFun 0 y) +
              aA y * P5.gateFun 0 y + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
          _ = _ := by rw [hsq]; ring
      · refine hkill_c1 (aA + aB + fun _ => 1 + fC 1) aB (aA * aB + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add (isAffine_add haA haB) (isAffine_const _)) haB (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
        have hsq : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
        calc (aA y + P5.gateFun 0 y + P5.gateFun 1 y) * (aB y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = P5.gateFun 1 y * P5.gateFun 1 y + P5.gateFun 1 y * (aA y + aB y + fC 1 + P5.gateFun 0 y) +
              aB y * P5.gateFun 0 y + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
          _ = _ := by rw [hsq]; ring
      · refine hkill_c0 (aA + aB + fun _ => 1 + fC 1) 1
          (aA * aB + fC 1 • P5.gateFun 0 + (aF + fC 0 • P5.gateFun 0))
          (isAffine_add (isAffine_add haA haB) (isAffine_const _))
          (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ hg0q)) hQbase0) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, one_mul]
        have hsq0 : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
        have hsq1 : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (aA y + P5.gateFun 0 y + P5.gateFun 1 y) * (aB y + P5.gateFun 0 y + P5.gateFun 1 y) +
              fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
            = (P5.gateFun 1 y * P5.gateFun 1 y) + P5.gateFun 1 y * (aA y + aB y + fC 1) +
              (P5.gateFun 0 y * P5.gateFun 0 y) + (aA y + aB y) * P5.gateFun 0 y +
              (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) + 2 * (P5.gateFun 0 y * P5.gateFun 1 y + fC 1 * P5.gateFun 0 y) := by ring
          _ = _ := by rw [hsq0, hsq1, h2, zero_mul, add_zero]; ring

/-- Complete refutation of Case B-rk2 (`Micro-corner #1`) on `det3_rk2_a1`! -/
private lemma rk2_caseB_rk2_kill (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8)
    (hh1ne : h₁ ≠ 0) (hh2ne : h₂ ≠ 0) (hh12ne : h₁ ≠ h₂)
    (hinv : ∀ t : Fin 3, Invariant (P3.gateFun t) h₁ ∧ Invariant (P3.gateFun t) h₂)
    (hrk1 : quadRank (f2Deriv h₁ det3_rk2_a1) ≤ 2)
    (R₄' L₄' L₃ R₃ Q₀ : BFun 8) (α₃ : ZMod 2)
    (hR4 : R₄' ∈ wireSpan P3 3) (hL4 : L₄' ∈ wireSpan P3 3)
    (hL3 : L₃ ∈ wireSpan P3 3) (hR3 : R₃ ∈ wireSpan P3 3) (hQ0 : Q₀ ∈ wireSpan P3 3)
    (hR1 : f2Deriv h₁ R₄' = 0) (hR2 : f2Deriv h₂ R₄' = fun _ => 1)
    (hfeq : det3_rk2_a1 = (R₄' + fun _ => α₃) * (L₃ * R₃) + L₄' * R₄' + Q₀) : False := by
  -- 1. Pin `h₁ = fin256ToVec 128` (`e_7`)!
  have hh1_128 : h₁ = fin256ToVec 128 := by
    by_contra hne
    have h4 := rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne hne; omega
  subst hh1_128
  -- 2. Compute `f2Deriv (fin256ToVec 128) det3_rk2_a1 = x 1 * x 3` and extract `M₃, W, ℓ`!
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hL4 with ⟨cL4, hcL4⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hL3 with ⟨cL3, hcL3⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hR3 with ⟨cR3, hcR3⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hQ0 with ⟨cQ0, hcQ0⟩
  let M₃ : BFun 8 := cL3 • R₃ + cR3 • L₃ + fun _ => cL3 * cR3
  have hM3_mem : M₃ ∈ wireSpan P3 3 :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hR3) (Submodule.smul_mem _ _ hL3))
      (Submodule.mem_sup_left (isAffine_const _))
  have hbd_eq : ∀ x : Vec 8, x 1 * x 3 = (R₄' x + α₃) * M₃ x + cL4 * R₄' x + cQ0 := fun x => by
    rw [← rk2_128_deriv_eq x, hfeq]; simp only [f2Deriv, Pi.add_apply, Pi.mul_apply]
    have hR1x : R₄' (x + fin256ToVec 128) = R₄' x := by
      have h := congr_fun hR1 x; simp only [f2Deriv, Pi.zero_apply] at h
      calc R₄' (x + fin256ToVec 128) = (R₄' (x + fin256ToVec 128) + R₄' x) + R₄' x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = R₄' x := by rw [h, zero_add]
    have hL4x : L₄' (x + fin256ToVec 128) = L₄' x + cL4 := by
      have h := congr_fun hcL4 x; simp only [f2Deriv] at h
      calc L₄' (x + fin256ToVec 128) = (L₄' (x + fin256ToVec 128) + L₄' x) + L₄' x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = L₄' x + cL4 := by rw [h, add_comm]
    have hL3x : L₃ (x + fin256ToVec 128) = L₃ x + cL3 := by
      have h := congr_fun hcL3 x; simp only [f2Deriv] at h
      calc L₃ (x + fin256ToVec 128) = (L₃ (x + fin256ToVec 128) + L₃ x) + L₃ x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = L₃ x + cL3 := by rw [h, add_comm]
    have hR3x : R₃ (x + fin256ToVec 128) = R₃ x + cR3 := by
      have h := congr_fun hcR3 x; simp only [f2Deriv] at h
      calc R₃ (x + fin256ToVec 128) = (R₃ (x + fin256ToVec 128) + R₃ x) + R₃ x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = R₃ x + cR3 := by rw [h, add_comm]
    have hQ0x : Q₀ (x + fin256ToVec 128) = Q₀ x + cQ0 := by
      have h := congr_fun hcQ0 x; simp only [f2Deriv] at h
      calc Q₀ (x + fin256ToVec 128) = (Q₀ (x + fin256ToVec 128) + Q₀ x) + Q₀ x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = Q₀ x + cQ0 := by rw [h, add_comm]
    rw [hR1x, hL4x, hL3x, hR3x, hQ0x]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    dsimp only [M₃]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (R₄' x + α₃) * ((L₃ x + cL3) * (R₃ x + cR3)) + (L₄' x + cL4) * R₄' x + (Q₀ x + cQ0) +
          ((R₄' x + α₃) * (L₃ x * R₃ x) + L₄' x * R₄' x + Q₀ x)
        = (R₄' x + α₃) * (cL3 * R₃ x + cR3 * L₃ x + cL3 * cR3) + cL4 * R₄' x + cQ0 +
          2 * ((R₄' x + α₃) * (L₃ x * R₃ x) + L₄' x * R₄' x + Q₀ x) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).2) hM3_mem with ⟨cM3, hcM3⟩
  let ℓ : BFun 8 := fun x => h₂ 3 * x 1 + h₂ 1 * x 3 + h₂ 1 * h₂ 3
  have hM3_eq : ∀ x : Vec 8, M₃ x = ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4 := fun x => by
    have h0 := hbd_eq x; have h1 := hbd_eq (x + h₂)
    have hR2x : R₄' (x + h₂) = R₄' x + 1 := by
      have h := congr_fun hR2 x; simp only [f2Deriv] at h
      calc R₄' (x + h₂) = (R₄' (x + h₂) + R₄' x) + R₄' x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = R₄' x + 1 := by rw [h, add_comm]
    have hM3x : M₃ (x + h₂) = M₃ x + cM3 := by
      have h := congr_fun hcM3 x; simp only [f2Deriv] at h
      calc M₃ (x + h₂) = (M₃ (x + h₂) + M₃ x) + M₃ x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = M₃ x + cM3 := by rw [h, add_comm]
    rw [hR2x, hM3x] at h1
    have hadd : (x + h₂) 1 * (x + h₂) 3 + x 1 * x 3 = ℓ x := by
      simp only [Pi.add_apply, ℓ]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (x 1 + h₂ 1) * (x 3 + h₂ 3) + x 1 * x 3 = h₂ 3 * x 1 + h₂ 1 * x 3 + h₂ 1 * h₂ 3 + 2 * (x 1 * x 3) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    have hrhs : ((R₄' x + 1 + α₃) * (M₃ x + cM3) + cL4 * (R₄' x + 1) + cQ0) +
        ((R₄' x + α₃) * M₃ x + cL4 * R₄' x + cQ0) = M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4 := by
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc _ = M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4 + 2 * ((R₄' x + α₃) * M₃ x + cL4 * R₄' x + cQ0) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    have hcomb : ℓ x = M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4 := by rw [← hadd, h1, h0, hrhs]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc M₃ x = (M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4) + cM3 * (R₄' x + α₃ + 1) + cL4 +
          2 * (cM3 * (R₄' x + α₃ + 1) + cL4) := by ring
      _ = ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4 := by rw [← hcomb, h2, zero_mul, add_zero]
  have hbd_ell : ∀ x : Vec 8, x 1 * x 3 = (R₄' x + α₃) * ℓ x + (α₃ * cL4 + cQ0) := fun x => by
    rw [hbd_eq x, hM3_eq x]
    have hzero : (R₄' x + α₃) * (R₄' x + α₃ + 1) = 0 := by
      calc (R₄' x + α₃) * (R₄' x + α₃ + 1) = (R₄' x + α₃) * (R₄' x + α₃) + (R₄' x + α₃) := by ring
        _ = 0 := by rw [zmod2_mul_self, zmod2_add_self]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc (R₄' x + α₃) * (ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4) + cL4 * R₄' x + cQ0
        = (R₄' x + α₃) * ℓ x + cM3 * ((R₄' x + α₃) * (R₄' x + α₃ + 1)) + (α₃ * cL4 + cQ0) + 2 * (cL4 * R₄' x) := by ring
      _ = (R₄' x + α₃) * ℓ x + (α₃ * cL4 + cQ0) := by rw [hzero, mul_zero, add_zero, h2, zero_mul, add_zero]
  -- Factor `L₃ * R₃ = W * M₃` with `W ∈ wireSpan P3 3`!
  have hc3_ne : cL3 ≠ 0 ∨ cR3 ≠ 0 := by
    by_contra h0; push Not at h0
    have hM0 : ∀ x, M₃ x = 0 := fun x => by simp [M₃, h0.1, h0.2]
    have h1 := hbd_eq 0; have h2 := hbd_eq (Pi.single 1 1 + Pi.single 3 1)
    have hℓ0 : ∀ x, ℓ x = cL4 := fun x => by
      have h := hM3_eq x; rw [hM0 x] at h
      have hM0' : cM3 = 0 := by have := congr_fun hcM3 0; simp [f2Deriv, hM0] at this; exact this.symm
      rw [hM0', zero_mul, add_zero] at h
      calc ℓ x = (ℓ x + cL4) + cL4 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = cL4 := by rw [← h, zero_add]
    have hℓa := hℓ0 0; have hℓb := hℓ0 (Pi.single 1 1); have hℓd := hℓ0 (Pi.single 3 1)
    have hh3 : h₂ 3 = 0 := by
      have : ℓ (Pi.single 1 1) + ℓ 0 = 0 := by rw [hℓb, hℓa, zmod2_add_self]
      simpa [ℓ, Pi.single_apply, add_assoc, zmod2_add_self] using this
    have hh1 : h₂ 1 = 0 := by
      have : ℓ (Pi.single 3 1) + ℓ 0 = 0 := by rw [hℓd, hℓa, zmod2_add_self]
      simpa [ℓ, Pi.single_apply, add_assoc, zmod2_add_self] using this
    have hc_eq : (0 : ZMod 2) = 1 := by
      have e0 := hbd_ell 0; have e1 := hbd_ell (Pi.single 1 1 + Pi.single 3 1)
      have hl0 : ℓ 0 = 0 := by simp [ℓ, hh1, hh3]
      have hl1 : ℓ (Pi.single 1 1 + Pi.single 3 1) = 0 := by simp [ℓ, hh1, hh3]
      rw [hl0] at e0; rw [hl1] at e1
      simp only [Pi.zero_apply, zero_mul, zero_add, mul_zero] at e0
      simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, show (1 : Fin 8) ≠ 3 by decide,
        show (3 : Fin 8) ≠ 1 by decide, add_zero, zero_add, one_mul, mul_zero] at e1
      exact e0.trans e1.symm
    exact zero_ne_one hc_eq
  have hex_W : ∃ W : BFun 8, W ∈ wireSpan P3 3 ∧ L₃ * R₃ = W * M₃ := by
    rcases zmod2_eq_zero_or_one cL3 with rfl | rfl <;> rcases zmod2_eq_zero_or_one cR3 with rfl | rfl
    · exact (hc3_ne.elim (fun h => h rfl) (fun h => h rfl)).elim
    · exact ⟨R₃, hR3, by ext x; simp [M₃, mul_comm]⟩
    · exact ⟨L₃, hL3, by ext x; simp [M₃]⟩
    · refine ⟨L₃, hL3, ?_⟩; ext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, M₃]
      have hsq : L₃ x * L₃ x = L₃ x := zmod2_mul_self _
      calc L₃ x * R₃ x = L₃ x * (R₃ x + L₃ x + 1) + (L₃ x * L₃ x + L₃ x) := by ring
        _ = _ := by rw [hsq, zmod2_add_self, add_zero]
  rcases hex_W with ⟨W, hW_mem, hLR3_eq⟩
  have hfeq_W : ∀ x : Vec 8, det3_rk2_a1 x = (R₄' x + α₃) * W x * (ℓ x + cL4) + L₄' x * R₄' x + Q₀ x := fun x => by
    rw [hfeq]; simp only [Pi.add_apply, Pi.mul_apply, hLR3_eq, hM3_eq x]
    have hzero : (R₄' x + α₃) * (R₄' x + α₃ + 1) = 0 := by
      calc (R₄' x + α₃) * (R₄' x + α₃ + 1) = (R₄' x + α₃) * (R₄' x + α₃) + (R₄' x + α₃) := by ring
        _ = 0 := by rw [zmod2_mul_self, zmod2_add_self]
    calc (R₄' x + α₃) * (W x * (ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4)) + L₄' x * R₄' x + Q₀ x
        = (R₄' x + α₃) * W x * (ℓ x + cL4) + cM3 * W x * ((R₄' x + α₃) * (R₄' x + α₃ + 1)) + L₄' x * R₄' x + Q₀ x := by ring
      _ = _ := by rw [hzero, mul_zero, add_zero]
  -- 3. Helper: kill once `h₂` satisfies `h₂ 3 = 1` (either `mode = false` for `h₂ 1 = 0`, or `mode = true` for `h₂ 1 = 1`)!
  have hkill_h2_d1 : ∀ (P3' : MCProgram 8 3) (h₂' : Vec 8) (R₄'' L₄'' W' Q₀' : BFun 8) (α₃' cL4' cC : ZMod 2),
      h₂' 3 = 1 →
      (∀ t : Fin 3, Invariant (P3'.gateFun t) (fin256ToVec 128) ∧ Invariant (P3'.gateFun t) h₂') →
      R₄'' ∈ wireSpan P3' 3 → L₄'' ∈ wireSpan P3' 3 → W' ∈ wireSpan P3' 3 → Q₀' ∈ wireSpan P3' 3 →
      (∀ x, x 1 * x 3 = (R₄'' x + α₃') * (x 1 + h₂' 1 * x 3 + h₂' 1) + cC) →
      (∀ x, det3_rk2_a1 x = (R₄'' x + α₃') * W' x * (x 1 + h₂' 1 * x 3 + h₂' 1 + cL4') + L₄'' x * R₄'' x + Q₀' x) →
      False := by
    intro P3' h₂' R₄'' L₄'' W' Q₀' α₃' cL4' cC hd1 hinv' _ hL4' hW' hQ0' hbd' hfeq'
    let mode : Bool := if h₂' 1 = 0 then false else true
    have hmode_eq : boolToZ2 mode = h₂' 1 := by rcases zmod2_eq_zero_or_one (h₂' 1) with h | h <;> simp [mode, h, boolToZ2]
    -- Show `cC = 0`!
    have hcC0 : cC = 0 := by
      cases mode
      · have h := hbd' 0; simp only [Pi.zero_apply, zero_mul, mul_zero, add_zero, zero_add] at h
        have hb0 : h₂' 1 = 0 := by simpa [boolToZ2] using hmode_eq.symm
        rw [hb0, zero_mul, add_zero, mul_zero, zero_add] at h; exact h.symm
      · have h := hbd' (Pi.single 1 1)
        have hb1 : h₂' 1 = 1 := by simpa [boolToZ2] using hmode_eq.symm
        simp only [Pi.single_apply, ↓reduceIte, show (3 : Fin 8) ≠ 1 by decide, hb1, mul_zero, add_zero,
          zmod2_add_self, zero_add] at h
        exact h.symm
    -- Replace `h₂'` by `h₂''` with `h₂'' 7 = 0` (`i`-bit = 0) while preserving `Invariant`!
    let h₂'' : Vec 8 := if h₂' 7 = 0 then h₂' else h₂' + fin256ToVec 128
    have hh2''_inv : ∀ t : Fin 3, Invariant (P3'.gateFun t) h₂'' := fun t x => by
      dsimp only [h₂'']; split_ifs
      · exact (hinv' t).2 x
      · rw [← add_assoc, (hinv' t).2, (hinv' t).1]
    have hh2''_bits : h₂'' 1 = h₂' 1 ∧ h₂'' 3 = 1 ∧ h₂'' 7 = 0 := by
      have he128 : fin256ToVec 128 1 = 0 ∧ fin256ToVec 128 3 = 0 ∧ fin256ToVec 128 7 = 1 := by decide
      dsimp only [h₂'']; split_ifs with h7
      · exact ⟨rfl, hd1, h7⟩
      · have h7' : h₂' 7 = 1 := (zmod2_eq_zero_or_one _).resolve_left h7
        refine ⟨by simp [he128.1], by simp [hd1, he128.2.1], by simp [h7', he128.2.2, zmod2_add_self]⟩
    -- Define 6-var affine embedding `emb6(a, c, f, g, h, d) = x6 + A6 z` (`b = 1` if `mode = false`, `b = d` if `mode = true`, `i = 0`)!
    let x6 : Vec 8 := if mode then 0 else Pi.single 1 1
    let A6 : Vec 6 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun z => ![z 0, if mode then z 5 else 0, z 1, z 5, z 2, z 3, z 4, 0]
        map_add' := fun x y => by cases mode <;> (ext i; fin_cases i <;> simp)
        map_smul' := fun r x => by cases mode <;> (ext i; fin_cases i <;> simp) }
    let h₆ : Vec 6 := ![h₂'' 0, h₂'' 2, h₂'' 4, h₂'' 5, h₂'' 6, 1]
    have hA6_h6 : A6 h₆ = h₂'' := by
      ext i; fin_cases i <;> simp [A6, h₆, hh2''_bits.2.1, hh2''_bits.2.2]
      rw [← hmode_eq, hh2''_bits.1]; cases mode <;> simp [boolToZ2]
    let P6 : MCProgram 6 3 := P3'.substAffine x6 A6
    have hP6_inv : ∀ t : Fin 3, Invariant (P6.gateFun t) h₆ := fun t z => by
      simp only [P6, MCProgram.gateFun, P3'.substAffine_allWires_gate, map_add, hA6_h6, ← add_assoc]
      exact hh2''_inv t (x6 + A6 z)
    let F₆ : BFun 6 := fun z => det3_rk2_a1 (x6 + A6 z)
    let L̃ : BFun 6 := fun z => (1 + cL4') * W' (x6 + A6 z) + L₄'' (x6 + A6 z)
    let Q̃ : BFun 6 := fun z => α₃' * L₄'' (x6 + A6 z) + Q₀' (x6 + A6 z)
    have hL̃_mem : L̃ ∈ wireSpan P6 3 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (P3'.substAffine_wireSpan x6 A6 hW'))
        (P3'.substAffine_wireSpan x6 A6 hL4')
    have hQ̃_mem : Q̃ ∈ wireSpan P6 3 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (P3'.substAffine_wireSpan x6 A6 hL4'))
        (P3'.substAffine_wireSpan x6 A6 hQ0')
    have hF6_eq : ∀ z : Vec 6, F₆ z = z 5 * L̃ z + Q̃ z := fun z => by
      have hℓ1 : (x6 + A6 z) 1 + h₂' 1 * (x6 + A6 z) 3 + h₂' 1 = 1 := by
        rw [← hmode_eq]; cases mode <;> simp [x6, A6, boolToZ2, add_assoc, zmod2_add_self]
      have hR4z : R₄'' (x6 + A6 z) + α₃' = z 5 := by
        have h := hbd' (x6 + A6 z); rw [hℓ1, hcC0, mul_one, add_zero] at h
        rw [← h]; cases mode <;> simp [x6, A6, zmod2_mul_self]
      have hR4z' : R₄'' (x6 + A6 z) = z 5 + α₃' := by
        calc R₄'' (x6 + A6 z) = (R₄'' (x6 + A6 z) + α₃') + α₃' := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = z 5 + α₃' := by rw [hR4z]
      dsimp only [F₆, L̃, Q̃]; rw [hfeq' (x6 + A6 z), hℓ1, hR4z, hR4z']; ring
    -- Therefore `f2Deriv h₆ F₆ ∈ wireSpan P6 3`!
    rcases invariant_wireSpan_deriv_const (fun t _ => hP6_inv t) hL̃_mem with ⟨cL, hcL⟩
    rcases invariant_wireSpan_deriv_const (fun t _ => hP6_inv t) hQ̃_mem with ⟨cQ, hcQ⟩
    have hDF6_mem : f2Deriv h₆ F₆ ∈ wireSpan P6 3 := by
      have heq : f2Deriv h₆ F₆ = L̃ + (cL • (fun z : Vec 6 => z 5) + fun _ => cL + cQ) := by
        ext z; simp only [f2Deriv, hF6_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hz5 : (z + h₆) 5 = z 5 + 1 := by simp [h₆]
        have hLz : L̃ (z + h₆) = L̃ z + cL := by
          have h := congr_fun hcL z; simp only [f2Deriv] at h
          calc L̃ (z + h₆) = (L̃ (z + h₆) + L̃ z) + L̃ z := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = L̃ z + cL := by rw [h, add_comm]
        have hQz : Q̃ (z + h₆) = Q̃ z + cQ := by
          have h := congr_fun hcQ z; simp only [f2Deriv] at h
          calc Q̃ (z + h₆) = (Q̃ (z + h₆) + Q̃ z) + Q̃ z := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = Q̃ z + cQ := by rw [h, add_comm]
        rw [hz5, hLz, hQz]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (z 5 + 1) * (L̃ z + cL) + (Q̃ z + cQ) + (z 5 * L̃ z + Q̃ z)
            = L̃ z + (cL * z 5 + (cL + cQ)) + 2 * (z 5 * L̃ z + Q̃ z) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      rw [heq]
      exact Submodule.add_mem _ hL̃_mem (Submodule.mem_sup_left
        (isAffine_add (isAffine_smul cL (isAffine_coord 5)) (isAffine_const _)))
    -- Restrict further to `z 5 = 0` (`emb5 : Vec 5 →ₗ Vec 6`)!
    let emb5 : Vec 5 →ₗ[ZMod 2] Vec 6 :=
      { toFun := fun y => ![y 0, y 1, y 2, y 3, y 4, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    let P5 : MCProgram 5 3 := P6.substAffine 0 emb5
    let F₀ : BFun 5 := fun y => F₆ (emb5 y)
    let Q₁ : BFun 5 := fun y => f2Deriv h₆ F₆ (emb5 y)
    have hF0_mem : F₀ ∈ wireSpan P5 3 := by
      have heq : F₀ = fun y => Q̃ (0 + emb5 y) := funext fun y => by
        simp only [F₀, hF6_eq, emb5, zero_add]; simp
      rw [heq]; exact P6.substAffine_wireSpan 0 emb5 hQ̃_mem
    have hQ1_mem : Q₁ ∈ wireSpan P5 3 := by
      have heq : Q₁ = fun y => f2Deriv h₆ F₆ (0 + emb5 y) := funext fun y => by simp [Q₁]
      rw [heq]; exact P6.substAffine_wireSpan 0 emb5 hDF6_mem
    have hF0_def : F₀ = fun y => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3) := by
      ext y; dsimp only [F₀, F₆, emb5, A6, x6]
      have ha0 : y 0 * (y 0 + 1) = 0 := by
        calc y 0 * (y 0 + 1) = y 0 * y 0 + y 0 := by ring
          _ = 0 := by rw [zmod2_mul_self, zmod2_add_self]
      cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte, det3_rk2_a1, Pi.add_apply, Pi.zero_apply,
        Pi.single_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_add, add_zero, mul_zero, zero_mul, one_mul] <;> ring
    have hQ1_q : IsQuad Q₁ := by
      have hF6_cub : IsCubic F₆ := isCubic_comp_affine x6 A6 isCubic_det3_rk2_a1
      simpa [Q₁] using isQuad_comp_affine 0 emb5 (hF6_cub h₆)
    -- Match `polarMat Q₁` with `rk2Q1PolarBool mode h5` and apply `rk2_Q1_4x4_props_dec`!
    let bitZ : ZMod 2 → Nat := fun a => if a = 0 then 0 else 1
    let h5n : Nat := bitZ (h₂'' 0) + 2 * bitZ (h₂'' 2) + 4 * bitZ (h₂'' 4) + 8 * bitZ (h₂'' 5) + 16 * bitZ (h₂'' 6)
    have hh5_lt : h5n < 32 := by
      have hb : ∀ a : ZMod 2, bitZ a ≤ 1 := fun a => by dsimp only [bitZ]; split_ifs <;> omega
      have := hb (h₂'' 0); have := hb (h₂'' 2); have := hb (h₂'' 4); have := hb (h₂'' 5); have := hb (h₂'' 6); omega
    let h5f : Fin 32 := ⟨h5n, hh5_lt⟩
    have hF6_bool : ∀ (z : Fin 64), F₆ (fun k : Fin 6 => boolToZ2 (bit8 z.val k.val)) = boolToZ2 (rk2F6Bool mode z.val) := by
      intro z; dsimp only [F₆, rk2F6Bool, det3_rk2_a1, x6, A6]
      cases mode <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.zero_apply, Pi.single_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_add, add_zero, mul_zero, zero_mul, one_mul,
          boolToZ2_xor, boolToZ2_and]
      · have hfv : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧ (3 : Fin 6).val = 3 ∧
            (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 := by decide
        simp only [hfv]
        cases bit8 z.val 0 <;> cases bit8 z.val 1 <;> cases bit8 z.val 2 <;> cases bit8 z.val 3 <;>
          cases bit8 z.val 4 <;> cases bit8 z.val 5 <;> decide
      · have hfv : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧ (3 : Fin 6).val = 3 ∧
            (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 := by decide
        simp only [hfv]
        cases bit8 z.val 0 <;> cases bit8 z.val 1 <;> cases bit8 z.val 2 <;> cases bit8 z.val 3 <;>
          cases bit8 z.val 4 <;> cases bit8 z.val 5 <;> decide
    have hh6_bits : ∀ k : Fin 6, h₆ k = boolToZ2 (bit8 (h5n + 32) k.val) := by
      have hbz : ∀ a : ZMod 2, bitZ a = 0 ∨ bitZ a = 1 := fun a => by dsimp only [bitZ]; split_ifs <;> simp
      have hba : ∀ a : ZMod 2, (if bitZ a = 1 then (1 : ZMod 2) else 0) = a := fun a => by
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
      intro k
      rcases zmod2_eq_zero_or_one (h₂'' 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (h₂'' 2) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (h₂'' 4) with h4 | h4 <;>
        rcases zmod2_eq_zero_or_one (h₂'' 5) with h5 | h5 <;>
        rcases zmod2_eq_zero_or_one (h₂'' 6) with h6 | h6 <;>
        (fin_cases k <;> simp [h₆, h5n, bitZ, h0, h2, h4, h5, h6, bit8, boolToZ2])
    have hQ1_bool : ∀ (y : Fin 32), Q₁ (fun k : Fin 5 => boolToZ2 (bit8 y.val k.val)) = boolToZ2 (rk2Q1Bool mode h5n y.val) := by
      intro y; dsimp only [Q₁, f2Deriv, rk2Q1Bool]; rw [boolToZ2_xor]
      have hy0 : emb5 (fun k : Fin 5 => boolToZ2 (bit8 y.val k.val)) =
          fun k : Fin 6 => boolToZ2 (bit8 (⟨y.val, by omega⟩ : Fin 64).val k.val) := by
        ext k; fin_cases k <;> try rfl
        have hy5 : bit8 y.val 5 = false := by
          simp only [bit8, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : y.val / 2 ^ 5 = 0 := Nat.div_eq_of_lt (by omega)
          rw [this]; rfl
        simp [emb5, hy5, boolToZ2]
      have hy1 : emb5 (fun k : Fin 5 => boolToZ2 (bit8 y.val k.val)) + h₆ =
          fun k : Fin 6 => boolToZ2 (bit8 (⟨y.val ^^^ (h5n + 32), by
            have := Nat.xor_lt_two_pow (n := 6) (by omega : y.val < 2 ^ 6) (by omega : h5n + 32 < 2 ^ 6); omega⟩ : Fin 64).val k.val) := by
        ext k; simp only [Pi.add_apply, hy0, hh6_bits k, ← boolToZ2_xor]; congr 1
        simp [bit8, Nat.testBit_xor]
      rw [hy1, hy0, hF6_bool, hF6_bool]
    have hQ1_pm_bool : ∀ i j : Fin 5, polarMat Q₁ i j = boolToZ2 (rk2Q1PolarBool mode h5n i j) := by
      intro i j; dsimp only [polarMat, polarForm, rk2Q1PolarBool]
      rw [boolToZ2_xor, boolToZ2_xor, boolToZ2_xor]
      have hvec : ∀ (m : Nat) (hm : m < 32), (fun k : Fin 5 => boolToZ2 (bit8 m k.val)) =
          (fun k : Fin 5 => boolToZ2 (bit8 (⟨m, hm⟩ : Fin 32).val k.val)) := fun _ _ => rfl
      have h0 : (0 : Vec 5) = fun k : Fin 5 => boolToZ2 (bit8 (0 : Fin 32).val k.val) := by ext k; fin_cases k <;> decide
      have hei : (Pi.single i (1 : ZMod 2) : Vec 5) =
          fun k : Fin 5 => boolToZ2 (bit8 (⟨1 <<< i.val, by fin_cases i <;> decide⟩ : Fin 32).val k.val) := by
        ext k; fin_cases i <;> fin_cases k <;> decide
      have hej : (Pi.single j (1 : ZMod 2) : Vec 5) =
          fun k : Fin 5 => boolToZ2 (bit8 (⟨1 <<< j.val, by fin_cases j <;> decide⟩ : Fin 32).val k.val) := by
        ext k; fin_cases j <;> fin_cases k <;> decide
      have heij : (Pi.single i (1 : ZMod 2) + Pi.single j 1 : Vec 5) =
          fun k : Fin 5 => boolToZ2 (bit8 (⟨(1 <<< i.val) ^^^ (1 <<< j.val), by fin_cases i <;> fin_cases j <;> decide⟩ : Fin 32).val k.val) := by
        ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
      rw [heij, hei, hej, h0, hQ1_bool, hQ1_bool, hQ1_bool, hQ1_bool]
    have hdec1 := List.all_eq_true.mp rk2_Q1_4x4_props_dec mode (by cases mode <;> simp)
    have hdec2 := List.all_eq_true.mp hdec1 h5f (List.mem_finRange _)
    dsimp only at hdec2
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hdec2
    rcases hdec2 with ⟨⟨⟨i1, hi1, ⟨j1, hj1, hij1⟩⟩, ⟨i2, hi2, ⟨j2, hj2, hij2⟩⟩⟩, hpf_dec⟩
    refine no_3gate_F0_and_Q1 mode P5 Q₁ F₀ hF0_def hF0_mem hQ1_mem hQ1_q ?_ ?_ ?_
    · refine ⟨i1, j1, ?_, ?_, by rw [hQ1_pm_bool, hij1]; rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi1; rcases hi1 with rfl | rfl | rfl | rfl <;> decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj1; rcases hj1 with rfl | rfl | rfl | rfl <;> decide
    · refine ⟨i2, j2, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2; rcases hi2 with rfl | rfl | rfl | rfl <;> decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj2; rcases hj2 with rfl | rfl | rfl | rfl <;> decide
      · rw [hQ1_pm_bool]; intro hEq
        have hpt_eq : boolToZ2 ((i2.val == 1 && j2.val == 3) || (i2.val == 3 && j2.val == 1) ||
            (i2.val == 2 && j2.val == 4) || (i2.val == 4 && j2.val == 2)) =
            (if (i2 = 1 ∧ j2 = 3) ∨ (i2 = 3 ∧ j2 = 1) ∨ (i2 = 2 ∧ j2 = 4) ∨ (i2 = 4 ∧ j2 = 2) then 1 else 0) := by
          fin_cases i2 <;> fin_cases j2 <;> decide
        rw [← hpt_eq] at hEq
        cases hA : rk2Q1PolarBool mode h5n i2 j2 <;>
          cases hB : ((i2.val == 1 && j2.val == 3) || (i2.val == 3 && j2.val == 1) ||
                      (i2.val == 2 && j2.val == 4) || (i2.val == 4 && j2.val == 2)) <;>
          simp_all [boolToZ2]
    · rcases hpf_dec with h1 | h2
      · left; simp only [pf4, hQ1_pm_bool, ← boolToZ2_and, ← boolToZ2_xor, h1]; rfl
      · right; simp only [pf4, Matrix.add_apply, Matrix.of_apply, hQ1_pm_bool]
        have hpt : ∀ a b : Fin 5,
            (if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) then (1 : ZMod 2) else 0) =
            boolToZ2 ((a.val == 1 && b.val == 3) || (a.val == 3 && b.val == 1) ||
                      (a.val == 2 && b.val == 4) || (a.val == 4 && b.val == 2)) := by
          intro a b; fin_cases a <;> fin_cases b <;> decide
        simp only [hpt, ← boolToZ2_xor, ← boolToZ2_and, h2]; rfl
  -- 4. Dispatch on `(h₂ 1, h₂ 3)` (`(0,0)` impossible, `(_, 1)` direct, `(1, 0)` via transpose `rk2GenLin 4`)!
  rcases zmod2_eq_zero_or_one (h₂ 3) with hd0 | hd1
  · rcases zmod2_eq_zero_or_one (h₂ 1) with hb0 | hb1
    · have h0 := hbd_ell 0; have h1 := hbd_ell (Pi.single 1 1 + Pi.single 3 1)
      simp only [ℓ, hb0, hd0, zero_mul, add_zero, mul_zero, Pi.zero_apply, Pi.add_apply, Pi.single_apply,
        ↓reduceIte, show (1 : Fin 8) ≠ 3 by decide, show (3 : Fin 8) ≠ 1 by decide, one_mul] at h0 h1
      exact zero_ne_one (h0.trans h1.symm)
    · -- `(h₂ 1, h₂ 3) = (1, 0)`: apply transpose `rk2GenLin 4` (swaps coords `1 ↔ 3`, fixes `128`, preserves `det3_rk2_a1`)!
      let T : Vec 8 →ₗ[ZMod 2] Vec 8 := rk2GenLin 4
      have hT_invol : ∀ x, T (T x) = x := rk2GenLin_invol 4
      have hT_pres : ∀ x, det3_rk2_a1 (T x) = det3_rk2_a1 x := fun x => by
        simpa [T, rk2GenShift] using rk2GenAff_preserves 4 x
      have hT_128 : T (fin256ToVec 128) = fin256ToVec 128 := by
        rw [rk2GenLin_fin256ToVec]; decide
      let P3' : MCProgram 8 3 := P3.substAffine 0 T
      have hws' : ∀ g ∈ wireSpan P3 3, (fun y => g (T y)) ∈ wireSpan P3' 3 := fun g hg => by
        simpa [P3'] using P3.substAffine_wireSpan 0 T hg
      refine hkill_h2_d1 P3' (T h₂) (fun y => R₄' (T y)) (fun y => L₄' (T y)) (fun y => W (T y)) (fun y => Q₀ (T y))
        α₃ cL4 (α₃ * cL4 + cQ0)
        (by simp [T, rk2GenLin, rk2GenFun, hb1])
        (fun t => ⟨fun y => by simp only [P3', MCProgram.gateFun, P3.substAffine_allWires_gate, zero_add, map_add, hT_128]; exact (hinv t).1 (T y),
                   fun y => by simp only [P3', MCProgram.gateFun, P3.substAffine_allWires_gate, zero_add, map_add, hT_invol]; exact (hinv t).2 (T y)⟩)
        (hws' _ hR4) (hws' _ hL4) (hws' _ hW_mem) (hws' _ hQ0)
        (fun y => by
          have h := hbd_ell (T y)
          have h13 : (T y) 1 = y 3 ∧ (T y) 3 = y 1 := by simp [T, rk2GenLin, rk2GenFun]
          have hT21 : (T h₂) 1 = 0 := by simp [T, rk2GenLin, rk2GenFun, hd0]
          simpa [ℓ, h13.1, h13.2, hT21, hb1, hd0, mul_comm] using h)
        (fun y => by
          have h := hfeq_W (T y)
          have h13 : (T y) 1 = y 3 ∧ (T y) 3 = y 1 := by simp [T, rk2GenLin, rk2GenFun]
          have hT21 : (T h₂) 1 = 0 := by simp [T, rk2GenLin, rk2GenFun, hd0]
          rw [← hT_pres y, h]; simp [ℓ, h13.1, h13.2, hT21, hb1, hd0])
  · exact hkill_h2_d1 P3 h₂ R₄' L₄' W Q₀ α₃ cL4 (α₃ * cL4 + cQ0) hd1 hinv hR4 hL4 hW_mem hQ0
      (fun x => by simpa [ℓ, hd1] using hbd_ell x)
      (fun x => by simpa [ℓ, hd1] using hfeq_W x)

/-- **Headline Orbit 2 Lower Bound (`mc_det3_rk2_a1_ge_6`):**
Every unrestricted Boolean circuit over `𝔽₂` computing `det₃|_{a+e=1}` requires at least `6` AND gates! -/
theorem mc_det3_rk2_a1_ge_6 (C : MCCircuit 8 1)
    (hC : C.computes (fun _ => det3_rk2_a1)) : 6 ≤ C.mcSize := by
  by_contra hlt
  have hge4 : 4 ≤ C.mcSize := by
    have := mcSize_ge_half_of_noLinStruct hasNoLinStruct_det3_rk2_a1 C hC; omega
  have h5 : ∃ C5 : MCCircuit 8 1, C5.mcSize = 5 ∧ C5.computes (fun _ => det3_rk2_a1) := by
    have h45 : C.mcSize = 4 ∨ C.mcSize = 5 := by omega
    rcases h45 with h4 | h5
    · rcases C.padOne with ⟨C', hsz', hcomp'⟩
      exact ⟨C', by omega, hcomp' _ hC⟩
    · exact ⟨C, h5, hC⟩
  rcases h5 with ⟨C5, hsz5, hC5⟩
  rcases penultimate_gate_kernel_dichotomy isCubic_det3_rk2_a1 hasNoLinStruct_det3_rk2_a1 C5 hC5 hsz5 with
    ⟨P3, h₁, h₂, hh1ne, hh2ne, hh12ne, hinv, hcases⟩
  rcases hcases with hA | hB1 | hB2 | hB3 | hBrk2
  · -- Case A: split on `fin256ToVec 128 ∈ {h₁, h₂, h₁ + h₂}`!
    rcases hA with ⟨hD1_mem, hD2_mem, Q₀, L₃, R₃, L₄, R₄, hQ₀, hL₃, hR₃, hL₄, hR₄, hfeq⟩
    by_cases hei : h₁ = fin256ToVec 128 ∨ h₂ = fin256ToVec 128 ∨ h₁ + h₂ = fin256ToVec 128
    · exact rk2_caseA_ei_kill P3 h₁ h₂ hh1ne hh2ne hh12ne hei hinv hD1_mem hD2_mem
        Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq
    · push Not at hei
      exact rk2_caseA_444_kill P3 h₁ h₂ hh1ne hh2ne hh12ne hei.1 hei.2.1 hei.2.2 hinv hD1_mem hD2_mem
        Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq
  · -- Case B1: killed directly by `rk2_B1_all_ok` + `rk2B1PairOk_sound`!
    rcases hB1 with ⟨a, b, hane, hbne, habne, c₁, c₂, himp⟩
    let ma := vecToFin256 a
    have hma : ma ≠ 0 := fun h0 => hane ((vecToFin256_eq_zero_iff a).mp h0)
    let w := rk2NormWord ma
    let ra := rk2DirWordFin w ma
    let rb := rk2DirWordFin w (vecToFin256 b)
    have hra_v : fin256ToVec ra = rk2WordLin w a := by simp [ra, ma, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
    have hrb_v : fin256ToVec rb = rk2WordLin w b := by simp [rb, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
    have hrb0 : rb ≠ 0 := by
      intro h0; apply hbne
      have h1 : rk2WordLin w b = 0 := by rw [← hrb_v, h0]; ext i; fin_cases i <;> decide
      rw [← rk2WordLin_inv w b, h1, map_zero]
    have hrba : rb ≠ ra := by
      intro heq; apply habne
      have h1 : rk2WordLin w a = rk2WordLin w b := by rw [← hra_v, ← hrb_v, heq]
      rw [← rk2WordLin_inv w a, ← rk2WordLin_inv w b, h1]
    have hra_mem : ra ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 47, 48, 56, 128] : List (Fin 256)) := by
      rcases rk2NormWord_spec ma hma with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [ra, h]
    have hok := rk2_B1_all_ok ra hra_mem rb hrb0 hrba
    rcases rk2B1PairOk_sound ra.val rb.val hok (c₁ == 1) (!(c₂ == 1)) with ⟨x, hxa, hxb⟩
    have hx_a : f2Deriv a det3_rk2_a1 (rk2WordAff w.reverse (fin256ToVec x)) = c₁ := by
      have htr := congr_fun (rk2_f2Deriv_transport w a) (fin256ToVec x)
      rw [← hra_v, rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hxa] at htr
      rw [← htr, zmod2_eq_boolToZ2 c₁]
    have hx_b : f2Deriv b det3_rk2_a1 (rk2WordAff w.reverse (fin256ToVec x)) = c₂ := himp _ hx_a
    have htrb := congr_fun (rk2_f2Deriv_transport w b) (fin256ToVec x)
    rw [← hrb_v, rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hxb] at htrb
    rw [hx_b, zmod2_eq_boolToZ2 c₂] at htrb
    cases hc : (c₂ == 1) <;> simp [hc, boolToZ2] at htrb
  · -- Case B2: killed directly by `rk2_caseB2_kill`!
    rcases hB2 with ⟨hD12, hD1_mem, c, Q, hQ_mem, hQeq⟩
    exact rk2_caseB2_kill P3 h₁ h₂ hh1ne hD12 hD1_mem c Q hQ_mem hQeq
  · -- Case B3-rk2: impossible since `fin256ToVec 128` is the UNIQUE nonzero direction of rank ≤ 2!
    rcases hB3 with ⟨hr1, hr2, _⟩
    have h1 : h₁ = fin256ToVec 128 := by
      by_contra hne; have := rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne hne; omega
    have h2 : h₂ = fin256ToVec 128 := by
      by_contra hne; have := rk2_all_deriv_ne_128_rank_ge_4 h₂ hh2ne hne; omega
    exact hh12ne (h1.trans h2.symm)
  · -- Case B-rk2 (`Micro-corner #1`): killed directly by `rk2_caseB_rk2_kill`!
    rcases hBrk2 with ⟨hrk1, R₄', L₄', L₃, R₃, Q₀, α₃, hR4, hL4, hL3, hR3, hQ0, hR1, hR2, hfeq⟩
    exact rk2_caseB_rk2_kill P3 h₁ h₂ hh1ne hh2ne hh12ne hinv hrk1 R₄' L₄' L₃ R₃ Q₀ α₃
      hR4 hL4 hL3 hR3 hQ0 hR1 hR2 hfeq

/-! ## Section 4.4: HEADLINE THEOREM — Unrestricted `MC(det₃) ≥ 7` (`7 ≤ MC(det₃) ≤ 8`)! -/

/-- **HEADLINE TARGET A LOWER BOUND (`mc_det3_ge_7`):**
Every unrestricted Boolean circuit over `𝔽₂` computing the `3×3` binary determinant/permanent `det₃`
requires at least **`7`** AND gates (`7 ≤ MC(det₃) ≤ 8`)!
Proof: strong induction on `C.mcSize` via `gl3RowReduce_spec` (`GL₃(𝔽₂) × GL₃(𝔽₂)` Gate-0 normalization)
and `substAffine_elim_gate0` into the three canonical hyperplane orbits (`mc_det3_rk1_a0_ge_6`,
`mc_det3_rk2_a1_ge_6`, `mc_det3_rk3_tr0_ge_6`)! -/
theorem mc_det3_ge_7 (C : MCCircuit 9 1) (hC : C.computes (fun _ => det3)) : 7 ≤ C.mcSize := by
  have haux : ∀ k : ℕ, k ≤ 6 → ∀ C : MCCircuit 9 1, C.mcSize = k → C.computes (fun _ => det3) → False := by
    intro k
    induction k with
    | zero =>
      intro _ C hsz hC
      have haff : IsAffine det3 := by
        rcases C with ⟨g, P, out⟩
        dsimp only at hsz hC; subst hsz
        have hcomp : det3 = fun x => (out 0).eval (P.allWires x) := funext fun x => (hC x 0).symm
        rw [hcomp]; exact wireSpan_zero_isAffine P _ (affine_eval_mem_wireSpan P (out 0))
      have hq : IsQuad det3 := isQuad_of_isAffine haff
      have h0 := congr_fun (hq (Pi.single 0 1) (Pi.single 4 1) (Pi.single 8 1)) 0
      exact absurd h0 (by decide)
    | succ k' ih =>
      intro hk C hsz hC
      have hpos : 0 < C.mcSize := by omega
      let w : Vec 9 := (C.program.gateLhsAff ⟨0, hpos⟩).mask
      by_cases hw : w = 0
      · rcases substAffine_elim_gate0 C hC hpos 0 LinearMap.id
            (Or.inl ⟨0, fun y => by change w ⬝ᵥ (0 + y) = 0; rw [hw, zero_dotProduct]⟩) with ⟨C', hsz', hC'⟩
        have hC'' : C'.computes (fun _ => det3) := fun y j => by
          simpa using hC' y j
        exact ih (by omega) C' (by omega) hC''
      · let pq := gl3RowReduce (vec9ToMat w)
        let P := pq.1
        let Q := pq.2
        rcases gl3RowReduce_spec w hw with ⟨hP, hQ, horb⟩
        let T : Vec 9 →ₗ[ZMod 2] Vec 9 := gl3ActLin Pᵀ Qᵀ
        have hT_det : ∀ x : Vec 9, det3 (T x) = det3 x := fun x =>
          det3_gl3ActLin Pᵀ Qᵀ (by rw [Matrix.det_transpose, hP]) (by rw [Matrix.det_transpose, hQ]) x
        have hT_dot : ∀ x : Vec 9, w ⬝ᵥ T x = matToVec9 (P * vec9ToMat w * Q) ⬝ᵥ x := fun x => by
          simpa [T, Matrix.transpose_transpose] using dotProduct_gl3ActLin Pᵀ Qᵀ w x
        rcases horb with h1 | h2 | h3
        · -- Orbit 1 (`matRk1`): restrict to `a = 0` (`det3_rk1_a0`)!
          let emb1 : Vec 8 →ₗ[ZMod 2] Vec 9 :=
            { toFun := fun y => ![0, y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7]
              map_add' := fun x y => by ext i; fin_cases i <;> simp
              map_smul' := fun r x => by ext i; fin_cases i <;> simp }
          rcases substAffine_elim_gate0 C hC hpos 0 (T.comp emb1) (Or.inl ⟨0, fun y => by
              change w ⬝ᵥ (0 + T (emb1 y)) = 0
              rw [zero_add, hT_dot, h1]
              simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, matToVec9, matRk1, emb1,
                LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                Matrix.tail_cons, zero_mul, mul_zero, add_zero]⟩) with ⟨C', hsz', hC'⟩
          have hC'' : C'.computes (fun _ => det3_rk1_a0) := fun y j => by
            have h := hC' y j; dsimp only at h
            rw [zero_add, LinearMap.comp_apply, hT_det] at h
            have hdet : det3 (emb1 y) = det3_rk1_a0 y := by
              simp [det3, det3_rk1_a0, emb1]
            rwa [hdet] at h
          have h6 := mc_det3_rk1_a0_ge_6 C' hC''; omega
        · -- Orbit 2 (`matRk2`): restrict to `a + e = 1` (`det3_rk2_a1`)!
          let x2 : Vec 9 := Pi.single 4 1
          let emb2 : Vec 8 →ₗ[ZMod 2] Vec 9 :=
            { toFun := fun y => ![y 0, y 1, y 2, y 3, y 0, y 4, y 5, y 6, y 7]
              map_add' := fun x y => by ext i; fin_cases i <;> simp
              map_smul' := fun r x => by ext i; fin_cases i <;> simp }
          rcases substAffine_elim_gate0 C hC hpos (T x2) (T.comp emb2) (Or.inl ⟨1, fun y => by
              change w ⬝ᵥ (T x2 + T (emb2 y)) = 1
              rw [← map_add, hT_dot, h2]
              have hd : ∀ i : Fin 9, matToVec9 matRk2 i = if i = 0 ∨ i = 4 then 1 else 0 := by decide
              simp only [dotProduct, hd, ite_mul, one_mul, zero_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]
              simp [x2, emb2, Pi.single_apply, add_comm (1 : ZMod 2), ← add_assoc, zmod2_add_self]⟩) with ⟨C', hsz', hC'⟩
          have hC'' : C'.computes (fun _ => det3_rk2_a1) := fun y j => by
            have h := hC' y j; dsimp only at h
            rw [LinearMap.comp_apply, ← map_add, hT_det] at h
            have hdet : det3 (x2 + emb2 y) = det3_rk2_a1 y := by
              simp [det3, det3_rk2_a1, x2, emb2, Pi.single_apply, add_comm]
            rwa [hdet] at h
          have h6 := mc_det3_rk2_a1_ge_6 C' hC''; omega
        · -- Orbit 3 (`matRk3`): restrict to `a + e + i = 0` (`det3_rk3_tr0`)!
          let emb3 : Vec 8 →ₗ[ZMod 2] Vec 9 :=
            { toFun := fun y => ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 0 + y 4]
              map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
              map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
          rcases substAffine_elim_gate0 C hC hpos 0 (T.comp emb3) (Or.inl ⟨0, fun y => by
              change w ⬝ᵥ (0 + T (emb3 y)) = 0
              rw [zero_add, hT_dot, h3]
              have hd : ∀ i : Fin 9, matToVec9 matRk3 i = if i = 0 ∨ i = 4 ∨ i = 8 then 1 else 0 := by decide
              simp only [dotProduct, hd, ite_mul, one_mul, zero_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]
              simp only [emb3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, Fin.isValue, Fin.succ_zero_eq_one,
                Fin.succ_one_eq_two, ↓reduceIte,
                show (1 : Fin 9) ≠ 0 ∧ (1 : Fin 9) ≠ 4 ∧ (1 : Fin 9) ≠ 8 by decide,
                show (2 : Fin 9) ≠ 0 ∧ (2 : Fin 9) ≠ 4 ∧ (2 : Fin 9) ≠ 8 by decide,
                show (3 : Fin 9) ≠ 0 ∧ (3 : Fin 9) ≠ 4 ∧ (3 : Fin 9) ≠ 8 by decide,
                show (5 : Fin 9) ≠ 0 ∧ (5 : Fin 9) ≠ 4 ∧ (5 : Fin 9) ≠ 8 by decide,
                show (6 : Fin 9) ≠ 0 ∧ (6 : Fin 9) ≠ 4 ∧ (6 : Fin 9) ≠ 8 by decide,
                show (7 : Fin 9) ≠ 0 ∧ (7 : Fin 9) ≠ 4 ∧ (7 : Fin 9) ≠ 8 by decide]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc y 0 + (y 4 + (y 0 + y 4)) = 2 * (y 0 + y 4) := by ring
                _ = 0 := by rw [h2, zero_mul]⟩) with ⟨C', hsz', hC'⟩
          have hC'' : C'.computes (fun _ => det3_rk3_tr0) := fun y j => by
            have h := hC' y j; dsimp only at h
            rw [zero_add, LinearMap.comp_apply, hT_det] at h
            have hdet : det3 (emb3 y) = det3_rk3_tr0 y := by
              simp [det3, det3_rk3_tr0, emb3]
            rwa [hdet] at h
          have h6 := mc_det3_rk3_tr0_ge_6 C' hC''; omega
  by_contra hlt
  exact haux C.mcSize (by omega) C rfl hC
