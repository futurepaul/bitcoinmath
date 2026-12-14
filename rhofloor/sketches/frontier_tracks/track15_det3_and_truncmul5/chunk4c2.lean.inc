/-! ### Case A Helpers (`(4, 4, 4)` planes and `e_i`-planes) & Case B-rk2 (`Micro-corner #1`) on `det3_rk2_a1` -/

/-- If two symmetric/alternating matrices `A, B` satisfy `rank A ≤ 2`, `rank B ≤ 2`, and `4 ≤ rank (A + B)`,
then `range A ≤ range (A + B)` and `range B ≤ range (A + B)`! -/
private lemma range_le_of_rank_add_ge_four {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hA : A.rank ≤ 2) (hB : B.rank ≤ 2) (hAB : 4 ≤ (A + B).rank) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range (A + B).mulVecLin ∧
    LinearMap.range B.mulVecLin ≤ LinearMap.range (A + B).mulVecLin := by
  have hle : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [hadd]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hfin_sup : Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ≤ 4 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    change Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) ≤ 2 at hA
    change Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) ≤ 2 at hB
    omega
  have heq : LinearMap.range (A + B).mulVecLin = LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hle (by change 4 ≤ Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) at hAB; omega)
  rw [heq]
  exact ⟨le_sup_left, le_sup_right⟩

/-- Fast candidate lists for `(4, 4, 4)` planes on `det3_rk2_a1` (`c = 0` and `c = 1`)! -/
private lemma rk2_is_rk4_rep_dec (r : Fin 256) :
    (r == 1 || r == 2 || r == 4 || r == 48 || r == 56) = true ↔
    (r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 48 ∨ r = 56) := by
  simp [Bool.or_eq_true, beq_iff_eq, or_assoc]

private def rk2IsRk4Orb (m : Fin 256) : Bool :=
  let r := rk2DirWordFin (rk2NormWord m) m
  r == 1 || r == 2 || r == 4 || r == 48 || r == 56

private lemma rk2_rk4_c0_h1_1 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 1 →
    rk2SecondDerivConst 1 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 1 r2) = true → False := by
  have hdec : (List.finRange 16).all (fun hi => (List.finRange 16).all fun lo =>
      let r2 : Fin 256 := ⟨hi.val * 16 + lo.val, by omega⟩
      if r2.val == 0 || r2.val == 1 then true
      else if rk2SecondDerivConst 1 r2.val false && rk2IsRk4Orb r2 && rk2IsRk4Orb (fin256Xor 1 r2) then false
      else true) = true := by decide
  intro r2 h0 h1 hd hr2 hr12
  have ha := List.all_eq_true.mp hdec ⟨r2.val / 16, by omega⟩ (List.mem_finRange _)
  have hb := List.all_eq_true.mp ha ⟨r2.val % 16, by omega⟩ (List.mem_finRange _)
  have hmk : (⟨r2.val / 16 * 16 + r2.val % 16, by omega⟩ : Fin 256) = r2 := Fin.ext (by dsimp; omega)
  dsimp only at hb; rw [hmk] at hb
  have hne : (r2.val == 0 || r2.val == 1) = false := by
    simp [Bool.or_eq_false_iff, show r2.val ≠ 0 from fun h => h0 (Fin.ext h),
      show r2.val ≠ 1 from fun h => h1 (Fin.ext h)]
  rw [hne, hd, hr2, hr12] at hb; simp at hb

private lemma rk2_rk4_c0_h1_2 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 2 →
    rk2SecondDerivConst 2 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 2 r2) = true →
    r2 = 4 ∨ r2 = 6 ∨ r2 = 64 ∨ r2 = 66 ∨ r2 = 68 ∨ r2 = 70 := by
  have hdec : (List.finRange 16).all (fun hi => (List.finRange 16).all fun lo =>
      let r2 : Fin 256 := ⟨hi.val * 16 + lo.val, by omega⟩
      if r2.val == 0 || r2.val == 2 then true
      else if rk2SecondDerivConst 2 r2.val false && rk2IsRk4Orb r2 && rk2IsRk4Orb (fin256Xor 2 r2) then
        r2 == 4 || r2 == 6 || r2 == 64 || r2 == 66 || r2 == 68 || r2 == 70
      else true) = true := by decide
  intro r2 h0 h2 hd hr2 hr12
  have ha := List.all_eq_true.mp hdec ⟨r2.val / 16, by omega⟩ (List.mem_finRange _)
  have hb := List.all_eq_true.mp ha ⟨r2.val % 16, by omega⟩ (List.mem_finRange _)
  have hmk : (⟨r2.val / 16 * 16 + r2.val % 16, by omega⟩ : Fin 256) = r2 := Fin.ext (by dsimp; omega)
  dsimp only at hb; rw [hmk] at hb
  have hne : (r2.val == 0 || r2.val == 2) = false := by
    simp [Bool.or_eq_false_iff, show r2.val ≠ 0 from fun h => h0 (Fin.ext h),
      show r2.val ≠ 2 from fun h => h2 (Fin.ext h)]
  rw [hne, hd, hr2, hr12] at hb
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hb

private lemma rk2_rk4_c0_h1_4 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 4 →
    rk2SecondDerivConst 4 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 4 r2) = true →
    r2 = 2 ∨ r2 = 6 ∨ r2 = 16 ∨ r2 = 20 ∨ r2 = 130 ∨ r2 = 134 ∨ r2 = 144 ∨ r2 = 148 := by
  have hdec : (List.finRange 16).all (fun hi => (List.finRange 16).all fun lo =>
      let r2 : Fin 256 := ⟨hi.val * 16 + lo.val, by omega⟩
      if r2.val == 0 || r2.val == 4 then true
      else if rk2SecondDerivConst 4 r2.val false && rk2IsRk4Orb r2 && rk2IsRk4Orb (fin256Xor 4 r2) then
        r2 == 2 || r2 == 6 || r2 == 16 || r2 == 20 || r2 == 130 || r2 == 134 || r2 == 144 || r2 == 148
      else true) = true := by decide
  intro r2 h0 h4 hd hr2 hr12
  have ha := List.all_eq_true.mp hdec ⟨r2.val / 16, by omega⟩ (List.mem_finRange _)
  have hb := List.all_eq_true.mp ha ⟨r2.val % 16, by omega⟩ (List.mem_finRange _)
  have hmk : (⟨r2.val / 16 * 16 + r2.val % 16, by omega⟩ : Fin 256) = r2 := Fin.ext (by dsimp; omega)
  dsimp only at hb; rw [hmk] at hb
  have hne : (r2.val == 0 || r2.val == 4) = false := by
    simp [Bool.or_eq_false_iff, show r2.val ≠ 0 from fun h => h0 (Fin.ext h),
      show r2.val ≠ 4 from fun h => h4 (Fin.ext h)]
  rw [hne, hd, hr2, hr12] at hb
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hb

private lemma rk2_rk4_c0_h1_48 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 48 →
    rk2SecondDerivConst 48 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 48 r2) = true →
    r2 = 8 ∨ r2 = 56 ∨ r2 = 136 ∨ r2 = 184 := by
  have hdec : (List.finRange 16).all (fun hi => (List.finRange 16).all fun lo =>
      let r2 : Fin 256 := ⟨hi.val * 16 + lo.val, by omega⟩
      if r2.val == 0 || r2.val == 48 then true
      else if rk2SecondDerivConst 48 r2.val false && rk2IsRk4Orb r2 && rk2IsRk4Orb (fin256Xor 48 r2) then
        r2 == 8 || r2 == 56 || r2 == 136 || r2 == 184
      else true) = true := by decide
  intro r2 h0 h48 hd hr2 hr12
  have ha := List.all_eq_true.mp hdec ⟨r2.val / 16, by omega⟩ (List.mem_finRange _)
  have hb := List.all_eq_true.mp ha ⟨r2.val % 16, by omega⟩ (List.mem_finRange _)
  have hmk : (⟨r2.val / 16 * 16 + r2.val % 16, by omega⟩ : Fin 256) = r2 := Fin.ext (by dsimp; omega)
  dsimp only at hb; rw [hmk] at hb
  have hne : (r2.val == 0 || r2.val == 48) = false := by
    simp [Bool.or_eq_false_iff, show r2.val ≠ 0 from fun h => h0 (Fin.ext h),
      show r2.val ≠ 48 from fun h => h48 (Fin.ext h)]
  rw [hne, hd, hr2, hr12] at hb
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hb

private lemma rk2_rk4_c0_h1_56 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 56 →
    rk2SecondDerivConst 56 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 56 r2) = true →
    r2 = 8 ∨ r2 = 48 ∨ r2 = 144 ∨ r2 = 152 ∨ r2 = 160 ∨ r2 = 168 := by
  have hdec : (List.finRange 16).all (fun hi => (List.finRange 16).all fun lo =>
      let r2 : Fin 256 := ⟨hi.val * 16 + lo.val, by omega⟩
      if r2.val == 0 || r2.val == 56 then true
      else if rk2SecondDerivConst 56 r2.val false && rk2IsRk4Orb r2 && rk2IsRk4Orb (fin256Xor 56 r2) then
        r2 == 8 || r2 == 48 || r2 == 144 || r2 == 152 || r2 == 160 || r2 == 168
      else true) = true := by decide
  intro r2 h0 h56 hd hr2 hr12
  have ha := List.all_eq_true.mp hdec ⟨r2.val / 16, by omega⟩ (List.mem_finRange _)
  have hb := List.all_eq_true.mp ha ⟨r2.val % 16, by omega⟩ (List.mem_finRange _)
  have hmk : (⟨r2.val / 16 * 16 + r2.val % 16, by omega⟩ : Fin 256) = r2 := Fin.ext (by dsimp; omega)
  dsimp only at hb; rw [hmk] at hb
  have hne : (r2.val == 0 || r2.val == 56) = false := by
    simp [Bool.or_eq_false_iff, show r2.val ≠ 0 from fun h => h0 (Fin.ext h),
      show r2.val ≠ 56 from fun h => h56 (Fin.ext h)]
  rw [hne, hd, hr2, hr12] at hb
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hb

private lemma rk2_rk4_c1_h1_48 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 48 →
    rk2SecondDerivConst 48 r2.val true = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 48 r2) = true →
    r2 = 68 ∨ r2 = 116 ∨ r2 = 196 ∨ r2 = 244 := by
  have hdec : (List.finRange 16).all (fun hi => (List.finRange 16).all fun lo =>
      let r2 : Fin 256 := ⟨hi.val * 16 + lo.val, by omega⟩
      if r2.val == 0 || r2.val == 48 then true
      else if rk2SecondDerivConst 48 r2.val true && rk2IsRk4Orb r2 && rk2IsRk4Orb (fin256Xor 48 r2) then
        r2 == 68 || r2 == 116 || r2 == 196 || r2 == 244
      else true) = true := by decide
  intro r2 h0 h48 hd hr2 hr12
  have ha := List.all_eq_true.mp hdec ⟨r2.val / 16, by omega⟩ (List.mem_finRange _)
  have hb := List.all_eq_true.mp ha ⟨r2.val % 16, by omega⟩ (List.mem_finRange _)
  have hmk : (⟨r2.val / 16 * 16 + r2.val % 16, by omega⟩ : Fin 256) = r2 := Fin.ext (by dsimp; omega)
  dsimp only at hb; rw [hmk] at hb
  have hne : (r2.val == 0 || r2.val == 48) = false := by
    simp [Bool.or_eq_false_iff, show r2.val ≠ 0 from fun h => h0 (Fin.ext h),
      show r2.val ≠ 48 from fun h => h48 (Fin.ext h)]
  rw [hne, hd, hr2, hr12] at hb
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hb

/-- Refutes ANY Case A canonical `(4, 4, 4)` pair `(p, q) ∈ {(2,4), (2,68), (4,130), (4,16), (48,68)}`! -/
private lemma rk2_caseA_444_canon_kill (P3' : MCProgram 8 3) (p q : Fin 256)
    (hpq : (p = 2 ∧ q = 4) ∨ (p = 2 ∧ q = 68) ∨ (p = 4 ∧ q = 130) ∨ (p = 4 ∧ q = 16) ∨ (p = 48 ∧ q = 68))
    (hq_gate : ∀ t : Fin 3, IsQuad (P3'.gateFun t))
    (hDp_mem : f2Deriv (fin256ToVec p) det3_rk2_a1 ∈ wireSpan P3' 3)
    (hDq_mem : f2Deriv (fin256ToVec q) det3_rk2_a1 ∈ wireSpan P3' 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3' 3) (hL₃ : L₃ ∈ wireSpan P3' 3) (hR₃ : R₃ ∈ wireSpan P3' 3)
    (hL₄ : L₄ ∈ wireSpan P3' 3) (hR₄ : R₄ ∈ wireSpan P3' 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  rcases three_gate_all_quad_span3 P3' (hq_gate 0) (hq_gate 1) (hq_gate 2) with
    ⟨C₀, C₁, C₂, hC0q, hC1q, hC2q, hcr0, hcr1, hcr2, hcspan, _⟩
  rcases hcspan _ hDp_mem with ⟨x₀, x₁, x₂, hpmp⟩
  rcases hcspan _ hDq_mem with ⟨y₀, y₁, y₂, hpmq⟩
  have hge4_all : 4 ≤ quadRank (f2Deriv (fin256ToVec p) det3_rk2_a1) ∧
      4 ≤ quadRank (f2Deriv (fin256ToVec q) det3_rk2_a1) ∧
      4 ≤ (polarMat (f2Deriv (fin256ToVec p) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec q) det3_rk2_a1)).rank := by
    have hpf_pair : ∀ (a b : Fin 256) (i j k l : Fin 8),
        (xor (xor (and (xor (rk2DerivPolarBool a i j) (rk2DerivPolarBool b i j))
                       (xor (rk2DerivPolarBool a k l) (rk2DerivPolarBool b k l)))
                  (and (xor (rk2DerivPolarBool a i k) (rk2DerivPolarBool b i k))
                       (xor (rk2DerivPolarBool a j l) (rk2DerivPolarBool b j l))))
             (and (xor (rk2DerivPolarBool a i l) (rk2DerivPolarBool b i l))
                  (xor (rk2DerivPolarBool a j k) (rk2DerivPolarBool b j k))) = true) →
        4 ≤ (polarMat (f2Deriv (fin256ToVec a) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec b) det3_rk2_a1)).rank := by
      intro a b i j k l hdec
      refine pf4_eq_one_imp_rank_ge_4 _
        (fun t => by simp [Matrix.add_apply, polarMat, polarForm_self])
        (fun t s => by simp [Matrix.add_apply, polarMat, polarForm_symm]) i j k l ?_
      simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, ← boolToZ2_xor, ← boolToZ2_and, hdec]; rfl
    have hpf1 : ∀ (a : Fin 256) (i j k l : Fin 8),
        (xor (xor (and (rk2DerivPolarBool a i j) (rk2DerivPolarBool a k l))
                  (and (rk2DerivPolarBool a i k) (rk2DerivPolarBool a j l)))
             (and (rk2DerivPolarBool a i l) (rk2DerivPolarBool a j k)) = true) →
        4 ≤ quadRank (f2Deriv (fin256ToVec a) det3_rk2_a1) := by
      intro a i j k l hdec
      refine pf4_eq_one_imp_rank_ge_4 _ (fun t => polarForm_self _ _) (fun t s => polarForm_symm _ _ _) i j k l ?_
      simp only [pf4, rk2_polarMat_eq_bool, ← boolToZ2_and, ← boolToZ2_xor, hdec]; rfl
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hpf1 2 3 4 5 7 (by decide), hpf1 4 0 3 5 6 (by decide), hpf_pair 2 4 0 3 5 7 (by decide)⟩
    · exact ⟨hpf1 2 3 4 5 7 (by decide), hpf1 68 0 2 3 4 (by decide), hpf_pair 2 68 0 2 3 7 (by decide)⟩
    · exact ⟨hpf1 4 0 3 5 6 (by decide), hpf1 130 3 4 5 7 (by decide), hpf_pair 4 130 0 3 5 7 (by decide)⟩
    · exact ⟨hpf1 4 0 3 5 6 (by decide), hpf1 16 0 1 5 6 (by decide), hpf_pair 4 16 0 3 5 6 (by decide)⟩
    · exact ⟨hpf1 48 0 1 2 4 (by decide), hpf1 68 0 2 3 4 (by decide), hpf_pair 48 68 0 1 2 4 (by decide)⟩
  rcases rank4_pair_middle_wedge hge4_all.1 hge4_all.2.1 hge4_all.2.2 hcr0 hcr1 hcr2
    ⟨x₀, x₁, x₂, hpmp⟩ ⟨y₀, y₁, y₂, hpmq⟩ with ⟨W, hWmem, _, _, _, hAW, _, hWrange, hWspan⟩
  have hWq : ∃ B : BFun 8, IsQuad B ∧ W = polarMat B := by
    rcases hWmem with rfl | rfl | rfl
    · exact ⟨C₀, hC0q, rfl⟩
    · exact ⟨C₁, hC1q, rfl⟩
    · exact ⟨C₂, hC2q, rfl⟩
  rcases hWq with ⟨Bw, hBwq, rfl⟩
  -- Helper: Cartan subspace kill on `ι(b, d, i) = ![0, b, 0, d, 0, 0, 0, i]` when `D_p, D_q` kill `{1,3,7}`!
  have hkill_bdi : (∀ v ∈ LinearMap.range (polarMat Bw).mulVecLin, v 1 = 0 ∧ v 3 = 0 ∧ v 7 = 0) →
      (∀ i j : Fin 8, (i = 1 ∨ i = 3 ∨ i = 7) → (j = 1 ∨ j = 3 ∨ j = 7) →
        rk2DerivPolarBool p i j = false ∧ rk2DerivPolarBool q i j = false) → False := by
    intro hBzero hPQzero
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, v 0, 0, v 1, 0, 0, 0, v 2]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    have hvan : ∀ i j : Fin 8, (i = 1 ∨ i = 3 ∨ i = 7) → (j = 1 ∨ j = 3 ∨ j = 7) →
        polarMat Bw i j = 0 ∧
        (polarMat (f2Deriv (fin256ToVec p) det3_rk2_a1) + polarMat Bw) i j = 0 ∧
        (polarMat (f2Deriv (fin256ToVec q) det3_rk2_a1) + polarMat Bw) i j = 0 := by
      intro i j hi hj
      have hB0 : polarMat Bw i j = 0 := by
        have hv := hBzero ((polarMat Bw).mulVecLin (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
        have hent : ((polarMat Bw).mulVecLin (Pi.single j 1)) i = polarMat Bw i j := by
          simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
        rw [← hent]
        rcases hi with rfl | rfl | rfl
        · exact hv.1
        · exact hv.2.1
        · exact hv.2.2
      have ⟨hp0, hq0⟩ := hPQzero i j hi hj
      refine ⟨hB0, ?_, ?_⟩
      · simp [Matrix.add_apply, rk2_polarMat_eq_bool, hp0, hB0, boolToZ2]
      · simp [Matrix.add_apply, rk2_polarMat_eq_bool, hq0, hB0, boolToZ2]
    have hws_aff : ∀ Q ∈ wireSpan P3' 3, IsAffine (fun v => Q (ι v)) := by
      intro Q hQm
      have hQq : IsQuad Q := by
        rw [wireSpan_mem_iff_exists_comb] at hQm
        rcases hQm with ⟨a', c', ha', _, rfl⟩
        rw [Fin.sum_univ_three]
        exact isQuad_add (isQuad_of_isAffine ha')
          (isQuad_add (isQuad_add (isQuad_smul _ (hq_gate 0)) (isQuad_smul _ (hq_gate 1))) (isQuad_smul _ (hq_gate 2)))
      rw [isAffine_iff_isQuad_polarMat_zero]
      refine ⟨by simpa using isQuad_comp_affine 0 ι hQq, ?_⟩
      rcases hcspan Q hQm with ⟨c0, c1, c2, hpmQ⟩
      rcases hWspan c0 c1 c2 with ⟨d0, d1, d2, hdQ⟩
      have hpmQ' := hpmQ.trans hdQ
      ext a b
      have hcomp := polarMat_comp_affine 0 ι hQq
      simp only [zero_add] at hcomp
      rw [hcomp, hpmQ']
      have hι_idx : ∀ k : Fin 3, ∃ idx : Fin 8, (idx = 1 ∨ idx = 3 ∨ idx = 7) ∧
          ι (Pi.single k 1) = Pi.single idx 1 := fun k => by
        fin_cases k
        · exact ⟨1, Or.inl rfl, by ext t; fin_cases t <;> decide⟩
        · exact ⟨3, Or.inr (Or.inl rfl), by ext t; fin_cases t <;> decide⟩
        · exact ⟨7, Or.inr (Or.inr rfl), by ext t; fin_cases t <;> decide⟩
      rcases hι_idx a with ⟨ia, hia, hia_eq⟩
      rcases hι_idx b with ⟨ib, hib, hib_eq⟩
      have hmul : ∀ M : Matrix (Fin 8) (Fin 8) (ZMod 2),
          ((linMat ι)ᵀ * M * linMat ι) a b = M ia ib := fun M => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat]
        have h1 : ∀ r : Fin 8, ι (Pi.single a 1) r = if r = ia then 1 else 0 := fun r => by
          rw [hia_eq]; simp [Pi.single_apply]
        have h2 : ∀ r : Fin 8, ι (Pi.single b 1) r = if r = ib then 1 else 0 := fun r => by
          rw [hib_eq]; simp [Pi.single_apply]
        simp only [h1, h2]
        rw [Finset.sum_eq_single ib]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single ia]
          · simp
          · intro r _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul]
      have ⟨hv0, hv1, hv2⟩ := hvan ia ib hia hib
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hv1 hv2 ⊢
      rw [hv0, add_zero] at hv1 hv2
      simp [hv0, hv1, hv2]
    have htr_q : IsQuad (fun v : Vec 3 => det3_rk2_a1 (ι v)) := by
      have hcomp_eq : (fun v : Vec 3 => det3_rk2_a1 (ι v)) =
          (fun v => Q₀ (ι v)) + (fun v => L₃ (ι v)) * (fun v => R₃ (ι v)) +
          (fun v => L₄ (ι v)) * (fun v => R₄ (ι v)) := by ext v; rw [hfeq]; rfl
      rw [hcomp_eq]
      exact isQuad_add (isQuad_add (isQuad_of_isAffine (hws_aff _ hQ₀))
        (isAffine_mul_isQuad (hws_aff _ hL₃) (hws_aff _ hR₃)))
        (isAffine_mul_isQuad (hws_aff _ hL₄) (hws_aff _ hR₄))
    have h0 := congr_fun (htr_q ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
    have h1 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1 := by
      simp [f2Deriv, det3_rk2_a1, ι]
    rw [h1] at h0; exact one_ne_zero h0
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (2, 4): im(D_2) ∩ im(D_4) ≤ span {e_3, e_5}, pf4(D_2 + e_3 ∧ e_5)(3,4,5,7) = 1!
    have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
        Submodule.span (ZMod 2) ({Pi.single (3 : Fin 8) (1 : ZMod 2), Pi.single 5 1} : Set (Vec 8)) := by
      intro v hv
      have h2_0 : ∀ i : Fin 8, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → v i = 0 := by
        rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → ∀ j : Fin 8, rk2DerivPolarBool 2 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      have h4_0 : ∀ i : Fin 8, (i = 4 ∨ i = 7) → v i = 0 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 4 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      rw [Submodule.mem_span_pair]; refine ⟨v 3, v 5, ?_⟩
      ext i; fin_cases i <;> simp [h2_0, h4_0]
    rcases alt_matrix_range_le_span2 hBwq (Pi.single 3 1) (Pi.single 5 1) (Pi.single 3 1) (Pi.single 5 1)
        (by decide) (by decide) (by decide) (by decide) hle_sp with h0 | hw
    · rw [h0, add_zero] at hAW; have := hge4_all.1; unfold quadRank at this; omega
    · rw [hw] at hAW
      have h4 : 4 ≤ (polarMat (f2Deriv (fin256ToVec 2) det3_rk2_a1) +
          wedgeMat (Pi.single 3 1) (Pi.single 5 1)).rank := by
        refine pf4_eq_one_imp_rank_ge_4 _
          (fun a => by simp only [Matrix.add_apply, polarMat, polarForm_self, zero_add, wedgeMat]; fin_cases a <;> decide)
          (fun a b => by simp [Matrix.add_apply, polarMat, polarForm_symm, wedgeMat, mul_comm, add_comm])
          3 4 5 7 ?_
        simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, wedgeMat, Pi.single_apply]; decide
      omega
  · -- (2, 68): im(D_2) ∩ im(D_68) ≤ span {e_3, e_4 + e_5}, pf4(D_2 + e_3 ∧ (e_4+e_5))(3,4,5,7) = 1!
    let u3 : Vec 8 := Pi.single 3 1
    let v45 : Vec 8 := Pi.single 4 1 + Pi.single 5 1
    have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
        Submodule.span (ZMod 2) ({u3, v45} : Set (Vec 8)) := by
      intro v hv
      have h2_0 : ∀ i : Fin 8, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → v i = 0 := by
        rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → ∀ j : Fin 8, rk2DerivPolarBool 2 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      have h68_7 : v 7 = 0 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ j : Fin 8, rk2DerivPolarBool 68 7 j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec j]; simp [boolToZ2]
      have h68_45 : v 4 = v 5 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ j : Fin 8, rk2DerivPolarBool 68 4 j = rk2DerivPolarBool 68 5 j := by decide
        exact Finset.sum_congr rfl fun j _ => by rw [hdec j]
      rw [Submodule.mem_span_pair]; refine ⟨v 3, v 4, ?_⟩
      ext i; fin_cases i <;> simp [u3, v45, h2_0, h68_7, h68_45]
    rcases alt_matrix_range_le_span2 hBwq u3 v45 (Pi.single 3 1) (Pi.single 4 1)
        (by decide) (by decide) (by decide) (by decide) hle_sp with h0 | hw
    · rw [h0, add_zero] at hAW; have := hge4_all.1; unfold quadRank at this; omega
    · rw [hw] at hAW
      have h4 : 4 ≤ (polarMat (f2Deriv (fin256ToVec 2) det3_rk2_a1) + wedgeMat u3 v45).rank := by
        refine pf4_eq_one_imp_rank_ge_4 _
          (fun a => by simp only [Matrix.add_apply, polarMat, polarForm_self, zero_add, wedgeMat, u3, v45]; fin_cases a <;> decide)
          (fun a b => by simp [Matrix.add_apply, polarMat, polarForm_symm, wedgeMat, mul_comm, add_comm])
          3 4 5 7 ?_
        simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, wedgeMat, u3, v45, Pi.add_apply, Pi.single_apply]; decide
      omega
  · -- (4, 130): im(D_4) ∩ im(D_130) ≤ span {e_3, e_5}, pf4(D_4 + e_3 ∧ e_5)(0,3,5,6) = 1!
    have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
        Submodule.span (ZMod 2) ({Pi.single (3 : Fin 8) (1 : ZMod 2), Pi.single 5 1} : Set (Vec 8)) := by
      intro v hv
      have h4_0 : ∀ i : Fin 8, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 7) → v i = 0 := by
        rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      have h130_0 : ∀ i : Fin 8, (i = 0 ∨ i = 6) → v i = 0 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 6) → ∀ j : Fin 8, rk2DerivPolarBool 130 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      rw [Submodule.mem_span_pair]; refine ⟨v 3, v 5, ?_⟩
      ext i; fin_cases i <;> simp [h4_0, h130_0]
    rcases alt_matrix_range_le_span2 hBwq (Pi.single 3 1) (Pi.single 5 1) (Pi.single 3 1) (Pi.single 5 1)
        (by decide) (by decide) (by decide) (by decide) hle_sp with h0 | hw
    · rw [h0, add_zero] at hAW; have := hge4_all.1; unfold quadRank at this; omega
    · rw [hw] at hAW
      have h4 : 4 ≤ (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) +
          wedgeMat (Pi.single 3 1) (Pi.single 5 1)).rank := by
        refine pf4_eq_one_imp_rank_ge_4 _
          (fun a => by simp only [Matrix.add_apply, polarMat, polarForm_self, zero_add, wedgeMat]; fin_cases a <;> decide)
          (fun a b => by simp [Matrix.add_apply, polarMat, polarForm_symm, wedgeMat, mul_comm, add_comm])
          0 3 5 6 ?_
        simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, wedgeMat, Pi.single_apply]; decide
      omega
  · -- (4, 16): Cartan subspace kill on `ι(b, d, i)`!
    refine hkill_bdi (fun v hv => ?_) (by decide)
    have h4_17 : v 1 = 0 ∧ v 7 = 0 := by
      rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ i : Fin 8, (i = 1 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
      refine ⟨?_, ?_⟩ <;> (simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool];
        exact Finset.sum_eq_zero fun j _ => by rw [hdec _ (by simp) j]; simp [boolToZ2])
    have h16_3 : v 3 = 0 := by
      rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ j : Fin 8, rk2DerivPolarBool 16 3 j = false := by decide
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
      exact Finset.sum_eq_zero fun j _ => by rw [hdec j]; simp [boolToZ2]
    exact ⟨h4_17.1, h16_3, h4_17.2⟩
  · -- (48, 68): Cartan subspace kill on `ι(b, d, i)`!
    refine hkill_bdi (fun v hv => ?_) (by decide)
    have h48_37 : v 3 = 0 ∧ v 7 = 0 := by
      rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ i : Fin 8, (i = 3 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 48 i j = false := by decide
      refine ⟨?_, ?_⟩ <;> (simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool];
        exact Finset.sum_eq_zero fun j _ => by rw [hdec _ (by simp) j]; simp [boolToZ2])
    have h68_1 : v 1 = 0 := by
      rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ j : Fin 8, rk2DerivPolarBool 68 1 j = false := by decide
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
      exact Finset.sum_eq_zero fun j _ => by rw [hdec j]; simp [boolToZ2]
    exact ⟨h68_1, h48_37.1, h48_37.2⟩

/-- Complete refutation of Case A on `det3_rk2_a1` when `fin256ToVec 128 ∉ {h₁, h₂, h₁ + h₂}`! -/
private lemma rk2_caseA_444_kill (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8)
    (hh1ne : h₁ ≠ 0) (hh2ne : h₂ ≠ 0) (hh12ne : h₁ ≠ h₂)
    (h1ne128 : h₁ ≠ fin256ToVec 128) (h2ne128 : h₂ ≠ fin256ToVec 128) (h12ne128 : h₁ + h₂ ≠ fin256ToVec 128)
    (hinv : ∀ t : Fin 3, Invariant (P3.gateFun t) h₁ ∧ Invariant (P3.gateFun t) h₂)
    (hD1_mem : f2Deriv h₁ det3_rk2_a1 ∈ wireSpan P3 3)
    (hD2_mem : f2Deriv h₂ det3_rk2_a1 ∈ wireSpan P3 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3 3) (hL₃ : L₃ ∈ wireSpan P3 3) (hR₃ : R₃ ∈ wireSpan P3 3)
    (hL₄ : L₄ ∈ wireSpan P3 3) (hR₄ : R₄ ∈ wireSpan P3 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  have hh12_ne0 : h₁ + h₂ ≠ 0 := by
    intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
      _ = h₂ := by rw [h, zero_add]
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).2) hD1_mem with ⟨c12, hc12⟩
  have hD12_eq : f2Deriv (h₁ + h₂) det3_rk2_a1 = f2Deriv h₁ det3_rk2_a1 + f2Deriv h₂ det3_rk2_a1 + fun _ => c12 := by
    ext x; rw [f2Deriv_add_dir, f2Deriv_comm h₁ h₂, hc12]; rfl
  have hD12_mem : f2Deriv (h₁ + h₂) det3_rk2_a1 ∈ wireSpan P3 3 := by
    rw [hD12_eq]; exact Submodule.add_mem _ (Submodule.add_mem _ hD1_mem hD2_mem) (Submodule.mem_sup_left (isAffine_const _))
  have h4_sum : 4 ≤ quadRank (f2Deriv h₁ det3_rk2_a1 + f2Deriv h₂ det3_rk2_a1) := by
    have h4 := rk2_all_deriv_ne_128_rank_ge_4 (h₁ + h₂) hh12_ne0 h12ne128
    rwa [hD12_eq, quadRank_add_affine _ _ (isAffine_const c12)] at h4
  have hallq := three_gate_all_quad_of_rk4_pair P3 hD1_mem hD2_mem
    (isCubic_det3_rk2_a1 h₁) (isCubic_det3_rk2_a1 h₂)
    (rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne h1ne128)
    (rk2_all_deriv_ne_128_rank_ge_4 h₂ hh2ne h2ne128) h4_sum
  rcases three_gate_all_quad_span3 P3 hallq.1 hallq.2.1 hallq.2.2 with
    ⟨B₀, B₁, B₂, _, _, _, hr0, hr1, hr2, hspan3, _⟩
  rcases hspan3 _ hD1_mem with ⟨a₀, a₁, a₂, hpm1⟩
  rcases hspan3 _ hD2_mem with ⟨b₀, b₁, b₂, hpm2⟩
  rcases rank4_pair_middle_wedge (rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne h1ne128)
    (rk2_all_deriv_ne_128_rank_ge_4 h₂ hh2ne h2ne128) (by simpa [quadRank, polarMat_add] using h4_sum)
    hr0 hr1 hr2 ⟨a₀, a₁, a₂, hpm1⟩ ⟨b₀, b₁, b₂, hpm2⟩ with ⟨_, _, hle4_1, hle4_2, hle4_12, _, _, _, _⟩
  have hrep_rk4 : ∀ m : Fin 256, m ≠ 0 → m ≠ 128 →
      quadRank (f2Deriv (fin256ToVec m) det3_rk2_a1) ≤ 4 →
      rk2IsRk4Orb m = true := by
    intro m hm hm128 hle
    have hqr : quadRank (f2Deriv (fin256ToVec (rk2DirWordFin (rk2NormWord m) m)) det3_rk2_a1) =
        quadRank (f2Deriv (fin256ToVec m) det3_rk2_a1) := by
      rw [← rk2WordLin_fin256ToVec]; exact rk2_quadRank_transport (rk2NormWord m) (fin256ToVec m)
    have hne128 : rk2DirWordFin (rk2NormWord m) m ≠ 128 := by
      intro h128; apply hm128
      have h1 : rk2WordLin (rk2NormWord m) (fin256ToVec m) = rk2WordLin (rk2NormWord m) (fin256ToVec 128) := by
        rw [rk2WordLin_fin256ToVec, rk2WordLin_fin256ToVec, h128, rk2DirWordFin_fix_128]
      have h2 := congrArg (rk2WordLin (rk2NormWord m).reverse) h1
      rw [rk2WordLin_inv, rk2WordLin_inv] at h2
      rw [← vecToFin256_fin256ToVec m, h2, vecToFin256_fin256ToVec]
    dsimp only [rk2IsRk4Orb]; rw [rk2_is_rk4_rep_dec]
    rcases rk2NormWord_spec m hm with h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inl h); omega
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inl h)); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inl h))); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inl h)))); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))); omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact (hne128 h).elim
  -- Helper: transport Case A along any word `u` and kill any canonical pair `(p, q)` (on ANY basis of `{h₁, h₂, h₁+h₂}`)!
  have hKillSub : ∀ (u : List (Fin 5)) (a b : Vec 8) (p q : Fin 256),
      f2Deriv a det3_rk2_a1 ∈ wireSpan P3 3 → f2Deriv b det3_rk2_a1 ∈ wireSpan P3 3 →
      rk2WordLin u a = fin256ToVec p → rk2WordLin u b = fin256ToVec q →
      ((p = 2 ∧ q = 4) ∨ (p = 2 ∧ q = 68) ∨ (p = 4 ∧ q = 130) ∨ (p = 4 ∧ q = 16) ∨ (p = 48 ∧ q = 68)) →
      False := by
    intro u a b p q hDa hDb ha hb hpq
    let P3' := P3.substAffine (rk2WordShift u.reverse) (rk2WordLin u.reverse)
    have hws_tr : ∀ g ∈ wireSpan P3 3, (fun y => g (rk2WordAff u.reverse y)) ∈ wireSpan P3' 3 := by
      intro g hg
      have h1 := P3.substAffine_wireSpan (rk2WordShift u.reverse) (rk2WordLin u.reverse) hg
      have heq : (fun y => g (rk2WordShift u.reverse + rk2WordLin u.reverse y)) =
          fun y => g (rk2WordAff u.reverse y) := funext fun y => by rw [rk2WordAff_eq]
      rwa [heq] at h1
    have hq_gate : ∀ t : Fin 3, IsQuad (P3'.gateFun t) := fun t => by
      have hgt : P3'.gateFun t = fun y => P3.gateFun t (rk2WordShift u.reverse + rk2WordLin u.reverse y) := by
        ext y; simp [P3', MCProgram.gateFun, P3.substAffine_allWires_gate]
      rw [hgt]; fin_cases t
      · exact isQuad_comp_affine _ _ hallq.1
      · exact isQuad_comp_affine _ _ hallq.2.1
      · exact isQuad_comp_affine _ _ hallq.2.2
    refine rk2_caseA_444_canon_kill P3' p q hpq hq_gate
      (by rw [← ha, rk2_f2Deriv_transport u a]; exact hws_tr _ hDa)
      (by rw [← hb, rk2_f2Deriv_transport u b]; exact hws_tr _ hDb)
      (fun y => Q₀ (rk2WordAff u.reverse y)) (fun y => L₃ (rk2WordAff u.reverse y))
      (fun y => R₃ (rk2WordAff u.reverse y)) (fun y => L₄ (rk2WordAff u.reverse y))
      (fun y => R₄ (rk2WordAff u.reverse y))
      (hws_tr _ hQ₀) (hws_tr _ hL₃) (hws_tr _ hR₃) (hws_tr _ hL₄) (hws_tr _ hR₄) ?_
    ext y; rw [← rk2WordAff_preserves u.reverse y, hfeq]; rfl
  let m1 := vecToFin256 h₁
  have hm1 : m1 ≠ 0 := fun h0 => hh1ne ((vecToFin256_eq_zero_iff h₁).mp h0)
  have hm1_128 : m1 ≠ 128 := fun h => h1ne128 (by rw [← fin256ToVec_vecToFin256 h₁]; exact congrArg fin256ToVec h)
  let w := rk2NormWord m1
  let r1 := rk2DirWordFin w m1
  let r2 := rk2DirWordFin w (vecToFin256 h₂)
  have hr1_v : rk2WordLin w h₁ = fin256ToVec r1 := by simp [r1, m1, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have hr2_v : rk2WordLin w h₂ = fin256ToVec r2 := by simp [r2, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have hr12_v : rk2WordLin w (h₁ + h₂) = fin256ToVec (fin256Xor r1 r2) := by
    rw [map_add, hr1_v, hr2_v, fin256ToVec_xor]
  have hr2_ne0 : r2 ≠ 0 := by
    intro h0; apply hh2ne
    have h1 : rk2WordLin w h₂ = 0 := by rw [hr2_v, h0]; ext i; fin_cases i <;> decide
    rw [← rk2WordLin_inv w h₂, h1, map_zero]
  have hr2_ne1 : r2 ≠ r1 := by
    intro heq; apply hh12ne
    have h1 : rk2WordLin w h₁ = rk2WordLin w h₂ := by rw [hr1_v, hr2_v, heq]
    rw [← rk2WordLin_inv w h₁, ← rk2WordLin_inv w h₂, h1]
  have hr2_ne128 : r2 ≠ 128 := by
    intro h128; apply h2ne128
    have h1 : rk2WordLin w h₂ = rk2WordLin w (fin256ToVec 128) := by
      rw [hr2_v, h128, rk2WordLin_fin256ToVec, rk2DirWordFin_fix_128]
    rw [← rk2WordLin_inv w h₂, h1, rk2WordLin_inv]
  have hr12_ne0 : fin256Xor r1 r2 ≠ 0 := by
    intro h0; apply hh12_ne0
    have h1 : rk2WordLin w (h₁ + h₂) = 0 := by rw [hr12_v, h0]; ext i; fin_cases i <;> decide
    rw [← rk2WordLin_inv w (h₁ + h₂), h1, map_zero]
  have hr12_ne128 : fin256Xor r1 r2 ≠ 128 := by
    intro h128; apply h12ne128
    have h1 : rk2WordLin w (h₁ + h₂) = rk2WordLin w (fin256ToVec 128) := by
      rw [hr12_v, h128, rk2WordLin_fin256ToVec, rk2DirWordFin_fix_128]
    rw [← rk2WordLin_inv w (h₁ + h₂), h1, rk2WordLin_inv]
  have hr1_orb : r1 = 1 ∨ r1 = 2 ∨ r1 = 4 ∨ r1 = 48 ∨ r1 = 56 :=
    (rk2_is_rk4_rep_dec r1).mp (hrep_rk4 m1 hm1 hm1_128 (by simpa [m1, fin256ToVec_vecToFin256] using hle4_1))
  have hr2_orb : rk2IsRk4Orb r2 = true :=
    hrep_rk4 r2 hr2_ne0 hr2_ne128 (by rw [← hr2_v, rk2_quadRank_transport]; exact hle4_2)
  have hr12_orb : rk2IsRk4Orb (fin256Xor r1 r2) = true := by
    refine hrep_rk4 (fin256Xor r1 r2) hr12_ne0 hr12_ne128 ?_
    rw [← hr12_v, rk2_quadRank_transport, hD12_eq, quadRank_add_affine _ _ (isAffine_const c12)]
    simpa [quadRank, polarMat_add] using hle4_12
  have hD12_bool : rk2SecondDerivConst r1.val r2.val (c12 == 1) = true := by
    rw [rk2SecondDerivConst, List.all_eq_true]
    intro x hx
    have hlt : x < 256 := by simp_all [List.mem_cons]
    have htr : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) = c12 := by
      rw [← hr1_v, ← hr2_v, rk2_f2Deriv_transport w h₁]
      have h1 : f2Deriv (rk2WordLin w h₂) (fun z => f2Deriv h₁ det3_rk2_a1 (rk2WordAff w.reverse z)) (fin256ToVec ⟨x, hlt⟩) =
          f2Deriv h₂ (f2Deriv h₁ det3_rk2_a1) (rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩)) := by
        simp only [f2Deriv]
        have hadd : rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩ + rk2WordLin w h₂) =
            rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩) + h₂ := by
          rw [rk2WordAff_eq, rk2WordAff_eq, map_add, rk2WordLin_inv, add_assoc]
        rw [hadd]
      rw [h1, hc12]
    have h1 : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) =
        boolToZ2 (xor (rk2DerivBool r1.val (x ^^^ r2.val)) (rk2DerivBool r1.val x)) := by
      change f2Deriv (fin256ToVec r1) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) +
             f2Deriv (fin256ToVec r1) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩) = _
      have hadd : vecToFin256 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) = fin256Xor ⟨x, hlt⟩ r2 := by
        rw [← fin256ToVec_xor, vecToFin256_fin256ToVec]
      rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec,
        boolToZ2_xor]; rfl
    rw [h1, zmod2_eq_boolToZ2 c12] at htr
    simp only [beq_iff_eq]
    cases hL : xor (rk2DerivBool r1.val (x ^^^ r2.val)) (rk2DerivBool r1.val x) <;>
      cases hR : (c12 == 1) <;> simp_all [boolToZ2]
  -- Dispatch on `c12 = 0` vs `c12 = 1`!
  have hMapPair : ∀ (s : List (Fin 5)) (p q : Fin 256),
      ((p = 2 ∧ q = 4) ∨ (p = 2 ∧ q = 68) ∨ (p = 4 ∧ q = 130) ∨ (p = 4 ∧ q = 16) ∨ (p = 48 ∧ q = 68)) →
      ((rk2DirWordFin s r1 = p ∧ rk2DirWordFin s r2 = q) ∨
       (rk2DirWordFin s r1 = p ∧ rk2DirWordFin s (fin256Xor r1 r2) = q) ∨
       (rk2DirWordFin s r2 = p ∧ rk2DirWordFin s r1 = q) ∨
       (rk2DirWordFin s r2 = p ∧ rk2DirWordFin s (fin256Xor r1 r2) = q) ∨
       (rk2DirWordFin s (fin256Xor r1 r2) = p ∧ rk2DirWordFin s r1 = q) ∨
       (rk2DirWordFin s (fin256Xor r1 r2) = p ∧ rk2DirWordFin s r2 = q)) → False := by
    intro s p q hpq hcases
    have hl1 : rk2WordLin (w ++ s) h₁ = fin256ToVec (rk2DirWordFin s r1) := by
      rw [rk2WordLin_append, hr1_v, rk2WordLin_fin256ToVec]
    have hl2 : rk2WordLin (w ++ s) h₂ = fin256ToVec (rk2DirWordFin s r2) := by
      rw [rk2WordLin_append, hr2_v, rk2WordLin_fin256ToVec]
    have hl12 : rk2WordLin (w ++ s) (h₁ + h₂) = fin256ToVec (rk2DirWordFin s (fin256Xor r1 r2)) := by
      rw [rk2WordLin_append, hr12_v, rk2WordLin_fin256ToVec]
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hKillSub (w ++ s) h₁ h₂ p q hD1_mem hD2_mem (by rw [hl1, hA]) (by rw [hl2, hB]) hpq
    · exact hKillSub (w ++ s) h₁ (h₁ + h₂) p q hD1_mem hD12_mem (by rw [hl1, hA]) (by rw [hl12, hB]) hpq
    · exact hKillSub (w ++ s) h₂ h₁ p q hD2_mem hD1_mem (by rw [hl2, hA]) (by rw [hl1, hB]) hpq
    · exact hKillSub (w ++ s) h₂ (h₁ + h₂) p q hD2_mem hD12_mem (by rw [hl2, hA]) (by rw [hl12, hB]) hpq
    · exact hKillSub (w ++ s) (h₁ + h₂) h₁ p q hD12_mem hD1_mem (by rw [hl12, hA]) (by rw [hl1, hB]) hpq
    · exact hKillSub (w ++ s) (h₁ + h₂) h₂ p q hD12_mem hD2_mem (by rw [hl12, hA]) (by rw [hl2, hB]) hpq
  rcases zmod2_eq_zero_or_one c12 with hc0 | hc1
  · have hD0 : rk2SecondDerivConst r1.val r2.val false = true := by
      have h01 : ((0 : ZMod 2) == 1) = false := by decide
      simpa [hc0, h01] using hD12_bool
    rcases hr1_orb with hr1 | hr1 | hr1 | hr1 | hr1
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      exact rk2_rk4_c0_h1_1 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_2 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h | h | h
      · exact hMapPair [] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by rw [hr1]; decide, by rw [hr1, h]; decide⟩))
      · exact hMapPair [0, 4] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [0, 4] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by rw [hr1]; decide, by rw [hr1, h]; decide⟩))
      · exact hMapPair [] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨by rw [hr1]; decide, by rw [hr1, h]; decide⟩))
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_4 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h | h | h | h | h
      · exact hMapPair [] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [0, 3, 0] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [1] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [0, 3, 0] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [0, 2, 0] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [2, 1, 2] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_48 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
      · exact hMapPair [3, 0, 2] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
      · exact hMapPair [3, 0, 2] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_56 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h | h | h
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1, h]; decide⟩))))
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hr1, h]; decide, by rw [h]; decide⟩)))))
      · exact hMapPair [3, 0, 2] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [0, 2, 0, 3, 4] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
      · exact hMapPair [0, 2, 0, 3, 4] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [3, 0, 2] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
  · have hD1 : rk2SecondDerivConst r1.val r2.val true = true := by simpa [hc1] using hD12_bool
    have hr1_48 : r1 = 48 := by
      have hkill : ∀ rr : Fin 256, rr ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 56, 128] : List (Fin 256)) → r1 ≠ rr := by
        intro rr hrr heq; rw [heq] at hD1
        have := rk2_c1_only_47_48 rr hrr r2; rw [this] at hD1; exact Bool.noConfusion hD1
      rcases hr1_orb with h | h | h | h | h
      · exact (hkill 1 (by simp) h).elim
      · exact (hkill 2 (by simp) h).elim
      · exact (hkill 4 (by simp) h).elim
      · exact h
      · exact (hkill 56 (by simp) h).elim
    rw [hr1_48] at hD1 hr2_ne1 hr12_orb
    rcases rk2_rk4_c1_h1_48 r2 hr2_ne0 hr2_ne1 hD1 hr2_orb hr12_orb with h | h | h | h
    · exact hMapPair [] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)
    · exact hMapPair [0, 1, 0] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)
    · exact hMapPair [2] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)
    · exact hMapPair [0, 1, 0, 2] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)

/-- Helper: if every gate of `P3'` is affine on a linear subspace `ι : Vec 3 →ₗ Vec 8` and
`det3_rk2_a1 = Q₀ + L₃*R₃ + L₄*R₄` with `Q₀, L₃, R₃, L₄, R₄ ∈ wireSpan P3' 3`, then `det3_rk2_a1 ∘ ι` is quadratic! -/
private lemma rk2_caseA_subspace_contradict (P3' : MCProgram 8 3) (ι : Vec 3 →ₗ[ZMod 2] Vec 8)
    (hgate_aff : ∀ t : Fin 3, IsAffine (fun v => P3'.gateFun t (ι v)))
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3' 3) (hL₃ : L₃ ∈ wireSpan P3' 3) (hR₃ : R₃ ∈ wireSpan P3' 3)
    (hL₄ : L₄ ∈ wireSpan P3' 3) (hR₄ : R₄ ∈ wireSpan P3' 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄)
    (h3 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1) :
    False := by
  have hws_aff : ∀ Q ∈ wireSpan P3' 3, IsAffine (fun v => Q (ι v)) := by
    intro Q hQm; rw [wireSpan_mem_iff_exists_comb] at hQm
    rcases hQm with ⟨a0, c', ⟨c0, w0, hw0⟩, _, hQeq⟩
    have ha0 : a0 = fun x => c0 + w0 ⬝ᵥ x := funext hw0
    subst ha0; rw [hQeq]
    have haff0 : IsAffine (fun v => (c0 + w0 ⬝ᵥ ι v)) := by
      refine ⟨c0, (linMat ι)ᵀ.mulVec w0, fun v => ?_⟩
      congr 1
      have hlin : ι v = (linMat ι).mulVec v := by
        have hv : v = ∑ j : Fin 3, v j • Pi.single j 1 := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        ext i; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, linMat]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hlin, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hcomp : (fun v => ((fun x => c0 + w0 ⬝ᵥ x) + ∑ t : Fin 3, c' t • P3'.gateFun t) (ι v)) =
        (fun v => c0 + w0 ⬝ᵥ ι v) + c' 0 • (fun v => P3'.gateFun 0 (ι v)) +
        c' 1 • (fun v => P3'.gateFun 1 (ι v)) + c' 2 • (fun v => P3'.gateFun 2 (ι v)) := by
      ext v; simp [Fin.sum_univ_three, add_assoc]
    rw [show (fun v => ((fun x => c0 + w0 ⬝ᵥ x) + ∑ t : Fin 3, c' t • P3'.gateFun t) (ι v)) =
        (fun v => c0 + w0 ⬝ᵥ ι v) + c' 0 • (fun v => P3'.gateFun 0 (ι v)) +
        c' 1 • (fun v => P3'.gateFun 1 (ι v)) + c' 2 • (fun v => P3'.gateFun 2 (ι v)) from hcomp]
    exact isAffine_add (isAffine_add (isAffine_add haff0 (isAffine_smul _ (hgate_aff 0)))
      (isAffine_smul _ (hgate_aff 1))) (isAffine_smul _ (hgate_aff 2))
  have htr_q : IsQuad (fun v : Vec 3 => det3_rk2_a1 (ι v)) := by
    have hcomp_eq : (fun v : Vec 3 => det3_rk2_a1 (ι v)) =
        (fun v => Q₀ (ι v)) + (fun v => L₃ (ι v)) * (fun v => R₃ (ι v)) +
        (fun v => L₄ (ι v)) * (fun v => R₄ (ι v)) := by ext v; rw [hfeq]; rfl
    rw [hcomp_eq]
    exact isQuad_add (isQuad_add (isQuad_of_isAffine (hws_aff _ hQ₀))
      (isAffine_mul_isQuad (hws_aff _ hL₃) (hws_aff _ hR₃)))
      (isAffine_mul_isQuad (hws_aff _ hL₄) (hws_aff _ hR₄))
  have h0 := congr_fun (htr_q ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
  rw [h3] at h0; exact one_ne_zero h0

/-- Refutation of colliding non-quad Case A on `e_i`-planes `(128, 4)` and `(128, 48)`! -/
private lemma rk2_caseA_ei_nonquad_kill (P3' : MCProgram 8 3) (r2 : Fin 256) (hr2 : r2 = 4 ∨ r2 = 48)
    (hnq : ¬ (IsQuad (P3'.gateFun 1) ∧ IsQuad (P3'.gateFun 2)))
    (hD128_mem : f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3)
    (hDr2_mem : f2Deriv (fin256ToVec r2) det3_rk2_a1 ∈ wireSpan P3' 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3' 3) (hL₃ : L₃ ∈ wireSpan P3' 3) (hR₃ : R₃ ∈ wireSpan P3' 3)
    (hL₄ : L₄ ∈ wireSpan P3' 3) (hR₄ : R₄ ∈ wireSpan P3' 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  have hwa0 := wireSpan_zero_isAffine P3'
  have hL0 := hwa0 _ (gateLhs_mem_wireSpan P3' 0)
  have hR0 := hwa0 _ (gateRhs_mem_wireSpan P3' 0)
  have hg0q : IsQuad (P3'.gateFun 0) := (P3'.gateFun_eq_mul 0) ▸ isAffine_mul_isQuad hL0 hR0
  have hg0rk : quadRank (P3'.gateFun 0) ≤ 2 := (P3'.gateFun_eq_mul 0) ▸ quadRank_aff_mul_le_two hL0 hR0
  have hws1 : ∀ g ∈ wireSpan P3' 1, ∃ (a' : BFun 8) (d : ZMod 2), IsAffine a' ∧ g = a' + d • P3'.gateFun 0 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 1 (by decide), hc' 2 (by decide), zero_smul, zero_smul, add_zero, add_zero]
  have hws1_q : ∀ g ∈ wireSpan P3' 1, IsQuad g := fun g hg => by
    rcases hws1 g hg with ⟨a', d, ha', rfl⟩; exact isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q)
  have hrk_r2 : 4 ≤ quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1) := by
    rcases hr2 with rfl | rfl
    · exact rk2_rep_rank_ge_4 4 (Or.inr (Or.inr (Or.inl rfl)))
    · exact rk2_rep_rank_ge_4 48 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hrk_sum : 4 ≤ quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
    have hpf : ∀ (a : Fin 256) (i j k l : Fin 8),
        (xor (xor (and (xor (rk2DerivPolarBool a i j) (rk2DerivPolarBool 128 i j))
                       (xor (rk2DerivPolarBool a k l) (rk2DerivPolarBool 128 k l)))
                  (and (xor (rk2DerivPolarBool a i k) (rk2DerivPolarBool 128 i k))
                       (xor (rk2DerivPolarBool a j l) (rk2DerivPolarBool 128 j l))))
             (and (xor (rk2DerivPolarBool a i l) (rk2DerivPolarBool 128 i l))
                  (xor (rk2DerivPolarBool a j k) (rk2DerivPolarBool 128 j k))) = true) →
        4 ≤ quadRank (f2Deriv (fin256ToVec a) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
      intro a i j k l hdec
      unfold quadRank; rw [polarMat_add]
      refine pf4_eq_one_imp_rank_ge_4 _
        (fun t => by simp [Matrix.add_apply, polarMat, polarForm_self])
        (fun t s => by simp [Matrix.add_apply, polarMat, polarForm_symm]) i j k l ?_
      simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, ← boolToZ2_xor, ← boolToZ2_and, hdec]; rfl
    rcases hr2 with rfl | rfl
    · exact hpf 4 0 3 5 6 (by decide)
    · exact hpf 48 0 1 2 4 (by decide)
  -- 1. Show `polarMat (P3'.gateFun 0) = polarMat (D_128)` (i.e. `b ∧ d`)!
  rcases three_gate_nonquad_structure P3' hnq with ⟨_, _, Q1, _, _, hsp, _⟩
  rcases hsp _ hD128_mem (isCubic_det3_rk2_a1 _) with ⟨a0, b0, hpm128⟩
  rcases hsp _ hDr2_mem (isCubic_det3_rk2_a1 _) with ⟨a2, b2, hpmr2⟩
  have hb2 : b2 = 1 := by
    rcases zmod2_eq_zero_or_one b2 with rfl | rfl
    · simp only [zero_smul, add_zero] at hpmr2
      have : quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1) ≤ 2 := by
        unfold quadRank; rw [hpmr2]; simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le a2 _) hg0rk
      omega
    · rfl
  have hb0 : b0 = 0 := by
    rcases zmod2_eq_zero_or_one b0 with rfl | rfl; rfl
    exfalso
    have hpm_sum : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
        (a2 + a0) • polarMat (P3'.gateFun 0) := by
      rw [polarMat_add, hpmr2, hpm128, hb2]; ext i j; simp; ring
    have : quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) ≤ 2 := by
      unfold quadRank; rw [hpm_sum]; simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le (a2 + a0) _) hg0rk
    omega
  have ha0 : a0 = 1 := by
    rcases zmod2_eq_zero_or_one a0 with rfl | rfl
    · simp only [hb0, zero_smul, add_zero] at hpm128
      have h13 := congr_fun (congr_fun hpm128 1) 3
      rw [rk2_polarMat_eq_bool] at h13
      have : boolToZ2 (rk2DerivPolarBool 128 1 3) = 1 := by decide
      rw [this] at h13; exact (one_ne_zero h13).elim
    · rfl
  have hpm_g0 : polarMat (P3'.gateFun 0) = polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
    simpa [ha0, hb0] using hpm128.symm
  -- 2. Show `¬ IsQuad (P3'.gateFun 1)`!
  have hnq1 : ¬ IsQuad (P3'.gateFun 1) := by
    intro hq1
    have hnq2 : ¬ IsQuad (P3'.gateFun 2) := fun h => hnq ⟨hq1, h⟩
    rcases deg2_product_polar_rank_le_2 (hws1_q _ (gateLhs_mem_wireSpan P3' 1))
      (hws1_q _ (gateRhs_mem_wireSpan P3' 1)) ((P3'.gateFun_eq_mul 1) ▸ hq1) with ⟨p, q, hpq⟩
    have hcomb_mem : p • P3'.gateLhs 1 + q • P3'.gateRhs 1 ∈ wireSpan P3' 1 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (gateLhs_mem_wireSpan P3' 1))
        (Submodule.smul_mem _ _ (gateRhs_mem_wireSpan P3' 1))
    rcases hws1 _ hcomb_mem with ⟨aff, d, haff, hdeq⟩
    have hg1_rk : quadRank (P3'.gateFun 1 + d • P3'.gateFun 0) ≤ 2 := by
      have heq : P3'.gateLhs 1 * P3'.gateRhs 1 + p • P3'.gateLhs 1 + q • P3'.gateRhs 1 =
          (P3'.gateFun 1 + d • P3'.gateFun 0) + aff := by
        rw [← P3'.gateFun_eq_mul 1, add_assoc, hdeq]; abel
      rw [heq, quadRank_add_affine _ _ haff] at hpq; exact hpq
    rw [wireSpan_mem_iff_exists_comb] at hDr2_mem
    rcases hDr2_mem with ⟨aD, cD, haD, _, hDeq⟩
    have hc2 : cD 2 = 0 := by
      rcases zmod2_eq_zero_or_one (cD 2) with h | h; exact h
      exfalso; apply hnq2
      have heq : P3'.gateFun 2 = f2Deriv (fin256ToVec r2) det3_rk2_a1 + (aD + cD 0 • P3'.gateFun 0 + cD 1 • P3'.gateFun 1) := by
        rw [hDeq, Fin.sum_univ_three, h, one_smul]; ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc P3'.gateFun 2 x = P3'.gateFun 2 x + 2 * (aD x + cD 0 * P3'.gateFun 0 x + cD 1 * P3'.gateFun 1 x) := by
              rw [h2, zero_mul, add_zero]
          _ = _ := by ring
      rw [heq]; exact isQuad_add (isCubic_det3_rk2_a1 _)
        (isQuad_add (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q)) (isQuad_smul _ hq1))
    have hc1 : cD 1 = 1 := by
      rcases zmod2_eq_zero_or_one (cD 1) with h | h
      · exfalso
        have heq : f2Deriv (fin256ToVec r2) det3_rk2_a1 = cD 0 • P3'.gateFun 0 + aD := by
          rw [hDeq, Fin.sum_univ_three, hc2, h]; simp [add_comm]
        rw [heq, quadRank_add_affine _ _ haD] at hrk_r2
        have := le_trans (quadRank_smul_le (cD 0) _) hg0rk; omega
      · exact h
    rcases zmod2_eq_zero_or_one (cD 0 + d) with hd0 | hd1
    · have heq : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) = polarMat (P3'.gateFun 1 + d • P3'.gateFun 0) := by
        have hcd : cD 0 = d := by
          calc cD 0 = (cD 0 + d) + d := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = d := by rw [hd0, zero_add]
        rw [hDeq, Fin.sum_univ_three, hc2, hc1, hcd, zero_smul, add_zero, one_smul,
          polarMat_add, (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add, add_comm]
      unfold quadRank at hrk_r2 hg1_rk; rw [heq] at hrk_r2; omega
    · have heq : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
          polarMat (P3'.gateFun 1 + d • P3'.gateFun 0) := by
        have hcd : cD 0 + 1 = d := by
          calc cD 0 + 1 = cD 0 + (cD 0 + d) := by rw [hd1]
            _ = d := by rw [← add_assoc, zmod2_add_self, zero_add]
        rw [polarMat_add, ← hpm_g0, hDeq, Fin.sum_univ_three, hc2, hc1, zero_smul, add_zero, one_smul,
          polarMat_add, (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add, polarMat_add,
          polarMat_add, polarMat_smul, polarMat_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hcd]; ring
      unfold quadRank at hrk_sum hg1_rk; rw [heq] at hrk_sum; omega
  -- 3. Extract `g2 + γ • g1 + c0 • g0 = D_r2 + aff`, and show `α = 0, β = 0, γ = 1`!
  rw [wireSpan_mem_iff_exists_comb] at hDr2_mem
  rcases hDr2_mem with ⟨aD, cD, haD, _, hDeq⟩
  have hc2 : cD 2 = 1 := by
    rcases zmod2_eq_zero_or_one (cD 2) with h | h
    · exfalso
      have hc1 : cD 1 = 0 := by
        rcases zmod2_eq_zero_or_one (cD 1) with h1 | h1; exact h1
        exfalso; apply hnq1
        have heq : P3'.gateFun 1 = f2Deriv (fin256ToVec r2) det3_rk2_a1 + (aD + cD 0 • P3'.gateFun 0) := by
          rw [hDeq, Fin.sum_univ_three, h, h1]; ext x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc P3'.gateFun 1 x = P3'.gateFun 1 x + 2 * (aD x + cD 0 * P3'.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
            _ = _ := by ring
        rw [heq]; exact isQuad_add (isCubic_det3_rk2_a1 _) (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q))
      have heq : f2Deriv (fin256ToVec r2) det3_rk2_a1 = cD 0 • P3'.gateFun 0 + aD := by
        rw [hDeq, Fin.sum_univ_three, h, hc1]; simp [add_comm]
      rw [heq, quadRank_add_affine _ _ haD] at hrk_r2
      have := le_trans (quadRank_smul_le (cD 0) _) hg0rk; omega
    · exact h
  let γ : ZMod 2 := cD 1
  have hγq : IsQuad (P3'.gateFun 2 + γ • P3'.gateFun 1) := by
    have heq : P3'.gateFun 2 + γ • P3'.gateFun 1 = f2Deriv (fin256ToVec r2) det3_rk2_a1 + (aD + cD 0 • P3'.gateFun 0) := by
      rw [hDeq, Fin.sum_univ_three, hc2]; ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, γ]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc P3'.gateFun 2 x + cD 1 * P3'.gateFun 1 x
          = P3'.gateFun 2 x + cD 1 * P3'.gateFun 1 x + 2 * (aD x + cD 0 * P3'.gateFun 0 x + cD 1 * P3'.gateFun 1 x) := by
              rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rw [heq]; exact isQuad_add (isCubic_det3_rk2_a1 _) (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q))
  have hno_rk2_shift : ∀ d : ZMod 2, ¬ quadRank (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) ≤ 2 := by
    intro d hle
    have hpm_eq : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) =
        polarMat (P3'.gateFun 2 + γ • P3'.gateFun 1 + cD 0 • P3'.gateFun 0) := by
      rw [hDeq, Fin.sum_univ_three, hc2, one_smul, polarMat_add,
        (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add]
      ext i j; simp only [polarMat_add, polarMat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, γ]; ring
    rcases zmod2_eq_zero_or_one (cD 0 + d) with hd0 | hd1
    · have hcd : cD 0 = d := by
        calc cD 0 = (cD 0 + d) + d := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = d := by rw [hd0, zero_add]
      rw [hcd] at hpm_eq; unfold quadRank at hrk_r2 hle; rw [hpm_eq] at hrk_r2; omega
    · have hcd : cD 0 + 1 = d := by
        calc cD 0 + 1 = cD 0 + (cD 0 + d) := by rw [hd1]
          _ = d := by rw [← add_assoc, zmod2_add_self, zero_add]
      have hpm_s : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
          polarMat (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) := by
        rw [polarMat_add, hpm_eq, ← hpm_g0, polarMat_add, polarMat_add, polarMat_smul, polarMat_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hcd]; ring
      unfold quadRank at hrk_sum hle; rw [hpm_s] at hrk_sum; omega
  have hws2 : ∀ g ∈ wireSpan P3' 2, ∃ A ∈ wireSpan P3' 1, ∃ α : ZMod 2, g = α • P3'.gateFun 1 + A := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a' + c' 0 • P3'.gateFun 0,
      Submodule.add_mem _ (Submodule.mem_sup_left ha') (Submodule.smul_mem _ _ (gateFun_mem_wireSpan_succ P3' 0)),
      c' 1, ?_⟩
    rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero]; abel
  rcases hws2 _ (gateLhs_mem_wireSpan P3' 2) with ⟨A, hA, α, hL2eq⟩
  rcases hws2 _ (gateRhs_mem_wireSpan P3' 2) with ⟨B, hB, β, hR2eq⟩
  have hαβ : α = 0 ∧ β = 0 := by
    by_contra hne
    have hor : α ≠ 0 ∨ β ≠ 0 := by
      rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
      · exact (hne ⟨rfl, rfl⟩).elim
      · exact Or.inr one_ne_zero
      · exact Or.inl one_ne_zero
      · exact Or.inl one_ne_zero
    have hcomb : IsQuad ((α • (P3'.gateLhs 1 * P3'.gateRhs 1) + A) * (β • (P3'.gateLhs 1 * P3'.gateRhs 1) + B) +
        γ • (P3'.gateLhs 1 * P3'.gateRhs 1)) := by
      rw [← P3'.gateFun_eq_mul 1, ← hL2eq, ← hR2eq, ← P3'.gateFun_eq_mul 2]; exact hγq
    rcases nested_depth2_all_variants (hws1_q _ (gateLhs_mem_wireSpan P3' 1)) (hws1_q _ (gateRhs_mem_wireSpan P3' 1))
      (hws1_q A hA) (hws1_q B hB) α β γ hor hcomb with ⟨k1, k2, k3, k4, hrk2⟩
    rw [← P3'.gateFun_eq_mul 1, ← hL2eq, ← hR2eq, ← P3'.gateFun_eq_mul 2] at hrk2
    have hrem_mem : k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B ∈ wireSpan P3' 1 :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (gateLhs_mem_wireSpan P3' 1))
        (Submodule.smul_mem _ _ (gateRhs_mem_wireSpan P3' 1)))
        (Submodule.smul_mem _ _ hA)) (Submodule.smul_mem _ _ hB)
    rcases hws1 _ hrem_mem with ⟨aff, d, haff, hremeq⟩
    have hrew : (P3'.gateFun 2 + γ • P3'.gateFun 1 + k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B) =
        (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) + aff := by
      have hassoc : P3'.gateFun 2 + γ • P3'.gateFun 1 + k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B =
          P3'.gateFun 2 + γ • P3'.gateFun 1 + (k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B) := by abel
      rw [hassoc, hremeq]; abel
    rw [hrew, quadRank_add_affine _ _ haff] at hrk2
    exact hno_rk2_shift d hrk2
  have hg2AB : P3'.gateFun 2 = A * B := by rw [P3'.gateFun_eq_mul 2, hL2eq, hR2eq, hαβ.1, hαβ.2]; simp
  have hγ1 : γ = 1 := by
    rcases zmod2_eq_zero_or_one γ with h0 | h1
    · exfalso
      have hABq : IsQuad (A * B) := by simpa [hg2AB, h0] using hγq
      rcases deg2_product_polar_rank_le_2 (hws1_q A hA) (hws1_q B hB) hABq with ⟨p, q, hpq⟩
      rcases hws1 _ (Submodule.add_mem _ (Submodule.smul_mem _ p hA) (Submodule.smul_mem _ q hB)) with
        ⟨aff, d, haff, hremeq⟩
      have hrew : A * B + p • A + q • B = (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) + aff := by
        rw [← hg2AB, h0, zero_smul, add_zero, add_assoc, hremeq]; abel
      rw [hrew, quadRank_add_affine _ _ haff] at hpq
      exact hno_rk2_shift d hpq
    · exact h1
  -- 4. Expand `g1 = m1 * g0 + l1 * r1`, `g2 = m2 * g0 + l2 * r2`, and compute `polarMat (g1 + g2)`!
  rcases hws1 _ (gateLhs_mem_wireSpan P3' 1) with ⟨l1, d1, hl1, hL1⟩
  rcases hws1 _ (gateRhs_mem_wireSpan P3' 1) with ⟨r1, d2, hr1, hR1⟩
  rcases hws1 A hA with ⟨l2, e1, hl2, hAeq⟩
  rcases hws1 B hB with ⟨r2', e2, hr2', hBeq⟩
  let m1 : BFun 8 := d1 • r1 + d2 • l1 + fun _ => d1 * d2
  let m2 : BFun 8 := e1 • r2' + e2 • l2 + fun _ => e1 * e2
  have hm1 : IsAffine m1 := isAffine_add (isAffine_add (isAffine_smul _ hr1) (isAffine_smul _ hl1)) (isAffine_const _)
  have hm2 : IsAffine m2 := isAffine_add (isAffine_add (isAffine_smul _ hr2') (isAffine_smul _ hl2)) (isAffine_const _)
  have hg1_exp : P3'.gateFun 1 = m1 * P3'.gateFun 0 + l1 * r1 := by
    rw [P3'.gateFun_eq_mul 1, hL1, hR1]; ext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1]
    have hgsq : P3'.gateFun 0 x * P3'.gateFun 0 x = P3'.gateFun 0 x := zmod2_mul_self _
    calc (l1 x + d1 * P3'.gateFun 0 x) * (r1 x + d2 * P3'.gateFun 0 x)
        = l1 x * r1 x + (d1 * r1 x + d2 * l1 x) * P3'.gateFun 0 x +
          (d1 * d2) * (P3'.gateFun 0 x * P3'.gateFun 0 x) := by ring
      _ = _ := by rw [hgsq]; ring
  have hg2_exp : P3'.gateFun 2 = m2 * P3'.gateFun 0 + l2 * r2' := by
    rw [hg2AB, hAeq, hBeq]; ext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m2]
    have hgsq : P3'.gateFun 0 x * P3'.gateFun 0 x = P3'.gateFun 0 x := zmod2_mul_self _
    calc (l2 x + e1 * P3'.gateFun 0 x) * (r2' x + e2 * P3'.gateFun 0 x)
        = l2 x * r2' x + (e1 * r2' x + e2 * l2 x) * P3'.gateFun 0 x +
          (e1 * e2) * (P3'.gateFun 0 x * P3'.gateFun 0 x) := by ring
      _ = _ := by rw [hgsq]; ring
  have hdne : d1 ≠ 0 ∨ d2 ≠ 0 := by
    by_contra h0; push Not at h0; apply hnq1
    have : P3'.gateFun 1 = l1 * r1 := by rw [hg1_exp]; ext x; simp [m1, h0.1, h0.2]
    rw [this]; exact isAffine_mul_isQuad hl1 hr1
  have hene : e1 ≠ 0 ∨ e2 ≠ 0 := by
    by_contra h0; push Not at h0; apply hnq1
    have hg2q : IsQuad (P3'.gateFun 2) := by
      have : P3'.gateFun 2 = l2 * r2' := by rw [hg2_exp]; ext x; simp [m2, h0.1, h0.2]
      rw [this]; exact isAffine_mul_isQuad hl2 hr2'
    have : P3'.gateFun 1 = (P3'.gateFun 2 + γ • P3'.gateFun 1) + P3'.gateFun 2 := by
      rw [hγ1, one_smul]; ext x; simp only [Pi.add_apply]
      rw [add_comm (P3'.gateFun 2 x), add_assoc, zmod2_add_self, add_zero]
    rw [this]; exact isQuad_add hγq hg2q
  -- Factor `l1 * r1 = m1 * u1` and `l2 * r2' = m2 * u2` IDENTICALLY on `Vec 8`!
  have hfactor : ∀ (l r : BFun 8) (a b : ZMod 2), IsAffine l → IsAffine r → (a ≠ 0 ∨ b ≠ 0) →
      ∃ (u' : BFun 8), IsAffine u' ∧ l * r = (a • r + b • l + fun _ => a * b) * u' := by
    intro l r a b hl hr hab
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exact (hab.elim (fun h => h rfl) (fun h => h rfl)).elim
    · refine ⟨r, hr, ?_⟩; ext x; simp
    · refine ⟨l, hl, ?_⟩; ext x; simp [mul_comm]
    · refine ⟨l, hl, ?_⟩
      ext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      have hsq : l x * l x = l x := zmod2_mul_self _
      calc l x * r x = (r x + l x + 1) * l x + (l x * l x + l x) := by ring
        _ = (r x + l x + 1) * l x := by rw [hsq, zmod2_add_self, add_zero]
  rcases hfactor l1 r1 d1 d2 hl1 hr1 hdne with ⟨u1, hu1, hlr1_eq⟩
  rcases hfactor l2 r2' e1 e2 hl2 hr2' hene with ⟨u2, hu2, hlr2_eq⟩
  have hpm_lr1 : polarMat (l1 * r1) = polarMat (m1 * u1) := by rw [hlr1_eq]
  have hpm_lr2 : polarMat (l2 * r2') = polarMat (m2 * u2) := by rw [hlr2_eq]
  have hg0_bd : ∃ aff0 : BFun 8, IsAffine aff0 ∧ P3'.gateFun 0 = (fun x => x 1 * x 3) + aff0 := by
    have hqdiff : IsQuad (P3'.gateFun 0 + fun x => x 1 * x 3) :=
      isQuad_add hg0q (isQuad_mul_of_isAffine (isAffine_coord 1) (isAffine_coord 3))
    have hpm0 : polarMat (P3'.gateFun 0 + fun x => x 1 * x 3) = 0 := by
      rw [polarMat_add, hpm_g0]
      have h128 : (fun x : Vec 8 => x 1 * x 3) = f2Deriv (fin256ToVec 128) det3_rk2_a1 :=
        funext fun x => (rk2_128_deriv_eq x).symm
      rw [h128]; ext i j; exact zmod2_add_self _
    have haff : IsAffine (P3'.gateFun 0 + fun x => x 1 * x 3) :=
      (isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hqdiff, hpm0⟩
    refine ⟨P3'.gateFun 0 + fun x => x 1 * x 3, haff, ?_⟩
    ext x; simp only [Pi.add_apply]; rw [add_comm (x 1 * x 3), add_assoc, zmod2_add_self, add_zero]
  rcases hg0_bd with ⟨aff0, ⟨c0a, w0a, hw0a⟩, hg0_bd_eq⟩
  rcases hm1 with ⟨cm1, w1, hw1⟩
  rcases hm2 with ⟨cm2, w2, hw2⟩
  rcases hu1 with ⟨cu1, vu1, hvu1⟩
  rcases hu2 with ⟨cu2, vu2, hvu2⟩
  have hmg0_q : IsQuad ((m1 + m2) * P3'.gateFun 0) := by
    have heq : (m1 + m2) * P3'.gateFun 0 = (P3'.gateFun 2 + γ • P3'.gateFun 1) + (l1 * r1 + l2 * r2') := by
      rw [hγ1, one_smul, hg2_exp, hg1_exp]; ext x; simp only [Pi.mul_apply, Pi.add_apply]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (m1 x + m2 x) * P3'.gateFun 0 x = (m1 x + m2 x) * P3'.gateFun 0 x + 2 * (l1 x * r1 x + l2 x * r2' x) := by
            rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rw [heq]; exact isQuad_add hγq (isQuad_add (isAffine_mul_isQuad hl1 hr1) (isAffine_mul_isQuad hl2 hr2'))
  have hmbd_q : IsQuad ((m1 + m2) * fun x : Vec 8 => x 1 * x 3) := by
    have heq : (m1 + m2) * (fun x : Vec 8 => x 1 * x 3) =
        (m1 + m2) * P3'.gateFun 0 + (m1 + m2) * (fun x => c0a + w0a ⬝ᵥ x) := by
      rw [hg0_bd_eq]; ext x; simp only [Pi.mul_apply, Pi.add_apply, hw0a]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (m1 x + m2 x) * (x 1 * x 3) = (m1 x + m2 x) * (x 1 * x 3) + 2 * ((m1 x + m2 x) * (c0a + w0a ⬝ᵥ x)) := by
            rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rw [heq]; exact isQuad_add hmg0_q (isAffine_mul_isQuad (isAffine_add ⟨cm1, w1, hw1⟩ ⟨cm2, w2, hw2⟩) ⟨c0a, w0a, fun _ => rfl⟩)
  have hw12_zero : ∀ i : Fin 8, i ≠ 1 → i ≠ 3 → (w1 + w2) i = 0 := by
    intro i hi1 hi3
    have h0 := congr_fun (hmbd_q (Pi.single 1 1) (Pi.single 3 1) (Pi.single i 1)) 0
    have h1 : f2Deriv (Pi.single 1 1) (f2Deriv (Pi.single 3 1) (f2Deriv (Pi.single i 1)
        ((m1 + m2) * fun x : Vec 8 => x 1 * x 3))) 0 = (w1 + w2) i := by
      simp only [f2Deriv, Pi.mul_apply, Pi.add_apply, hw1, hw2, Pi.zero_apply, zero_add,
        dotProduct_add, dotProduct_zero, dotProduct_single, mul_one, Pi.single_apply,
        hi1, hi3, Ne.symm hi1, Ne.symm hi3, ↓reduceIte,
        show (1 : Fin 8) ≠ 3 by decide, show (3 : Fin 8) ≠ 1 by decide]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (cm1 + (w1 1 + w1 3 + w1 i) + (cm2 + (w2 1 + w2 3 + w2 i))) * ((1 + 0 + 0) * (0 + 1 + 0)) +
            (cm1 + (w1 1 + w1 3) + (cm2 + (w2 1 + w2 3))) * ((1 + 0) * (0 + 1)) +
            ((cm1 + (w1 1 + w1 i) + (cm2 + (w2 1 + w2 i))) * ((1 + 0) * (0 + 0)) +
              (cm1 + w1 1 + (cm2 + w2 1)) * (1 * 0)) +
            (((cm1 + (w1 3 + w1 i) + (cm2 + (w2 3 + w2 i))) * ((0 + 0) * (1 + 0)) +
                (cm1 + w1 3 + (cm2 + w2 3)) * (0 * 1)) +
              ((cm1 + w1 i + (cm2 + w2 i)) * (0 * 0) + (cm1 + 0 + (cm2 + 0)) * (0 * 0)))
          = (w1 i + w2 i) + 2 * (cm1 + cm2 + w1 1 + w1 3 + w2 1 + w2 3) := by ring
        _ = w1 i + w2 i := by rw [h2, zero_mul, add_zero]
    rw [h1] at h0; exact h0
  -- 5. Show `w1 j = 0` for all `j ∉ {0, 1, 3}` using 3-var affine subspaces inside `{b = 0, d = 0, m1 = 0}`!
  have haff_slice_kill : ∀ (x₀ : Vec 8) (ι : Vec 3 →ₗ[ZMod 2] Vec 8),
      (∀ v : Vec 3, (x₀ + ι v) 1 = 0 ∧ (x₀ + ι v) 3 = 0 ∧ m1 (x₀ + ι v) = 0) →
      f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (x₀ + ι v)))) 0 = 1 →
      False := by
    intro x₀ ι hcond h3
    have hgate_aff : ∀ t : Fin 3, IsAffine (fun v : Vec 3 => P3'.gateFun t (x₀ + ι v)) := by
      have hg0_aff : IsAffine (fun v : Vec 3 => P3'.gateFun 0 (x₀ + ι v)) := by
        have heq : (fun v : Vec 3 => P3'.gateFun 0 (x₀ + ι v)) = fun v => aff0 (x₀ + ι v) := by
          ext v; rw [hg0_bd_eq]; simp [(hcond v).1]
        rw [heq]; exact isAffine_comp_affine x₀ ι ⟨c0a, w0a, hw0a⟩
      intro t; fin_cases t
      · exact hg0_aff
      · have heq : (fun v : Vec 3 => P3'.gateFun 1 (x₀ + ι v)) = fun _ => 0 := by
          ext v; rw [hg1_exp, hlr1_eq]; simp [(hcond v).2.2]
        rw [heq]; exact isAffine_const 0
      · have hm2c : ∀ v : Vec 3, m2 (x₀ + ι v) = cm1 + cm2 := fun v => by
          have hm1v := (hcond v).2.2
          have hdiff : m1 (x₀ + ι v) + m2 (x₀ + ι v) = cm1 + cm2 := by
            rw [hw1, hw2]
            have hdot : (w1 + w2) ⬝ᵥ (x₀ + ι v) = 0 := by
              rw [dotProduct]; refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hk1 : k = 1
              · rw [hk1, (hcond v).1, mul_zero]
              · by_cases hk3 : k = 3
                · rw [hk3, (hcond v).2.1, mul_zero]
                · rw [hw12_zero k hk1 hk3, zero_mul]
            rw [add_dotProduct] at hdot
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc (cm1 + w1 ⬝ᵥ (x₀ + ι v)) + (cm2 + w2 ⬝ᵥ (x₀ + ι v))
                = (cm1 + cm2) + (w1 ⬝ᵥ (x₀ + ι v) + w2 ⬝ᵥ (x₀ + ι v)) := by ring
              _ = cm1 + cm2 := by rw [hdot, add_zero]
          rw [hm1v, zero_add] at hdiff; exact hdiff
        have heq : (fun v : Vec 3 => P3'.gateFun 2 (x₀ + ι v)) =
            (cm1 + cm2) • ((fun v => P3'.gateFun 0 (x₀ + ι v)) + (fun v => u2 (x₀ + ι v))) := by
          ext v; rw [hg2_exp, hlr2_eq]; simp [hm2c v, mul_add]
        rw [heq]
        exact isAffine_smul _ (isAffine_add hg0_aff (isAffine_comp_affine x₀ ι ⟨cu2, vu2, hvu2⟩))
    have hws_aff : ∀ Q ∈ wireSpan P3' 3, IsAffine (fun v : Vec 3 => Q (x₀ + ι v)) := by
      intro Q hQm; rw [wireSpan_mem_iff_exists_comb] at hQm
      rcases hQm with ⟨a0, c', ha0, _, hQeq⟩; rw [hQeq]
      have hcomp : (fun v : Vec 3 => (a0 + ∑ t : Fin 3, c' t • P3'.gateFun t) (x₀ + ι v)) =
          (fun v => a0 (x₀ + ι v)) + c' 0 • (fun v => P3'.gateFun 0 (x₀ + ι v)) +
          c' 1 • (fun v => P3'.gateFun 1 (x₀ + ι v)) + c' 2 • (fun v => P3'.gateFun 2 (x₀ + ι v)) := by
        ext v; simp [Fin.sum_univ_three, add_assoc]
      rw [hcomp]
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_comp_affine x₀ ι ha0)
        (isAffine_smul _ (hgate_aff 0))) (isAffine_smul _ (hgate_aff 1))) (isAffine_smul _ (hgate_aff 2))
    have htr_q : IsQuad (fun v : Vec 3 => det3_rk2_a1 (x₀ + ι v)) := by
      have hcomp_eq : (fun v : Vec 3 => det3_rk2_a1 (x₀ + ι v)) =
          (fun v => Q₀ (x₀ + ι v)) + (fun v => L₃ (x₀ + ι v)) * (fun v => R₃ (x₀ + ι v)) +
          (fun v => L₄ (x₀ + ι v)) * (fun v => R₄ (x₀ + ι v)) := by ext v; rw [hfeq]; rfl
      rw [hcomp_eq]
      exact isQuad_add (isQuad_add (isQuad_of_isAffine (hws_aff _ hQ₀))
        (isAffine_mul_isQuad (hws_aff _ hL₃) (hws_aff _ hR₃)))
        (isAffine_mul_isQuad (hws_aff _ hL₄) (hws_aff _ hR₄))
    have h0 := congr_fun (htr_q ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
    rw [h3] at h0; exact one_ne_zero h0
  have hw1_zero_out : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → j ≠ 3 → w1 j = 0 := by
    intro j hj0 hj1 hj3
    rcases zmod2_eq_zero_or_one (w1 j) with hjz | hjo; exact hjz
    exfalso
    have hkill_j : ∀ (p q : Fin 8), p ≠ 0 → q ≠ 0 → p ≠ q → p ≠ 1 → p ≠ 3 → q ≠ 1 → q ≠ 3 →
        j ≠ p → j ≠ q →
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => det3_rk2_a1 (cm1 • Pi.single j 1 +
            (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
              (w1 0 * v 0 + w1 p * v 1 + w1 q * v 2) • Pi.single j 1))))) 0 = 1 →
        False := by
      intro p q _ _ _ hp1 hp3 hq1 hq3 _ _ h3
      let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
        { toFun := fun v => v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
            (w1 0 * v 0 + w1 p * v 1 + w1 q * v 2) • Pi.single j 1
          map_add' := fun x y => by ext k; simp [Pi.single_apply]; ring
          map_smul' := fun r x => by ext k; simp [Pi.single_apply]; ring }
      refine haff_slice_kill (cm1 • Pi.single j 1) ι (fun v => ⟨?_, ?_, ?_⟩) h3
      · simp [ι, Pi.single_apply, Ne.symm hj1, Ne.symm hp1, Ne.symm hq1]
      · simp [ι, Pi.single_apply, Ne.symm hj3, Ne.symm hp3, Ne.symm hq3]
      · rw [hw1]; simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add, dotProduct_smul,
          dotProduct_single, smul_eq_mul, mul_one, hjo]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc cm1 + (cm1 + (w1 0 * v 0 + w1 p * v 1 + w1 q * v 2 + (w1 0 * v 0 + w1 p * v 1 + w1 q * v 2)))
            = 2 * (cm1 + w1 0 * v 0 + w1 p * v 1 + w1 q * v 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
    have h3_eval : ∀ (j' p q : Fin 8),
        ((j' = 2 ∨ j' = 5 ∨ j' = 7) ∧ p = 4 ∧ q = 6) ∨ ((j' = 4 ∨ j' = 6) ∧ p = 2 ∧ q = 5) →
        ∀ (c' a0 ap aq : ZMod 2),
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => det3_rk2_a1 (c' • Pi.single j' 1 +
            (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
              (a0 * v 0 + ap * v 1 + aq * v 2) • Pi.single j' 1))))) 0 = 1 := by
      intro j' p q hcases
      rcases hcases with ⟨rfl | rfl | rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩
      · decide
      · decide
      · decide
      · decide
      · decide
    fin_cases j
    · exact (hj0 rfl).elim
    · exact (hj1 rfl).elim
    · exact hkill_j 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 2 4 6 (Or.inl ⟨Or.inl rfl, rfl, rfl⟩) cm1 (w1 0) (w1 4) (w1 6))
    · exact (hj3 rfl).elim
    · exact hkill_j 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 4 2 5 (Or.inr ⟨Or.inl rfl, rfl, rfl⟩) cm1 (w1 0) (w1 2) (w1 5))
    · exact hkill_j 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 5 4 6 (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl⟩) cm1 (w1 0) (w1 4) (w1 6))
    · exact hkill_j 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 6 2 5 (Or.inr ⟨Or.inr rfl, rfl, rfl⟩) cm1 (w1 0) (w1 2) (w1 5))
    · exact hkill_j 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 7 4 6 (Or.inl ⟨Or.inr (Or.inr rfl), rfl, rfl⟩) cm1 (w1 0) (w1 4) (w1 6))
  have hw2_zero_out : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → j ≠ 3 → w2 j = 0 := fun j hj0 hj1 hj3 => by
    have h12 := hw12_zero j hj1 hj3
    have h1 := hw1_zero_out j hj0 hj1 hj3
    simpa [Pi.add_apply, h1] using h12
  -- 6. For every `j ∉ {0, 1, 3}`, column `j` of `polarMat D_r2` lies in `span {w1, w2}`!
  have hcol_in_span : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → j ≠ 3 →
      (polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1)).mulVec (Pi.single j 1) ∈
        Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
    intro j hj0 hj1 hj3
    have hpm_r2 : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) =
        polarMat (m1 * u1) + polarMat (m2 * u2) +
        polarMat ((m1 + m2) * fun x : Vec 8 => x 1 * x 3) +
        polarMat ((m1 + m2) * fun x : Vec 8 => c0a + w0a ⬝ᵥ x) +
        cD 0 • polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
      have hsum : f2Deriv (fin256ToVec r2) det3_rk2_a1 =
          aD + cD 0 • P3'.gateFun 0 + (l1 * r1 + l2 * r2') +
          (m1 + m2) * (fun x : Vec 8 => x 1 * x 3) +
          (m1 + m2) * (fun x : Vec 8 => c0a + w0a ⬝ᵥ x) := by
        rw [hDeq, Fin.sum_univ_three, hc2, show cD 1 = 1 from hγ1, one_smul, one_smul,
          hg1_exp, hg2_exp, hg0_bd_eq]
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hw0a]; ring
      rw [hsum, polarMat_add, polarMat_add, polarMat_add, polarMat_add,
        (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add,
        polarMat_smul, hpm_g0, polarMat_add, hpm_lr1, hpm_lr2]
      abel
    have hmbd_col : ∀ i : Fin 8, polarMat ((m1 + m2) * fun x : Vec 8 => x 1 * x 3) i j = 0 := by
      intro i
      simp only [polarMat, polarForm, Pi.mul_apply, Pi.add_apply, Pi.zero_apply, zero_add,
        Pi.single_apply, hj1, hj3, Ne.symm hj1, Ne.symm hj3, ↓reduceIte, add_zero, hw1, hw2,
        dotProduct_add, dotProduct_zero, dotProduct_single, mul_one]
      by_cases hi1 : i = 1 <;> by_cases hi3 : i = 3
      · subst hi1; exact absurd hi3 (by decide)
      · simp [hi1, hi3]
      · simp [hi1, hi3]
      · simp [hi1, hi3]
    have h128_col : ∀ i : Fin 8, polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) i j = 0 := by
      intro i; rw [rk2_polarMat_eq_bool]
      have hdec : ∀ (i j : Fin 8), j ≠ 1 → j ≠ 3 → rk2DerivPolarBool 128 i j = false := by decide
      rw [hdec i j hj1 hj3]; rfl
    have haff_pm : ∀ (ca cb : ZMod 2) (wa wb : Vec 8) (i k : Fin 8),
        polarMat ((fun x : Vec 8 => ca + wa ⬝ᵥ x) * (fun x => cb + wb ⬝ᵥ x)) i k =
        wa i * wb k + wa k * wb i := fun ca cb wa wb i k => by
      simp only [polarMat, polarForm, Pi.mul_apply, dotProduct_add, dotProduct_zero,
        dotProduct_single, mul_one, add_zero]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (ca + (wa i + wa k)) * (cb + (wb i + wb k)) + (ca + wa i) * (cb + wb i) +
            ((ca + wa k) * (cb + wb k) + ca * cb)
          = wa i * wb k + wa k * wb i + 2 * (ca * cb + ca * wb i + ca * wb k + cb * wa i + cb * wa k + wa i * wb i + wa k * wb k) := by ring
        _ = wa i * wb k + wa k * wb i := by rw [h2, zero_mul, add_zero]
    rw [Submodule.mem_span_pair]
    refine ⟨vu1 j + w0a j, vu2 j + w0a j, ?_⟩
    ext i
    simp only [Matrix.mulVec_single, mul_one, hpm_r2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hmbd_col i, h128_col i, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply]
    have h1 : polarMat (m1 * u1) i j = w1 i * vu1 j := by
      have hm1f : m1 = fun x => cm1 + w1 ⬝ᵥ x := funext hw1
      have hu1f : u1 = fun x => cu1 + vu1 ⬝ᵥ x := funext hvu1
      rw [hm1f, hu1f, haff_pm, hw1_zero_out j hj0 hj1 hj3, zero_mul, add_zero]
    have h2 : polarMat (m2 * u2) i j = w2 i * vu2 j := by
      have hm2f : m2 = fun x => cm2 + w2 ⬝ᵥ x := funext hw2
      have hu2f : u2 = fun x => cu2 + vu2 ⬝ᵥ x := funext hvu2
      rw [hm2f, hu2f, haff_pm, hw2_zero_out j hj0 hj1 hj3, zero_mul, add_zero]
    have h3 : polarMat ((m1 + m2) * fun x : Vec 8 => c0a + w0a ⬝ᵥ x) i j = (w1 i + w2 i) * w0a j := by
      have hmf : m1 + m2 = fun x => (cm1 + cm2) + (w1 + w2) ⬝ᵥ x := funext fun x => by
        simp only [Pi.add_apply, hw1, hw2, add_dotProduct]; ring
      rw [hmf, haff_pm, hw12_zero j hj1 hj3, zero_mul, add_zero]; rfl
    rw [h1, h2, h3]; ring
  -- 7. Finish `r2 = 4` (kill on `ι(b,f,g)`) and `r2 = 48` (kill on `ι(c,d,h)`)!
  rcases hr2 with rfl | rfl
  · have he0_mem : Pi.single (0 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 5 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVec (Pi.single 5 1) = Pi.single 0 1 := by
        ext i; simp only [Matrix.mulVec_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    have he3_mem : Pi.single (3 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 6 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVec (Pi.single 6 1) = Pi.single 3 1 := by
        ext i; simp only [Matrix.mulVec_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    rw [Submodule.mem_span_pair] at he0_mem he3_mem
    rcases he0_mem with ⟨α1, α2, hα⟩
    rcases he3_mem with ⟨β1, β2, hβ⟩
    have hw12_b : w1 1 = 0 ∧ w2 1 = 0 := by
      have hα0 := congr_fun hα 0; have hα1 := congr_fun hα 1; have hα3 := congr_fun hα 3
      have hβ0 := congr_fun hβ 0; have hβ1 := congr_fun hβ 1; have hβ3 := congr_fun hβ 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        show (1 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 0 by decide,
        show (0 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 3 by decide] at hα0 hα1 hα3 hβ0 hβ1 hβ3
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hdet : α1 * β2 + α2 * β1 = 1 := by
        have hmul : (α1 * β2 + α2 * β1) * (w1 0 * w2 3 + w2 0 * w1 3) = 1 := by
          calc (α1 * β2 + α2 * β1) * (w1 0 * w2 3 + w2 0 * w1 3)
              = (α1 * w1 0 + α2 * w2 0) * (β1 * w1 3 + β2 * w2 3) +
                (α1 * w1 3 + α2 * w2 3) * (β1 * w1 0 + β2 * w2 0) +
                2 * (α1 * β1 * w1 0 * w1 3 + α2 * β2 * w2 0 * w2 3) := by ring
            _ = 1 := by rw [hα0, hβ3, hα3, hβ0, h2]; ring
        rcases zmod2_eq_zero_or_one (α1 * β2 + α2 * β1) with h0 | h1
        · rw [h0, zero_mul] at hmul; exact absurd hmul zero_ne_one
        · exact h1
      refine ⟨?_, ?_⟩
      · calc w1 1 = (α1 * β2 + α2 * β1) * w1 1 := by rw [hdet, one_mul]
          _ = β2 * (α1 * w1 1 + α2 * w2 1) + α2 * (β1 * w1 1 + β2 * w2 1) + 2 * (α2 * β2 * w2 1) := by ring
          _ = 0 := by rw [hα1, hβ1, h2]; ring
      · calc w2 1 = (α1 * β2 + α2 * β1) * w2 1 := by rw [hdet, one_mul]
          _ = β1 * (α1 * w1 1 + α2 * w2 1) + α1 * (β1 * w1 1 + β2 * w2 1) + 2 * (α1 * β1 * w1 1) := by ring
          _ = 0 := by rw [hα1, hβ1, h2]; ring
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, v 0, 0, 0, v 1, v 2, 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine rk2_caseA_subspace_contradict P3' ι ?_ Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq (by
      simp [f2Deriv, det3_rk2_a1, ι])
    have hg0_aff : IsAffine (fun v => P3'.gateFun 0 (ι v)) := by
      have heq : (fun v => P3'.gateFun 0 (ι v)) = fun v => aff0 (ι v) := by
        ext v; rw [hg0_bd_eq]; simp [ι]
      rw [heq]; simpa using isAffine_comp_affine 0 ι ⟨c0a, w0a, hw0a⟩
    have hm1c : ∀ v : Vec 3, m1 (ι v) = cm1 := fun v => by
      rw [hw1]; simp only [dotProduct, Fin.sum_univ_eight, ι, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hw12_b.1,
        hw1_zero_out 4 (by decide) (by decide) (by decide),
        hw1_zero_out 5 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    have hm2c : ∀ v : Vec 3, m2 (ι v) = cm2 := fun v => by
      rw [hw2]; simp only [dotProduct, Fin.sum_univ_eight, ι, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hw12_b.2,
        hw2_zero_out 4 (by decide) (by decide) (by decide),
        hw2_zero_out 5 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    intro t; fin_cases t
    · exact hg0_aff
    · have heq : (fun v => P3'.gateFun 1 (ι v)) = cm1 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u1 (ι v)) := by
        ext v; rw [hg1_exp, hlr1_eq]; simp [hm1c v, mul_add]
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu1, vu1, hvu1⟩))
    · have heq : (fun v => P3'.gateFun 2 (ι v)) = cm2 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u2 (ι v)) := by
        ext v; rw [hg2_exp, hlr2_eq]; simp [hm2c v, mul_add]
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu2, vu2, hvu2⟩))
  · have he0_mem : Pi.single (0 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 2 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVec (Pi.single 2 1) = Pi.single 0 1 := by
        ext i; simp only [Matrix.mulVec_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    have he1_mem : Pi.single (1 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 4 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVec (Pi.single 4 1) = Pi.single 1 1 := by
        ext i; simp only [Matrix.mulVec_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    rw [Submodule.mem_span_pair] at he0_mem he1_mem
    rcases he0_mem with ⟨α1, α2, hα⟩
    rcases he1_mem with ⟨β1, β2, hβ⟩
    have hw12_d : w1 3 = 0 ∧ w2 3 = 0 := by
      have hα0 := congr_fun hα 0; have hα1 := congr_fun hα 1; have hα3 := congr_fun hα 3
      have hβ0 := congr_fun hβ 0; have hβ1 := congr_fun hβ 1; have hβ3 := congr_fun hβ 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        show (1 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 0 by decide,
        show (0 : Fin 8) ≠ 1 by decide, show (3 : Fin 8) ≠ 1 by decide] at hα0 hα1 hα3 hβ0 hβ1 hβ3
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hdet : α1 * β2 + α2 * β1 = 1 := by
        have hmul : (α1 * β2 + α2 * β1) * (w1 0 * w2 1 + w2 0 * w1 1) = 1 := by
          calc (α1 * β2 + α2 * β1) * (w1 0 * w2 1 + w2 0 * w1 1)
              = (α1 * w1 0 + α2 * w2 0) * (β1 * w1 1 + β2 * w2 1) +
                (α1 * w1 1 + α2 * w2 1) * (β1 * w1 0 + β2 * w2 0) +
                2 * (α1 * β1 * w1 0 * w1 1 + α2 * β2 * w2 0 * w2 1) := by ring
            _ = 1 := by rw [hα0, hβ1, hα1, hβ0, h2]; ring
        rcases zmod2_eq_zero_or_one (α1 * β2 + α2 * β1) with h0 | h1
        · rw [h0, zero_mul] at hmul; exact absurd hmul zero_ne_one
        · exact h1
      refine ⟨?_, ?_⟩
      · calc w1 3 = (α1 * β2 + α2 * β1) * w1 3 := by rw [hdet, one_mul]
          _ = β2 * (α1 * w1 3 + α2 * w2 3) + α2 * (β1 * w1 3 + β2 * w2 3) + 2 * (α2 * β2 * w2 3) := by ring
          _ = 0 := by rw [hα3, hβ3, h2]; ring
      · calc w2 3 = (α1 * β2 + α2 * β1) * w2 3 := by rw [hdet, one_mul]
          _ = β1 * (α1 * w1 3 + α2 * w2 3) + α1 * (β1 * w1 3 + β2 * w2 3) + 2 * (α1 * β1 * w1 3) := by ring
          _ = 0 := by rw [hα3, hβ3, h2]; ring
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, 0, v 0, v 1, 0, 0, v 2, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine rk2_caseA_subspace_contradict P3' ι ?_ Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq (by
      simp [f2Deriv, det3_rk2_a1, ι])
    have hg0_aff : IsAffine (fun v => P3'.gateFun 0 (ι v)) := by
      have heq : (fun v => P3'.gateFun 0 (ι v)) = fun v => aff0 (ι v) := by
        ext v; rw [hg0_bd_eq]; simp [ι]
      rw [heq]; simpa using isAffine_comp_affine 0 ι ⟨c0a, w0a, hw0a⟩
    have hm1c : ∀ v : Vec 3, m1 (ι v) = cm1 := fun v => by
      rw [hw1]; simp only [dotProduct, Fin.sum_univ_eight, ι, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hw12_d.1,
        hw1_zero_out 2 (by decide) (by decide) (by decide),
        hw1_zero_out 6 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    have hm2c : ∀ v : Vec 3, m2 (ι v) = cm2 := fun v => by
      rw [hw2]; simp only [dotProduct, Fin.sum_univ_eight, ι, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hw12_d.2,
        hw2_zero_out 2 (by decide) (by decide) (by decide),
        hw2_zero_out 6 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    intro t; fin_cases t
    · exact hg0_aff
    · have heq : (fun v => P3'.gateFun 1 (ι v)) = cm1 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u1 (ι v)) := by
        ext v; rw [hg1_exp, hlr1_eq]; simp [hm1c v, mul_add]
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu1, vu1, hvu1⟩))
    · have heq : (fun v => P3'.gateFun 2 (ι v)) = cm2 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u2 (ι v)) := by
        ext v; rw [hg2_exp, hlr2_eq]; simp [hm2c v, mul_add]
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu2, vu2, hvu2⟩))

/-- If `Q` is quadratic and every vector in `range (polarMat Q).mulVecLin` pairs with `ι u` as a scalar
multiple of a single linear form `s ⬝ᵥ u`, then `Q ∘ ι` is affine! -/
private lemma alt_pullback_zero_of_range_le_one_func (Q : BFun 8) (hQq : IsQuad Q)
    (ι : Vec 3 →ₗ[ZMod 2] Vec 8) (s : Vec 3)
    (hone : ∀ v ∈ LinearMap.range (polarMat Q).mulVecLin, ∃ c : ZMod 2, ∀ u : Vec 3, ι u ⬝ᵥ v = c * (s ⬝ᵥ u)) :
    IsAffine (fun u : Vec 3 => Q (ι u)) := by
  rw [isAffine_iff_isQuad_polarMat_zero]
  refine ⟨by simpa using isQuad_comp_affine 0 ι hQq, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := polarMat (fun u => Q (ι u))
  have hM_alt : ∀ a : Fin 3, M a a = 0 := fun a => polarForm_self _ _
  have hM_symm : ∀ a b : Fin 3, M a b = M b a := fun a b => polarForm_symm _ _ _
  have hM_eq : ∀ a b : Fin 3, M a b = ι (Pi.single a 1) ⬝ᵥ ((polarMat Q).mulVec (ι (Pi.single b 1))) := fun a b => by
    have hcomp := polarMat_comp_affine 0 ι hQq
    simp only [zero_add] at hcomp
    change polarMat (fun u => Q (ι u)) a b = _
    rw [hcomp]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hc : ∀ b : Fin 3, ∃ cb : ZMod 2, ∀ a : Fin 3, M a b = s a * cb := fun b => by
    rcases hone ((polarMat Q).mulVec (ι (Pi.single b 1))) ⟨ι (Pi.single b 1), rfl⟩ with ⟨cb, hcb⟩
    exact ⟨cb, fun a => by rw [hM_eq a b, hcb (Pi.single a 1), dotProduct_single, mul_one, mul_comm]⟩
  choose c hc using hc
  ext a b
  rcases zmod2_eq_zero_or_one (s a) with hsa | hsa
  · rw [hc b a, hsa, zero_mul]; rfl
  · have hca : c a = 0 := by have := hM_alt a; rw [hc a a, hsa, one_mul] at this; exact this
    rw [hM_symm a b, hc a b, hca, mul_zero]; rfl

/-- Helper for `det3_rk2_a1` Case A `e_i`-planes (`fin256ToVec 128 ∈ {h₁, h₂, h₁ + h₂}`)! -/
private lemma rk2_caseA_ei_kill (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8)
    (hh1ne : h₁ ≠ 0) (hh2ne : h₂ ≠ 0) (hh12ne : h₁ ≠ h₂)
    (hei : h₁ = fin256ToVec 128 ∨ h₂ = fin256ToVec 128 ∨ h₁ + h₂ = fin256ToVec 128)
    (hinv : ∀ t : Fin 3, Invariant (P3.gateFun t) h₁ ∧ Invariant (P3.gateFun t) h₂)
    (hD1_mem : f2Deriv h₁ det3_rk2_a1 ∈ wireSpan P3 3)
    (hD2_mem : f2Deriv h₂ det3_rk2_a1 ∈ wireSpan P3 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3 3) (hL₃ : L₃ ∈ wireSpan P3 3) (hR₃ : R₃ ∈ wireSpan P3 3)
    (hL₄ : L₄ ∈ wireSpan P3 3) (hR₄ : R₄ ∈ wireSpan P3 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  have hh12_ne0 : h₁ + h₂ ≠ 0 := by
    intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
      _ = h₂ := by rw [h, zero_add]
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).2) hD1_mem with ⟨c12, hc12⟩
  have hD12_mem : f2Deriv (h₁ + h₂) det3_rk2_a1 ∈ wireSpan P3 3 := by
    have heq : f2Deriv (h₁ + h₂) det3_rk2_a1 = f2Deriv h₁ det3_rk2_a1 + f2Deriv h₂ det3_rk2_a1 + fun _ => c12 := by
      ext x; rw [f2Deriv_add_dir, f2Deriv_comm h₁ h₂, hc12]; rfl
    rw [heq]; exact Submodule.add_mem _ (Submodule.add_mem _ hD1_mem hD2_mem) (Submodule.mem_sup_left (isAffine_const _))
  -- 1. Extract a direction `h` (`h ≠ 0`, `h ≠ fin256ToVec 128`) with `D_128, D_h ∈ wireSpan P3 3` and `P3` invariant under `e_128, h`!
  have hex_pair : ∃ h : Vec 8, h ≠ 0 ∧ h ≠ fin256ToVec 128 ∧
      (∀ t : Fin 3, Invariant (P3.gateFun t) (fin256ToVec 128) ∧ Invariant (P3.gateFun t) h) ∧
      f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3 3 ∧
      f2Deriv h det3_rk2_a1 ∈ wireSpan P3 3 := by
    rcases hei with rfl | rfl | heq
    · exact ⟨h₂, hh2ne, hh12ne.symm, hinv, hD1_mem, hD2_mem⟩
    · exact ⟨h₁, hh1ne, hh12ne, fun t => ⟨(hinv t).2, (hinv t).1⟩, hD2_mem, hD1_mem⟩
    · refine ⟨h₁, hh1ne, fun h => hh2ne (by rw [← h] at heq; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
        _ = h₁ + h₁ := by rw [heq]
        _ = 0 := vec_add_self _), fun t => ⟨?_, (hinv t).1⟩, heq ▸ hD12_mem, hD1_mem⟩
      rw [← heq]; intro x; rw [← add_assoc, (hinv t).1, (hinv t).2]
  rcases hex_pair with ⟨h, hhne0, hhne128, hinv', hD128_mem, hDh_mem⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv' t).2) hD128_mem with ⟨cd, hcd⟩
  have hDsum_eq : f2Deriv (fin256ToVec 128 + h) det3_rk2_a1 =
      f2Deriv (fin256ToVec 128) det3_rk2_a1 + f2Deriv h det3_rk2_a1 + fun _ => cd := by
    ext x; rw [f2Deriv_add_dir, f2Deriv_comm (fin256ToVec 128) h, hcd]; rfl
  have hDsum_mem : f2Deriv (fin256ToVec 128 + h) det3_rk2_a1 ∈ wireSpan P3 3 := by
    rw [hDsum_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hD128_mem hDh_mem) (Submodule.mem_sup_left (isAffine_const _))
  -- 2. Show `h` and `fin256ToVec 128 + h` CANNOT both have rank ≥ 6!
  have hnot_both6 : ¬ (6 ≤ quadRank (f2Deriv h det3_rk2_a1) ∧ 6 ≤ quadRank (f2Deriv (fin256ToVec 128 + h) det3_rk2_a1)) := by
    rintro ⟨h6a, h6b⟩
    have hallq := three_gate_all_quad_of_rk6 P3 hDh_mem (isCubic_det3_rk2_a1 _) h6a
    rcases three_gate_all_quad_span3 P3 hallq.1 hallq.2.1 hallq.2.2 with
      ⟨B₀, B₁, B₂, _, _, _, hr0, hr1, hr2, hsp, _⟩
    have hcoeff_all1 : ∀ {Q : BFun 8} {c0 c1 c2 : ZMod 2}, 6 ≤ quadRank Q →
        polarMat Q = c0 • polarMat B₀ + c1 • polarMat B₁ + c2 • polarMat B₂ → c0 = 1 ∧ c1 = 1 ∧ c2 = 1 := by
      intro Q c0 c1 c2 h6 hpm
      have hrk_le : ∀ (a b c : ZMod 2), (a = 0 ∨ b = 0 ∨ c = 0) →
          (a • polarMat B₀ + b • polarMat B₁ + c • polarMat B₂).rank ≤ 4 := by
        intro a b c h0
        have hle0 : (a • polarMat B₀).rank ≤ 2 := by
          simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le a B₀) hr0
        have hle1 : (b • polarMat B₁).rank ≤ 2 := by
          simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le b B₁) hr1
        have hle2 : (c • polarMat B₂).rank ≤ 2 := by
          simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le c B₂) hr2
        rcases h0 with rfl | rfl | rfl
        · simp only [zero_smul, zero_add]; exact le_trans (Matrix.rank_add_le _ _) (by omega)
        · simp only [zero_smul, add_zero]; exact le_trans (Matrix.rank_add_le _ _) (by omega)
        · simp only [zero_smul, add_zero]; exact le_trans (Matrix.rank_add_le _ _) (by omega)
      rcases zmod2_eq_zero_or_one c0 with rfl | rfl
      · exfalso; have := hrk_le 0 c1 c2 (Or.inl rfl); unfold quadRank at h6; rw [hpm] at h6; omega
      · rcases zmod2_eq_zero_or_one c1 with rfl | rfl
        · exfalso; have := hrk_le 1 0 c2 (Or.inr (Or.inl rfl)); unfold quadRank at h6; rw [hpm] at h6; omega
        · rcases zmod2_eq_zero_or_one c2 with rfl | rfl
          · exfalso; have := hrk_le 1 1 0 (Or.inr (Or.inr rfl)); unfold quadRank at h6; rw [hpm] at h6; omega
          · exact ⟨rfl, rfl, rfl⟩
    rcases hsp _ hDh_mem with ⟨a0, a1, a2, hpma⟩
    rcases hsp _ hDsum_mem with ⟨b0, b1, b2, hpmb⟩
    rcases hcoeff_all1 h6a hpma with ⟨rfl, rfl, rfl⟩
    rcases hcoeff_all1 h6b hpmb with ⟨rfl, rfl, rfl⟩
    have hpm_eq : polarMat (f2Deriv (fin256ToVec 128 + h) det3_rk2_a1) = polarMat (f2Deriv h det3_rk2_a1) :=
      hpmb.trans hpma.symm
    rw [hDsum_eq, polarMat_add, (isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const cd) |>.2, add_zero,
      polarMat_add] at hpm_eq
    have h13 := congr_fun (congr_fun hpm_eq 1) 3
    simp only [Matrix.add_apply, rk2_polarMat_eq_bool] at h13
    have h1 : boolToZ2 (rk2DerivPolarBool 128 1 3) = 1 := by decide
    rw [h1] at h13
    have h10 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = (1 + boolToZ2 (rk2DerivPolarBool (vecToFin256 h) 1 3)) +
            boolToZ2 (rk2DerivPolarBool (vecToFin256 h) 1 3) := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = 0 := by rw [h13, zmod2_add_self]
    exact one_ne_zero h10
  -- 3. Pick `h'` ∈ {h, fin256ToVec 128 + h} whose normal-form orbit rep `r2` lies in `{1, 2, 4, 48, 56}`!
  have hnot_rk4_imp_6 : ∀ v : Vec 8, v ≠ 0 → v ≠ fin256ToVec 128 →
      rk2IsRk4Orb (vecToFin256 v) = false → 6 ≤ quadRank (f2Deriv v det3_rk2_a1) := by
    intro v hv0 hv128 hfalse
    let m := vecToFin256 v
    have hm0 : m ≠ 0 := fun h0 => hv0 ((vecToFin256_eq_zero_iff v).mp h0)
    have hqr : quadRank (f2Deriv (fin256ToVec (rk2DirWordFin (rk2NormWord m) m)) det3_rk2_a1) =
        quadRank (f2Deriv v det3_rk2_a1) := by
      rw [← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]; exact rk2_quadRank_transport _ _
    have hne128 : rk2DirWordFin (rk2NormWord m) m ≠ 128 := by
      intro h128; apply hv128
      have h1 : rk2WordLin (rk2NormWord m) v = rk2WordLin (rk2NormWord m) (fin256ToVec 128) := by
        rw [← fin256ToVec_vecToFin256 v, rk2WordLin_fin256ToVec, rk2WordLin_fin256ToVec, h128, rk2DirWordFin_fix_128]
      rw [← rk2WordLin_inv (rk2NormWord m) v, h1, rk2WordLin_inv]
    have hne_rk4 : ¬ (rk2DirWordFin (rk2NormWord m) m = 1 ∨ rk2DirWordFin (rk2NormWord m) m = 2 ∨
        rk2DirWordFin (rk2NormWord m) m = 4 ∨ rk2DirWordFin (rk2NormWord m) m = 48 ∨
        rk2DirWordFin (rk2NormWord m) m = 56) := by
      intro hor; rw [← rk2_is_rk4_rep_dec] at hor; change rk2IsRk4Orb m = true at hor; rw [hfalse] at hor; exact Bool.noConfusion hor
    rcases rk2NormWord_spec m hm0 with h | h | h | h | h | h | h | h | h | h | h | h
    · exact (hne_rk4 (Or.inl h)).elim
    · exact (hne_rk4 (Or.inr (Or.inl h))).elim
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inl h)
    · exact (hne_rk4 (Or.inr (Or.inr (Or.inl h)))).elim
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inl h))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inl h)))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact (hne_rk4 (Or.inr (Or.inr (Or.inr (Or.inl h))))).elim
    · exact (hne_rk4 (Or.inr (Or.inr (Or.inr (Or.inr h))))).elim
    · exact (hne128 h).elim
  have hex_rk4 : ∃ h' : Vec 8, h' ≠ 0 ∧ h' ≠ fin256ToVec 128 ∧
      (∀ t : Fin 3, Invariant (P3.gateFun t) h') ∧
      f2Deriv h' det3_rk2_a1 ∈ wireSpan P3 3 ∧ rk2IsRk4Orb (vecToFin256 h') = true := by
    cases horb : rk2IsRk4Orb (vecToFin256 h)
    · have hne0' : fin256ToVec 128 + h ≠ 0 := by
        intro h0; apply hhne128; calc h = (fin256ToVec 128 + h) + fin256ToVec 128 := by
            rw [add_comm (fin256ToVec 128), add_assoc, vec_add_self, add_zero]
          _ = fin256ToVec 128 := by rw [h0, zero_add]
      have hne128' : fin256ToVec 128 + h ≠ fin256ToVec 128 := by
        intro h0; apply hhne0; calc h = fin256ToVec 128 + (fin256ToVec 128 + h) := by
            rw [← add_assoc, vec_add_self, zero_add]
          _ = 0 := by rw [h0, vec_add_self]
      cases horb' : rk2IsRk4Orb (vecToFin256 (fin256ToVec 128 + h))
      · exact (hnot_both6 ⟨hnot_rk4_imp_6 h hhne0 hhne128 horb, hnot_rk4_imp_6 _ hne0' hne128' horb'⟩).elim
      · refine ⟨fin256ToVec 128 + h, hne0', hne128', fun t x => ?_, hDsum_mem, horb'⟩
        rw [← add_assoc, (hinv' t).1, (hinv' t).2]
    · exact ⟨h, hhne0, hhne128, fun t => (hinv' t).2, hDh_mem, horb⟩
  rcases hex_rk4 with ⟨h', hh'ne0, hh'ne128, hinv_h', hDh'_mem, hhorb⟩
  -- 4. Normalize `h'` via `w := rk2NormWord (vecToFin256 h')` (which fixes `128`!) to `r2 ∈ {1, 4, 48}`!
  let m' := vecToFin256 h'
  let w := rk2NormWord m'
  let r2 := rk2DirWordFin w m'
  have hr2_v : rk2WordLin w h' = fin256ToVec r2 := by
    simp only [r2, m', ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have h128_fix : rk2WordLin w (fin256ToVec 128) = fin256ToVec 128 := by
    rw [rk2WordLin_fin256ToVec, rk2DirWordFin_fix_128]
  rcases invariant_wireSpan_deriv_const (fun t _ => hinv_h' t) hD128_mem with ⟨c', hc'⟩
  have hD128_r2_bool : rk2SecondDerivConst 128 r2.val (c' == 1) = true := by
    rw [rk2SecondDerivConst, List.all_eq_true]
    intro x hxm
    have hlt : x < 256 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm; omega
    have htr : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec 128) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) = c' := by
      rw [← h128_fix, ← hr2_v, rk2_f2Deriv_transport w (fin256ToVec 128)]
      have h1 : f2Deriv (rk2WordLin w h') (fun z => f2Deriv (fin256ToVec 128) det3_rk2_a1 (rk2WordAff w.reverse z))
          (fin256ToVec ⟨x, hlt⟩) =
          f2Deriv h' (f2Deriv (fin256ToVec 128) det3_rk2_a1) (rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩)) := by
        simp only [f2Deriv]
        have hadd : rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩ + rk2WordLin w h') =
            rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩) + h' := by
          rw [rk2WordAff_eq, rk2WordAff_eq, map_add, rk2WordLin_inv, add_assoc]
        rw [hadd]
      rw [h1, hc']
    have h1 : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec 128) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) =
        boolToZ2 (xor (rk2DerivBool 128 (x ^^^ r2.val)) (rk2DerivBool 128 x)) := by
      change f2Deriv (fin256ToVec 128) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) +
             f2Deriv (fin256ToVec 128) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩) = _
      have hadd : vecToFin256 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) = fin256Xor ⟨x, hlt⟩ r2 := by
        rw [← fin256ToVec_xor, vecToFin256_fin256ToVec]
      rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec,
        boolToZ2_xor]; rfl
    rw [h1, zmod2_eq_boolToZ2 c'] at htr
    simp only [beq_iff_eq]
    cases hL : xor (rk2DerivBool 128 (x ^^^ r2.val)) (rk2DerivBool 128 x) <;>
      cases hR : (c' == 1) <;> simp_all [boolToZ2]
  have hc'0 : c' = 0 := by
    rcases zmod2_eq_zero_or_one c' with h0 | h1; exact h0
    exfalso; have hT : rk2SecondDerivConst 128 r2.val true = true := by simpa [h1] using hD128_r2_bool
    have hF := rk2_c1_only_47_48 128 (by simp) r2
    rw [hF] at hT; exact Bool.noConfusion hT
  have hD0 : rk2SecondDerivConst 128 r2.val false = true := by
    have h01 : ((0 : ZMod 2) == 1) = false := by decide
    simpa [hc'0, h01] using hD128_r2_bool
  have hr2_1448 : r2 = 1 ∨ r2 = 4 ∨ r2 = 48 := by
    have hrk4 : r2 = 1 ∨ r2 = 2 ∨ r2 = 4 ∨ r2 = 48 ∨ r2 = 56 := (rk2_is_rk4_rep_dec r2).mp hhorb
    rcases hrk4 with h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hD0; exact absurd hD0 (by decide)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [h] at hD0; exact absurd hD0 (by decide)
  -- 5. Transport `P3`, `D_128`, `D_r2`, `Q₀..R₄` via `rk2WordAff w.reverse`!
  let P3' := P3.substAffine (rk2WordShift w.reverse) (rk2WordLin w.reverse)
  have hws_tr : ∀ g ∈ wireSpan P3 3, (fun y => g (rk2WordAff w.reverse y)) ∈ wireSpan P3' 3 := by
    intro g hg
    have h1 := P3.substAffine_wireSpan (rk2WordShift w.reverse) (rk2WordLin w.reverse) hg
    have heq : (fun y => g (rk2WordShift w.reverse + rk2WordLin w.reverse y)) =
        fun y => g (rk2WordAff w.reverse y) := funext fun y => by rw [rk2WordAff_eq]
    rwa [heq] at h1
  have hD128_mem' : f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3 := by
    rw [← h128_fix, rk2_f2Deriv_transport w (fin256ToVec 128)]; exact hws_tr _ hD128_mem
  have hDr2_mem' : f2Deriv (fin256ToVec r2) det3_rk2_a1 ∈ wireSpan P3' 3 := by
    rw [← hr2_v, rk2_f2Deriv_transport w h']; exact hws_tr _ hDh'_mem
  let Q₀' : BFun 8 := fun y => Q₀ (rk2WordAff w.reverse y)
  let L₃' : BFun 8 := fun y => L₃ (rk2WordAff w.reverse y)
  let R₃' : BFun 8 := fun y => R₃ (rk2WordAff w.reverse y)
  let L₄' : BFun 8 := fun y => L₄ (rk2WordAff w.reverse y)
  let R₄' : BFun 8 := fun y => R₄ (rk2WordAff w.reverse y)
  have hQ₀' : Q₀' ∈ wireSpan P3' 3 := hws_tr _ hQ₀
  have hL₃' : L₃' ∈ wireSpan P3' 3 := hws_tr _ hL₃
  have hR₃' : R₃' ∈ wireSpan P3' 3 := hws_tr _ hR₃
  have hL₄' : L₄' ∈ wireSpan P3' 3 := hws_tr _ hL₄
  have hR₄' : R₄' ∈ wireSpan P3' 3 := hws_tr _ hR₄
  have hfeq' : det3_rk2_a1 = Q₀' + L₃' * R₃' + L₄' * R₄' := by
    ext y; rw [← rk2WordAff_preserves w.reverse y, hfeq]; rfl
  -- Helper: given 3-var `ι` on which `B₀, B₁, B₂` (spanning `polarMat` of all-quad `P3'`) vanish, kill!
  have hkill_allq_sub : (IsQuad (P3'.gateFun 0) ∧ IsQuad (P3'.gateFun 1) ∧ IsQuad (P3'.gateFun 2)) →
      ∀ (ι : Vec 3 →ₗ[ZMod 2] Vec 8),
      (∀ t : Fin 3, IsAffine (fun v => P3'.gateFun t (ι v))) →
      f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1 →
      False := fun _ ι haff h3 =>
    rk2_caseA_subspace_contradict P3' ι haff Q₀' L₃' R₃' L₄' R₄' hQ₀' hL₃' hR₃' hL₄' hR₄' hfeq' h3
  -- 6. Split `r2 = 1` vs `r2 ∈ {4, 48}`!
  rcases hr2_1448 with rfl | hr2_448
  · -- Subcase `r2 = 1`: `D_1 + D_128` has rank 6!
    have hDsum_mem' : f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3 :=
      Submodule.add_mem _ hDr2_mem' hD128_mem'
    have hDsum_q : IsQuad (f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) :=
      isQuad_add (isCubic_det3_rk2_a1 _) (isCubic_det3_rk2_a1 _)
    have hrk6 : 6 ≤ quadRank (f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
      refine matrix_rank_ge_of_submatrix_left_inv _ ![1, 2, 3, 4, 5, 6]
        ![![0,0,1,0,0,0],![0,0,0,0,1,0],![1,0,0,0,0,0],![0,0,0,0,0,1],![0,1,0,0,0,0],![0,0,0,1,0,0]] ?_
      ext a b; simp only [Matrix.mul_apply, Matrix.one_apply, polarMat_add, Matrix.add_apply, rk2_polarMat_eq_bool]
      revert a b; decide
    have hallq := three_gate_all_quad_of_rk6 P3' hDsum_mem' hDsum_q hrk6
    rcases three_gate_all_quad_span3 P3' hallq.1 hallq.2.1 hallq.2.2 with
      ⟨B₀, B₁, B₂, hB0q, hB1q, hB2q, hr0, hr1, hr2, hsp, _⟩
    have hrk_d1 : 4 ≤ quadRank (f2Deriv (fin256ToVec 1) det3_rk2_a1) := rk2_rep_rank_ge_4 1 (Or.inl rfl)
    rcases hsp _ hD128_mem' with ⟨a0, a1, a2, hpm128⟩
    rcases hsp _ hDr2_mem' with ⟨b0, b1, b2, hpm1⟩
    have hpm_s : polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
        (b0 + a0) • polarMat B₀ + (b1 + a1) • polarMat B₁ + (b2 + a2) • polarMat B₂ := by
      rw [polarMat_add, hpm1, hpm128]; ext i j; simp; ring
    have hsum1 : b0 + a0 = 1 ∧ b1 + a1 = 1 ∧ b2 + a2 = 1 := by
      have hrk_le : ∀ (x y z : ZMod 2), (x = 0 ∨ y = 0 ∨ z = 0) →
          (x • polarMat B₀ + y • polarMat B₁ + z • polarMat B₂).rank ≤ 4 := by
        intro x y z h0
        have hle0 : (x • polarMat B₀).rank ≤ 2 := by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le x B₀) hr0
        have hle1 : (y • polarMat B₁).rank ≤ 2 := by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le y B₁) hr1
        have hle2 : (z • polarMat B₂).rank ≤ 2 := by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le z B₂) hr2
        rcases h0 with rfl | rfl | rfl <;> simp only [zero_smul, zero_add, add_zero] <;>
          exact le_trans (Matrix.rank_add_le _ _) (by omega)
      rcases zmod2_eq_zero_or_one (b0 + a0) with h0 | h0
      · exfalso; have := hrk_le 0 (b1 + a1) (b2 + a2) (Or.inl rfl); unfold quadRank at hrk6; rw [hpm_s, h0] at hrk6; omega
      · rcases zmod2_eq_zero_or_one (b1 + a1) with h1 | h1
        · exfalso; have := hrk_le 1 0 (b2 + a2) (Or.inr (Or.inl rfl)); unfold quadRank at hrk6; rw [hpm_s, h0, h1] at hrk6; omega
        · rcases zmod2_eq_zero_or_one (b2 + a2) with h2 | h2
          · exfalso; have := hrk_le 1 1 0 (Or.inr (Or.inr rfl)); unfold quadRank at hrk6; rw [hpm_s, h0, h1, h2] at hrk6; omega
          · exact ⟨h0, h1, h2⟩
    -- One of `B₀, B₁, B₂` has polarMat = `polarMat D_128`, and the other two sum to `polarMat D_1`!
    have hex_split : ∃ W1 W2 : BFun 8, IsQuad W1 ∧ IsQuad W2 ∧ quadRank W1 ≤ 2 ∧ quadRank W2 ≤ 2 ∧
        polarMat W1 + polarMat W2 = polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) ∧
        (∀ Q ∈ wireSpan P3' 3, ∃ c0 c1 c2 : ZMod 2,
          polarMat Q = c0 • polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) + c1 • polarMat W1 + c2 • polarMat W2) := by
      have hnot0 : polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) ≠ 0 := by
        intro h0; have h13 := congr_fun (congr_fun h0 1) 3; rw [rk2_polarMat_eq_bool] at h13
        exact one_ne_zero (by rw [← h13]; decide)
      have hbad : ∀ (W : BFun 8), quadRank W ≤ 2 → polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) = polarMat W → False := by
        intro W hW hEq; unfold quadRank at hrk_d1 hW; rw [hEq] at hrk_d1; omega
      rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one a2 with rfl | rfl
      · exfalso; simp only [zero_smul, add_zero] at hpm128; exact hnot0 hpm128
      · have hb01 : b0 = 1 ∧ b1 = 1 ∧ b2 = 0 := by
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;> simp_all
        refine ⟨B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1.symm, fun Q hQ => ?_⟩
        rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
        exact ⟨c2, c0, c1, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, one_smul]; abel⟩
      · have hb01 : b0 = 1 ∧ b1 = 0 ∧ b2 = 1 := by
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;> simp_all
        refine ⟨B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1.symm, fun Q hQ => ?_⟩
        rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
        exact ⟨c1, c0, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, add_zero, one_smul]; abel⟩
      · exfalso; have hb01 : b0 = 1 ∧ b1 = 0 ∧ b2 = 0 := by
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;> simp_all
        exact hbad B₀ hr0 (by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1)
      · have hb01 : b0 = 0 ∧ b1 = 1 ∧ b2 = 1 := by
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;> simp_all
        refine ⟨B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1.symm, fun Q hQ => ?_⟩
        rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
        exact ⟨c0, c1, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, add_zero, one_smul]⟩
      · exfalso; have hb01 : b0 = 0 ∧ b1 = 1 ∧ b2 = 0 := by
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;> simp_all
        exact hbad B₁ hr1 (by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1)
      · exfalso; have hb01 : b0 = 0 ∧ b1 = 0 ∧ b2 = 1 := by
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;> simp_all
        exact hbad B₂ hr2 (by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1)
      · exfalso; have hb01 : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;> simp_all
        rw [hb01.1, hb01.2.1, hb01.2.2] at hpm1; simp only [zero_smul, add_zero] at hpm1
        unfold quadRank at hrk_d1; rw [hpm1, Matrix.rank_zero] at hrk_d1; omega
    rcases hex_split with ⟨W1, W2, hW1q, hW2q, hW1r, hW2r, hW12_eq, hsp'⟩
    have hW1_range := (range_le_of_rank_add_ge_four (polarMat W1) (polarMat W2) hW1r hW2r (by rw [hW12_eq]; exact hrk_d1)).1
    have hW1_zero_out : ∀ i : Fin 8, (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7) → ∀ j : Fin 8, polarMat W1 i j = 0 := by
      intro i hi j
      have hv : (polarMat W1).mulVecLin (Pi.single j 1) ∈ LinearMap.range (polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1)).mulVecLin :=
        hW1_range ⟨Pi.single j 1, rfl⟩
      rcases hv with ⟨x, hx⟩
      have hent : polarMat W1 i j = ((polarMat W1).mulVecLin (Pi.single j 1)) i := by
        simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
      rw [hent, ← hx]; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
      have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7) → ∀ k : Fin 8, rk2DerivPolarBool 1 i k = false := by decide
      exact Finset.sum_eq_zero fun k _ => by rw [hdec i hi k]; simp [boolToZ2]
    -- 5-line ZMod 2 pf4 contradiction on `{2, 4, 5, 6}`!
    have hpf1 : pf4 (polarMat W1) 2 4 5 6 = 0 := by
      by_contra hne
      have h1 : pf4 (polarMat W1) 2 4 5 6 = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
      have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat W1) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 2 4 5 6 h1
      unfold quadRank at hW1r; omega
    have hpf2 : pf4 (polarMat W2) 2 4 5 6 = 0 := by
      by_contra hne
      have h1 : pf4 (polarMat W2) 2 4 5 6 = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
      have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat W2) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 2 4 5 6 h1
      unfold quadRank at hW2r; omega
    have hW2_eq : ∀ i j : Fin 8, polarMat W2 i j = polarMat W1 i j + polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) i j := fun i j => by
      have h := congr_fun (congr_fun hW12_eq i) j; simp only [Matrix.add_apply] at h
      calc polarMat W2 i j = polarMat W1 i j + (polarMat W1 i j + polarMat W2 i j) := by
            rw [← add_assoc, zmod2_add_self, zero_add]
        _ = polarMat W1 i j + polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) i j := by rw [h]
    have h3_zero : polarMat W1 4 5 = 0 ∨ polarMat W1 2 4 + polarMat W1 4 5 = 0 ∨
        polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 = 0 := by
      simp only [pf4, hW2_eq, rk2_polarMat_eq_bool] at hpf1 hpf2
      have hD : boolToZ2 (rk2DerivPolarBool 1 2 4) = 0 ∧ boolToZ2 (rk2DerivPolarBool 1 5 6) = 0 ∧
          boolToZ2 (rk2DerivPolarBool 1 2 5) = 1 ∧ boolToZ2 (rk2DerivPolarBool 1 4 6) = 1 ∧
          boolToZ2 (rk2DerivPolarBool 1 2 6) = 0 ∧ boolToZ2 (rk2DerivPolarBool 1 4 5) = 0 := by decide
      rw [hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2] at hpf2
      simp only [add_zero] at hpf2
      by_contra hnot; push Not at hnot
      have hd1 : polarMat W1 4 5 = 1 := (zmod2_eq_zero_or_one _).resolve_left hnot.1
      have ha1 : polarMat W1 2 4 + polarMat W1 4 5 = 1 := (zmod2_eq_zero_or_one _).resolve_left hnot.2.1
      have hz1 : polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 = 1 :=
        (zmod2_eq_zero_or_one _).resolve_left hnot.2.2
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hbe : polarMat W1 2 5 + polarMat W1 4 6 = 1 := by
        have hdiff : (polarMat W1 2 4 * polarMat W1 5 6 + polarMat W1 2 5 * polarMat W1 4 6 + polarMat W1 2 6 * polarMat W1 4 5) +
            (polarMat W1 2 4 * polarMat W1 5 6 + (polarMat W1 2 5 + 1) * (polarMat W1 4 6 + 1) + polarMat W1 2 6 * polarMat W1 4 5) = 0 := by
          rw [hpf1, hpf2, add_zero]
        have hcalc : (polarMat W1 2 4 * polarMat W1 5 6 + polarMat W1 2 5 * polarMat W1 4 6 + polarMat W1 2 6 * polarMat W1 4 5) +
            (polarMat W1 2 4 * polarMat W1 5 6 + (polarMat W1 2 5 + 1) * (polarMat W1 4 6 + 1) + polarMat W1 2 6 * polarMat W1 4 5) =
            polarMat W1 2 5 + polarMat W1 4 6 + 1 := by
          calc _ = polarMat W1 2 5 + polarMat W1 4 6 + 1 +
                2 * (polarMat W1 2 4 * polarMat W1 5 6 + polarMat W1 2 5 * polarMat W1 4 6 + polarMat W1 2 6 * polarMat W1 4 5) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [hcalc] at hdiff
        calc polarMat W1 2 5 + polarMat W1 4 6 = (polarMat W1 2 5 + polarMat W1 4 6 + 1) + 1 := by
              rw [add_assoc, zmod2_add_self, add_zero]
          _ = 1 := by rw [hdiff, zero_add]
      have ha0 : polarMat W1 2 4 = 0 := by
        calc polarMat W1 2 4 = (polarMat W1 2 4 + polarMat W1 4 5) + polarMat W1 4 5 := by
              rw [add_assoc, zmod2_add_self, add_zero]
          _ = 1 + 1 := by rw [ha1, hd1]
          _ = 0 := zmod2_add_self _
      have hc1 : polarMat W1 2 6 = 1 := by
        have hsum : polarMat W1 2 6 + (polarMat W1 2 5 + polarMat W1 4 6) + polarMat W1 4 5 = 1 := by
          calc polarMat W1 2 6 + (polarMat W1 2 5 + polarMat W1 4 6) + polarMat W1 4 5
              = polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 := by ring
            _ = 1 := hz1
        rw [hbe, hd1] at hsum; simpa [add_assoc, zmod2_add_self] using hsum
      have he_eq : polarMat W1 4 6 = polarMat W1 2 5 + 1 := by
        calc polarMat W1 4 6 = (polarMat W1 2 5 + polarMat W1 4 6) + polarMat W1 2 5 := by
              rw [add_comm (polarMat W1 2 5), add_assoc, zmod2_add_self, add_zero]
          _ = polarMat W1 2 5 + 1 := by rw [hbe, add_comm]
      rw [ha0, hd1, hc1, he_eq] at hpf1
      have hsq : polarMat W1 2 5 * (polarMat W1 2 5 + 1) = 0 := by
        calc polarMat W1 2 5 * (polarMat W1 2 5 + 1) = polarMat W1 2 5 * polarMat W1 2 5 + polarMat W1 2 5 := by ring
          _ = 0 := by rw [zmod2_mul_self, zmod2_add_self]
      rw [zero_mul, zero_add, hsq, zero_add, mul_one] at hpf1
      exact one_ne_zero hpf1
    -- Helper: prove `IsAffine (g ∘ ι)` from vanishing of `(linMat ι)ᵀ * M * linMat ι` on `D_128, W1, D_1`!
    have hkill_of_van : ∀ (ι : Vec 3 →ₗ[ZMod 2] Vec 8),
        (linMat ι)ᵀ * polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) * linMat ι = 0 →
        (linMat ι)ᵀ * polarMat W1 * linMat ι = 0 →
        (linMat ι)ᵀ * polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) * linMat ι = 0 →
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1 →
        False := by
      intro ι h128v hW1v h1v h3
      refine hkill_allq_sub hallq ι (fun t => ?_) h3
      have hgtq : IsQuad (P3'.gateFun t) := by fin_cases t <;> [exact hallq.1; exact hallq.2.1; exact hallq.2.2]
      rw [isAffine_iff_isQuad_polarMat_zero]
      refine ⟨by simpa using isQuad_comp_affine 0 ι hgtq, ?_⟩
      have hcomp := polarMat_comp_affine 0 ι hgtq; simp only [zero_add] at hcomp; rw [hcomp]
      rcases hsp' _ (gateFun_mem_wireSpan_of_lt P3' t t.isLt) with ⟨c0, c1, c2, hpmt⟩
      have hW2v : (linMat ι)ᵀ * polarMat W2 * linMat ι = 0 := by
        have hsum : polarMat W2 = polarMat W1 + polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) := by
          ext i j; exact hW2_eq i j
        rw [hsum, Matrix.mul_add, Matrix.add_mul, hW1v, h1v, add_zero]
      rw [hpmt, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        h128v, hW1v, hW2v]; simp
    have hW1_sym : ∀ i j : Fin 8, polarMat W1 i j = polarMat W1 j i := fun i j => polarForm_symm _ _ _
    have hW1_diag : ∀ i : Fin 8, polarMat W1 i i = 0 := fun i => polarForm_self _ _
    rcases h3_zero with hx0 | hy0 | hz0
    · let ι1 : Vec 3 →ₗ[ZMod 2] Vec 8 :=
        { toFun := fun v => ![0, v 0, 0, 0, v 1, v 2, 0, 0]
          map_add' := fun x y => by ext i; fin_cases i <;> simp
          map_smul' := fun r x => by ext i; fin_cases i <;> simp }
      refine hkill_of_van ι1 ?_ ?_ ?_ (by simp [f2Deriv, det3_rk2_a1, ι1])
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, ι1, Matrix.zero_apply]
        fin_cases a <;> fin_cases b <;> decide
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, ι1, Matrix.zero_apply, Fin.sum_univ_eight]
        fin_cases a <;> fin_cases b <;>
          simp [hW1_zero_out 1 (by simp), hW1_sym _ 1, hW1_diag, hx0, hW1_sym 5 4]
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, ι1, Matrix.zero_apply]
        fin_cases a <;> fin_cases b <;> decide
    · let ι2 : Vec 3 →ₗ[ZMod 2] Vec 8 :=
        { toFun := fun v => ![0, v 0, v 2, 0, v 1, v 2, 0, 0]
          map_add' := fun x y => by ext i; fin_cases i <;> simp
          map_smul' := fun r x => by ext i; fin_cases i <;> simp }
      refine hkill_of_van ι2 ?_ ?_ ?_ (by simp [f2Deriv, det3_rk2_a1, ι2])
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, ι2, Matrix.zero_apply]
        fin_cases a <;> fin_cases b <;> decide
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, ι2, Matrix.zero_apply, Fin.sum_univ_eight]
        fin_cases a <;> fin_cases b <;>
          simp [hW1_zero_out 1 (by simp), hW1_sym _ 1, hW1_diag, hW1_sym 4 2, hW1_sym 5 4, hW1_sym 5 2,
            zmod2_add_self, hy0, add_comm]
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, ι2, Matrix.zero_apply]
        fin_cases a <;> fin_cases b <;> decide
    · let ι3 : Vec 3 →ₗ[ZMod 2] Vec 8 :=
        { toFun := fun v => ![0, v 0, v 1, 0, v 1, v 2, v 2, 0]
          map_add' := fun x y => by ext i; fin_cases i <;> simp
          map_smul' := fun r x => by ext i; fin_cases i <;> simp }
      refine hkill_of_van ι3 ?_ ?_ ?_ (by simp [f2Deriv, det3_rk2_a1, ι3])
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, ι3, Matrix.zero_apply]
        fin_cases a <;> fin_cases b <;> decide
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, ι3, Matrix.zero_apply, Fin.sum_univ_eight]
        fin_cases a <;> fin_cases b <;>
          simp [hW1_zero_out 1 (by simp), hW1_sym _ 1, hW1_diag, hW1_sym 4 2, hW1_sym 5 2, hW1_sym 6 2,
            hW1_sym 5 4, hW1_sym 6 4, hW1_sym 6 5, zmod2_add_self]
        · calc polarMat W1 2 5 + polarMat W1 4 5 + (polarMat W1 2 6 + polarMat W1 4 6)
              = polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 := by ring
            _ = 0 := hz0
        · calc polarMat W1 2 5 + polarMat W1 2 6 + (polarMat W1 4 5 + polarMat W1 4 6)
              = polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 := by ring
            _ = 0 := hz0
      · ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, ι3, Matrix.zero_apply]
        fin_cases a <;> fin_cases b <;> decide
  · -- Subcases `r2 ∈ {4, 48}`!
    by_cases hall : IsQuad (P3'.gateFun 1) ∧ IsQuad (P3'.gateFun 2)
    · have hg0q : IsQuad (P3'.gateFun 0) :=
        (P3'.gateFun_eq_mul 0) ▸ isAffine_mul_isQuad (wireSpan_zero_isAffine P3' _ (gateLhs_mem_wireSpan P3' 0))
          (wireSpan_zero_isAffine P3' _ (gateRhs_mem_wireSpan P3' 0))
      rcases three_gate_all_quad_span3 P3' hg0q hall.1 hall.2 with
        ⟨B₀, B₁, B₂, hB0q, hB1q, hB2q, hr0, hr1, hr2, hsp, _⟩
      have hrk_r2 : 4 ≤ quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1) := by
        rcases hr2_448 with rfl | rfl
        · exact rk2_rep_rank_ge_4 4 (Or.inr (Or.inr (Or.inl rfl)))
        · exact rk2_rep_rank_ge_4 48 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hrk_sum : 4 ≤ (polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) +
          polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).rank := by
        have hpf : ∀ (a : Fin 256) (i j k l : Fin 8),
            (xor (xor (and (xor (rk2DerivPolarBool a i j) (rk2DerivPolarBool 128 i j))
                           (xor (rk2DerivPolarBool a k l) (rk2DerivPolarBool 128 k l)))
                      (and (xor (rk2DerivPolarBool a i k) (rk2DerivPolarBool 128 i k))
                           (xor (rk2DerivPolarBool a j l) (rk2DerivPolarBool 128 j l))))
                 (and (xor (rk2DerivPolarBool a i l) (rk2DerivPolarBool 128 i l))
                      (xor (rk2DerivPolarBool a j k) (rk2DerivPolarBool 128 j k))) = true) →
            4 ≤ (polarMat (f2Deriv (fin256ToVec a) det3_rk2_a1) +
                 polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).rank := by
          intro a i j k l hdec
          refine pf4_eq_one_imp_rank_ge_4 _
            (fun t => by simp [Matrix.add_apply, polarMat, polarForm_self])
            (fun t s => by simp [Matrix.add_apply, polarMat, polarForm_symm]) i j k l ?_
          simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, ← boolToZ2_xor, ← boolToZ2_and, hdec]; rfl
        rcases hr2_448 with rfl | rfl
        · exact hpf 4 0 3 5 6 (by decide)
        · exact hpf 48 0 1 2 4 (by decide)
      -- Show there exist `W1, W2` (rk ≤ 2) with `W1 + W2 = D_r2` OR `W1 + W2 = D_r2 + D_128`,
      -- AND `{D_128, W1, W2}` span `polarMat` of `wireSpan P3' 3`!
      rcases hsp _ hD128_mem' with ⟨a0, a1, a2, hpm128⟩
      rcases hsp _ hDr2_mem' with ⟨b0, b1, b2, hpmr2⟩
      have hnot0_128 : polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) ≠ 0 := by
        intro h0; have h13 := congr_fun (congr_fun h0 1) 3; rw [rk2_polarMat_eq_bool] at h13
        exact one_ne_zero (by rw [← h13]; decide)
      have hbad_r2 : ∀ W : BFun 8, quadRank W ≤ 2 → polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) = polarMat W → False := by
        intro W hW hEq; unfold quadRank at hrk_r2 hW; rw [hEq] at hrk_r2; omega
      have hbad_sum : ∀ W : BFun 8, quadRank W ≤ 2 →
          polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) = polarMat W → False := by
        intro W hW hEq; unfold quadRank at hW; rw [hEq] at hrk_sum; omega
      have hsplit : ∃ (useSum : Bool) (W1 W2 : BFun 8), IsQuad W1 ∧ IsQuad W2 ∧ quadRank W1 ≤ 2 ∧ quadRank W2 ≤ 2 ∧
          polarMat W1 + polarMat W2 = (if useSum then polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) +
            polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) else polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1)) ∧
          (∀ Q ∈ wireSpan P3' 3, ∃ c0 c1 c2 : ZMod 2,
            polarMat Q = c0 • polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) + c1 • polarMat W1 + c2 • polarMat W2) := by
        have hpm_s : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) =
            (b0 + a0) • polarMat B₀ + (b1 + a1) • polarMat B₁ + (b2 + a2) • polarMat B₂ := by
          rw [hpmr2, hpm128]; ext i j; simp; ring
        have hbad0 : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) ≠ 0 := by
          intro h0; unfold quadRank at hrk_r2; rw [h0, Matrix.rank_zero] at hrk_r2; omega
        have hbad0s : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) ≠ 0 := by
          intro h0; rw [h0, Matrix.rank_zero] at hrk_sum; omega
        rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one a2 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b2 with rfl | rfl
        all_goals
          try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpm128; exact (hnot0_128 hpm128).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad0 hpmr2).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad0s hpm_s).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad_r2 B₀ hr0 hpmr2).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad_r2 B₁ hr1 hpmr2).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad_r2 B₂ hr2 hpmr2).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad_sum B₀ hr0 hpm_s).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad_sum B₁ hr1 hpm_s).elim)
          try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad_sum B₂ hr2 hpm_s).elim)
        · -- a=(0,0,1), b=(1,1,0) -> W1=B₀, W2=B₁, useSum=false
          refine ⟨false, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          exact ⟨c2, c0, c1, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, one_smul]; abel⟩
        · -- a=(0,0,1), b=(1,1,1) -> W1=B₀, W2=B₁, useSum=true
          refine ⟨true, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa [zmod2_add_self] using hpm_s.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          exact ⟨c2, c0, c1, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, one_smul]; abel⟩
        · -- a=(0,1,0), b=(1,0,1) -> W1=B₀, W2=B₂, useSum=false
          refine ⟨false, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          exact ⟨c1, c0, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, add_zero, one_smul]; abel⟩
        · -- a=(0,1,0), b=(1,1,1) -> W1=B₀, W2=B₂, useSum=true
          refine ⟨true, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa [zmod2_add_self] using hpm_s.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          exact ⟨c1, c0, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, add_zero, one_smul]; abel⟩
        · -- a=(0,1,1), b=(1,0,1) -> D_128=B₁+B₂, D_r2=B₀+B₂ -> useSum=false, W1=B₀, W2=B₂
          refine ⟨false, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          refine ⟨c1, c0, c1 + c2, ?_⟩
          rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
              = c1 * (polarMat B₁ i j + polarMat B₂ i j) + c0 * polarMat B₀ i j + (c1 + c2) * polarMat B₂ i j +
                2 * (c1 * polarMat B₂ i j) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        · -- a=(0,1,1), b=(1,1,0) -> D_128=B₁+B₂, D_r2=B₀+B₁ -> useSum=false, W1=B₀, W2=B₁
          refine ⟨false, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          refine ⟨c2, c0, c1 + c2, ?_⟩
          rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
              = c2 * (polarMat B₁ i j + polarMat B₂ i j) + c0 * polarMat B₀ i j + (c1 + c2) * polarMat B₁ i j +
                2 * (c2 * polarMat B₁ i j) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        · -- a=(1,0,0), b=(0,1,1) -> W1=B₁, W2=B₂, useSum=false
          refine ⟨false, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          exact ⟨c0, c1, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, add_zero, one_smul]⟩
        · -- a=(1,0,0), b=(1,1,1) -> W1=B₁, W2=B₂, useSum=true
          refine ⟨true, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa [zmod2_add_self] using hpm_s.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          exact ⟨c0, c1, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, add_zero, one_smul]⟩
        · -- a=(1,0,1), b=(0,1,1) -> W1=B₁, W2=B₂, useSum=false
          refine ⟨false, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          refine ⟨c0, c1, c0 + c2, ?_⟩
          rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
              = c0 * (polarMat B₀ i j + polarMat B₂ i j) + c1 * polarMat B₁ i j + (c0 + c2) * polarMat B₂ i j +
                2 * (c0 * polarMat B₂ i j) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        · -- a=(1,0,1), b=(1,1,0) -> W1=B₀, W2=B₁, useSum=false
          refine ⟨false, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          refine ⟨c2, c0 + c2, c1, ?_⟩
          rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
              = c2 * (polarMat B₀ i j + polarMat B₂ i j) + (c0 + c2) * polarMat B₀ i j + c1 * polarMat B₁ i j +
                2 * (c2 * polarMat B₀ i j) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        · -- a=(1,1,0), b=(0,1,1) -> W1=B₁, W2=B₂, useSum=false
          refine ⟨false, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          refine ⟨c0, c0 + c1, c2, ?_⟩
          rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
              = c0 * (polarMat B₀ i j + polarMat B₁ i j) + (c0 + c1) * polarMat B₁ i j + c2 * polarMat B₂ i j +
                2 * (c0 * polarMat B₁ i j) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        · -- a=(1,1,0), b=(1,0,1) -> W1=B₀, W2=B₂, useSum=false
          refine ⟨false, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
          rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
          refine ⟨c1, c0 + c1, c2, ?_⟩
          rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
              = c1 * (polarMat B₀ i j + polarMat B₁ i j) + (c0 + c1) * polarMat B₀ i j + c2 * polarMat B₂ i j +
                2 * (c1 * polarMat B₀ i j) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
      rcases hsplit with ⟨useSum, W1, W2, hW1q, hW2q, hW1r, hW2r, hW12_eq, hsp'⟩
      have hge4_targ : 4 ≤ (polarMat W1 + polarMat W2).rank := by
        rw [hW12_eq]; cases useSum
        · exact hrk_r2
        · exact hrk_sum
      have hW_ranges := range_le_of_rank_add_ge_four (polarMat W1) (polarMat W2) hW1r hW2r hge4_targ
      -- Universal finisher for all 4 `(r2, useSum)` combinations via `alt_pullback_zero_of_range_le_one_func`!
      have hfinish : ∀ (ι : Vec 3 →ₗ[ZMod 2] Vec 8) (s : Vec 3),
          (linMat ι)ᵀ * polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) * linMat ι = 0 →
          (∀ v ∈ LinearMap.range (polarMat W1 + polarMat W2).mulVecLin, ∃ c : ZMod 2, ∀ u : Vec 3, ι u ⬝ᵥ v = c * (s ⬝ᵥ u)) →
          f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1 →
          False := by
        intro ι s h128v hone h3
        have hW1_aff := alt_pullback_zero_of_range_le_one_func W1 hW1q ι s (fun v hv => hone v (hW_ranges.1 hv))
        have hW2_aff := alt_pullback_zero_of_range_le_one_func W2 hW2q ι s (fun v hv => hone v (hW_ranges.2 hv))
        have hW1v : (linMat ι)ᵀ * polarMat W1 * linMat ι = 0 := by
          have h1 := ((isAffine_iff_isQuad_polarMat_zero _).mp hW1_aff).2
          have h2 := polarMat_comp_affine 0 ι hW1q; simp only [zero_add] at h2; rwa [h2] at h1
        have hW2v : (linMat ι)ᵀ * polarMat W2 * linMat ι = 0 := by
          have h1 := ((isAffine_iff_isQuad_polarMat_zero _).mp hW2_aff).2
          have h2 := polarMat_comp_affine 0 ι hW2q; simp only [zero_add] at h2; rwa [h2] at h1
        refine hkill_allq_sub ⟨hg0q, hall.1, hall.2⟩ ι (fun t => ?_) h3
        have hgtq : IsQuad (P3'.gateFun t) := by fin_cases t <;> [exact hg0q; exact hall.1; exact hall.2]
        rw [isAffine_iff_isQuad_polarMat_zero]
        refine ⟨by simpa using isQuad_comp_affine 0 ι hgtq, ?_⟩
        have hcomp := polarMat_comp_affine 0 ι hgtq; simp only [zero_add] at hcomp; rw [hcomp]
        rcases hsp' _ (gateFun_mem_wireSpan_of_lt P3' t t.isLt) with ⟨c0, c1, c2, hpmt⟩
        rw [hpmt, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
          Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          h128v, hW1v, hW2v]; simp
      rcases hr2_448 with rfl | rfl <;> cases useSum
      · -- (r2 = 4, useSum = false): `ι(b,f,g) = ![0,b,0,0,f,g,0,0]`, `s = ![0,0,1]`
        let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
          { toFun := fun v => ![0, v 0, 0, 0, v 1, v 2, 0, 0]
            map_add' := fun x y => by ext i; fin_cases i <;> simp
            map_smul' := fun r x => by ext i; fin_cases i <;> simp }
        refine hfinish ι ![0, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
            rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
          (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
        rw [hW12_eq] at hv; rcases hv with ⟨x, rfl⟩
        refine ⟨(polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVecLin x 5, fun u => ?_⟩
        have hv14 : (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVecLin x 1 = 0 ∧
            (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVecLin x 4 = 0 := by
          have hd : ∀ i : Fin 8, (i = 1 ∨ i = 4) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
          refine ⟨?_, ?_⟩ <;> (simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool];
            exact Finset.sum_eq_zero fun j _ => by rw [hd _ (by simp) j]; simp [boolToZ2])
        simp [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, hv14.1, hv14.2, mul_comm]
      · -- (r2 = 4, useSum = true): `ι(b,f,g) = ![0,b,0,0,f,g,b,0]`, `s = ![0,0,1]`
        let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
          { toFun := fun v => ![0, v 0, 0, 0, v 1, v 2, v 0, 0]
            map_add' := fun x y => by ext i; fin_cases i <;> simp
            map_smul' := fun r x => by ext i; fin_cases i <;> simp }
        refine hfinish ι ![0, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
            rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
          (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
        rw [hW12_eq] at hv; rcases hv with ⟨x, rfl⟩
        refine ⟨((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 5, fun u => ?_⟩
        have hv16 : ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 1 =
            ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 6 := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
          have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 4 1 j) (rk2DerivPolarBool 128 1 j) =
              xor (rk2DerivPolarBool 4 6 j) (rk2DerivPolarBool 128 6 j) := by decide
          exact Finset.sum_congr rfl fun j _ => by simp only [← boolToZ2_xor, hd j]
        have hv4 : ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 4 = 0 := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
          have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 4 4 j) (rk2DerivPolarBool 128 4 j) = false := by decide
          exact Finset.sum_eq_zero fun j _ => by simp only [← boolToZ2_xor, hd j]; simp [boolToZ2]
        simp only [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hv4, hv16, zero_mul, mul_zero, zero_add, add_zero, one_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc u 0 * ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 6) +
              u 2 * ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 5) +
              u 0 * ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 6)
            = ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 5) * u 2 +
              2 * (u 0 * ((polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 6)) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      · -- (r2 = 48, useSum = false): `ι(c,d,h) = ![0,0,c,d,0,0,h,0]`, `s = ![1,0,1]`
        let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
          { toFun := fun v => ![0, 0, v 0, v 1, 0, 0, v 2, 0]
            map_add' := fun x y => by ext i; fin_cases i <;> simp
            map_smul' := fun r x => by ext i; fin_cases i <;> simp }
        refine hfinish ι ![1, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
            rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
          (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
        rw [hW12_eq] at hv; rcases hv with ⟨x, rfl⟩
        refine ⟨(polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVecLin x 2, fun u => ?_⟩
        have hv3 : (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVecLin x 3 = 0 := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
          have hd : ∀ j : Fin 8, rk2DerivPolarBool 48 3 j = false := by decide
          exact Finset.sum_eq_zero fun j _ => by rw [hd j]; simp [boolToZ2]
        have hv26 : (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVecLin x 6 =
            (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVecLin x 2 := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
          have hd : ∀ j : Fin 8, rk2DerivPolarBool 48 6 j = rk2DerivPolarBool 48 2 j := by decide
          exact Finset.sum_congr rfl fun j _ => by rw [hd j]
        simp [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, hv3, hv26]; ring
      · -- (r2 = 48, useSum = true): `ι(c,d,h) = ![0,0,c,d,d,0,h,0]`, `s = ![1,0,1]`
        let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
          { toFun := fun v => ![0, 0, v 0, v 1, v 1, 0, v 2, 0]
            map_add' := fun x y => by ext i; fin_cases i <;> simp
            map_smul' := fun r x => by ext i; fin_cases i <;> simp }
        refine hfinish ι ![1, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
            rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
          (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
        rw [hW12_eq] at hv; rcases hv with ⟨x, rfl⟩
        refine ⟨((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 2, fun u => ?_⟩
        have hv34 : ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 3 =
            ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 4 := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
          have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 48 3 j) (rk2DerivPolarBool 128 3 j) =
              xor (rk2DerivPolarBool 48 4 j) (rk2DerivPolarBool 128 4 j) := by decide
          exact Finset.sum_congr rfl fun j _ => by simp only [← boolToZ2_xor, hd j]
        have hv26 : ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 6 =
            ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x) 2 := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
          have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 48 6 j) (rk2DerivPolarBool 128 6 j) =
              xor (rk2DerivPolarBool 48 2 j) (rk2DerivPolarBool 128 2 j) := by decide
          exact Finset.sum_congr rfl fun j _ => by simp only [← boolToZ2_xor, hd j]
        simp only [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hv34, hv26, zero_mul, mul_zero, zero_add, add_zero, one_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc u 0 * ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 2) +
              u 1 * ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 4) +
              u 1 * ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 4) +
              u 2 * ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 2)
            = ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 2) * (u 0 + u 2) +
              2 * (u 1 * ((polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x 4)) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
    · exact rk2_caseA_ei_nonquad_kill P3' r2 hr2_448 hall hD128_mem' hDr2_mem' Q₀' L₃' R₃' L₄' R₄'
        hQ₀' hL₃' hR₃' hL₄' hR₄' hfeq'
