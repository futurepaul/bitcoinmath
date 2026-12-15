module
public import RhoFloor.Frontier.Track91Unequal

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

variable {K L : Type} [Fintype K] {F : Word K → Word L} {b t r : ℕ}

omit [Fintype K] in
theorem copy_program (h : Computes (copies b F) t) :
    ∃ W, Program (A (fun _ : Fin b => K) univ) t W ∧
      Solves univ (fun _ : Fin b => F) W := by
  let e (x : Grid (fun _ : Fin b => K)) (p : Fin b × K) := x p.1 p.2
  obtain ⟨P,p,hp⟩ := h
  have a : (vars (Fin b × K)).map (pull e) = A (fun _ : Fin b => K) univ := by
    unfold vars pull
    rw [subst_aff]
    refine le_antisymm (aff_le unitA fun j => ?_) (bank_le (aff_one _) ?_)
    · exact bank_mem (V := fun _ => vars K) (mem_univ j.1) (aff_mem _ j.2)
    intro i _
    change vars K ≤ (aff (fun j => coords id j ∘ e)).comap (liftAt (fun _ : Fin b => K) i)
    apply map_le_iff_le_comap.mp
    unfold liftAt pull vars
    rw [subst_aff]
    exact aff_le (aff_one _) fun j => aff_mem _ (i,j)
  have q := precompose p e
  change Program ((vars _).map (pull e)) _ _ at q
  rw [a] at q
  exact ⟨_,q,fun i _ j => ⟨_,hp (aff_mem _ (i,j)),rfl⟩⟩

theorem copies_exact (b : ℕ) (hr : 0 < r) (hl : r ≤ cubicRank F)
    (hu : Computes F (r+1)) : Exact (copies b F) ((r+1)*b) := by
  rw [mul_comm]
  refine ⟨copies_cost hu,?_⟩
  intro t h
  obtain ⟨W,p,hp⟩ := copy_program h
  obtain ⟨ht,hd⟩ := unequal_bound p hp (fun _ _ => hr.trans_le hl)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hd
  exact (Nat.mul_le_mul_left b (Nat.succ_le_succ hl)).trans (hd.trans ht)

theorem inversion_copies (b : ℕ) : Exact (copies b inv4) (5*b) :=
  copies_exact b (by decide) inv4_rank inv4_cost

attribute [local instance] Fin.instCommRing

-- Recover the two rank certificates which are local to the pair proofs in Track 84.
theorem inverse_chi_copies (b : ℕ) : Exact (copies b (chiPerm 2).symm) (6*b) := by
  let e := rotation 2
  let D := (rowDetect 2).comp (LinearMap.funLeft B B (shuffle e))
  have hr : 5 ≤ cubicRank (chiPerm 2).symm := by
    apply rank_witness _ D
    · intro f hf
      apply row_low (m := 2) (f := f ∘ shuffle e)
      exact restrict_power (v := coords (id : RingBits 2 → _)) (U := vars (RingIx 2)) (shuffle e)
        (aff_one _) (fun i => aff_mem (coords id) (e.symm i)) hf
    intro i
    refine ⟨_,aff_mem _ (e (i + (2 : ℕ))),?_⟩
    have he : coords (chiPerm 2).symm (e (i + (2 : ℕ))) ∘ shuffle e =
        coords (rowBack 2) (i + (2 : ℕ)) := by
      ext x
      change shuffle e (rowBack 2 ((shuffle e).symm (shuffle e x))) _ = _
      rw [Equiv.symm_apply_apply]
      simp [shuffle,coords]
    intro j
    change rowDetect 2 (coords (chiPerm 2).symm (e (i + (2 : ℕ))) ∘ shuffle e) j = _
    rw [he]; exact row_identity (by decide) i j
  exact copies_exact b (by decide) hr (odd_keccak (m := 2) (by decide)).2.2.1.1


theorem section_copies (n : ℕ) :
    SectionOf (copies n (cyclic 3)) (copies n H3) ∧ Exact (copies n H3) (4*n) := by
  let b (i : Fin 3) := i-1
  let s (i : Fin 3) := univ.erase (b i)
  obtain ⟨D,hl,hf⟩ := cycle_witness (d := 1) (μ := id) (G := H3) (twoPass_section _)
    id b Function.injective_id s (by decide) (by decide) (by decide)
    (fun i => pin (b i) i (s i)) (fun i => pin_aff (b i) i (s i)) (fun _ _ => rfl)
  have hr : 3 ≤ cubicRank H3 := rank_witness H3 D hl hf
  exact ⟨copies_section cyclic_pair.1,copies_exact n (by decide) hr cyclic_pair.2.1.1⟩

end RhoFloor.Track91
