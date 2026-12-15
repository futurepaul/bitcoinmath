module

public import RhoFloor.Frontier.Track89Transvection
public import RhoFloor.Frontier.Track89Dual

@[expose] public section
namespace RhoFloor.Track89

open Module Finset
noncomputable section

abbrev Ambient (r : ℕ) := Fin r → Bit
abbrev Changes (r : ℕ) := Ambient r ≃ₗ[Bit] Ambient r

variable {r d : ℕ} {I J K L : Type} [Fintype I] [Fintype J]

structure Frame (r : ℕ) (Y : I → J → Bit) where
  row : I → Dual Bit (Ambient r)
  col : J → Ambient r
  rows : LinearIndependent Bit row
  cols : LinearIndependent Bit col
  eqn : ∀ i j, row i (col j) = Y i j

theorem make_frame (Y : I → J → Bit) (hr : Fintype.card I + Fintype.card J ≤ r) :
    Nonempty (Frame r Y) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (I ⊕ J) ≤ Fintype.card (Fin r) by simpa using hr)
  let a (i : I) : Dual Bit (Ambient r) := LinearMap.proj (e (.inl i))
  let b (j : J) : Ambient r := fun k =>
    if k = e (.inr j) then 1 else ∑ i, if k = e (.inl i) then Y i j else 0
  refine ⟨a,b,?_,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h := DFunLike.congr_fun hg (Pi.single (e (.inl i)) 1)
    simpa [LinearMap.sum_apply,a,Pi.single_apply] using h
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h := congrFun hg (e (.inr j))
    simpa [Finset.sum_apply,b] using h
  simp [a,b]

theorem sa_frames (Y : I → J → Bit) (hr : 2*d ≤ r)
    (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ d) : Nonempty (Frame r Y) :=
  make_frame _ (by omega)

theorem gl_finite (r : ℕ) : Finite (Changes r) :=
  Finite.of_injective (fun e : Changes r => (e : Ambient r → Ambient r))
    (by intro e f h; exact LinearEquiv.ext (congrFun h))

variable [Fintype (Changes r)] {Y : I → J → Bit}

def frameLaw (F : Frame r Y)
    (test : (I → Dual Bit (Ambient r)) → (J → Ambient r) → ℝ) : ℝ :=
  (∑ g : Changes r, test (fun i => g.symm.dualMap (F.row i)) (fun j => g (F.col j))) /
    Fintype.card (Changes r)

omit [Fintype I] [Fintype J] in
theorem frame_checks (F : Frame r Y)
    (test : (I → Dual Bit (Ambient r)) → (J → Ambient r) → ℝ)
    (h : ∀ a b, (∀ i j, a i (b j) = Y i j) → 0 ≤ test a b) :
    frameLaw F (fun _ _ => 1) = 1 ∧ 0 ≤ frameLaw F test := by
  have hn : 0 < (Fintype.card (Changes r) : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨by simp [frameLaw,hn.ne'],div_nonneg (sum_nonneg ?_) hn.le⟩
  exact fun g _ => h _ _ (by simp [F.eqn])

omit [Fintype I] [Fintype J] in
theorem frame_projection [Fintype K] [Fintype L] (F : Frame r Y)
    (u : K ↪ I) (v : L ↪ J) (G : Frame r (fun k l => Y (u k) (v l)))
    (test : (K → Dual Bit (Ambient r)) → (L → Ambient r) → ℝ) :
    frameLaw F (fun a b => test (a ∘ u) (b ∘ v)) = frameLaw G test := by
  obtain ⟨e,he,hf⟩ := paired_frames (F.row ∘ u) G.row (F.col ∘ v) G.col
    (F.rows.comp u u.injective) (F.cols.comp v v.injective) G.rows G.cols
    (fun i j => (F.eqn _ _).trans (G.eqn i j).symm)
  unfold frameLaw
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight e.symm)
  intro g
  change test _ _ = test (fun i => (g*e.symm).symm.dualMap (G.row i)) (fun j => (g*e.symm) (G.col j))
  congr 1
  · funext i
    apply LinearMap.ext
    intro x
    change F.row (u i) (g.symm x) = G.row i (e (g.symm x))
    exact (hf i _).symm
  funext j
  change g ((F.col ∘ v) j) = g (e.symm (G.col j))
  rw [← he,e.symm_apply_apply]
