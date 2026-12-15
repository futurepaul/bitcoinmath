module

public import RhoFloor.Frontier.Track83SOS
public import RhoFloor.Frontier.Track83Bins
public import RhoFloor.Frontier.Track73Coverage

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

variable {ι J : Type} [Fintype ι] [Fintype J] {greedy : Bool}
    {C k : ℕ} {a u p : ℚ}

def Family (k : ℕ) (G : Cube ι → Cube J) :=
  ∀ i, ShapeAt k (fun x => G x i)

def Mixed (k : ℕ) (G : Cube ι → Cube J) :=
  ∀ i, UAC (fun x => G x i) ∨ ShapeAt 3 (fun x => G x i) ∨ ShapeAt k (fun x => G x i)

theorem pure_plan (G : Cube ι → Cube J) (hf : Family k G) (hk : 2 ≤ k) (ha : 0 < a)
    (plan : Plan greedy C u p (envelope a (2*(k:ℚ)-3) u))
    (hn : C*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  apply_plan plan G (fun i => fits_shape hk (hf i) ha plan.1 (fun _ _ _ => le_rfl)) hn

theorem mixture_plan (G : Cube ι → Cube J) (hf : Mixed k G) (hk : 2 ≤ k) (ha : 0 < a)
    (plan : Plan greedy C u p (envelope a (2*(k:ℚ)-3) u))
    {a₃ : ℚ} (ha₃ : 0 < a₃)
    (hd : ∀ c, 0 ≤ c → c < 1 → envelope a₃ 3 u c ≤ envelope a (2*(k:ℚ)-3) u c)
    (hn : Fintype.card ι + C*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G := by
  classical
  let A := univ.filter fun i => UAC (fun x => G x i)
  by_cases h : Fintype.card ι + 1 ≤ A.card
  · apply project_avoid G (fun i : A => i.val) Subtype.val_injective
    exact uac_avoid (fun i : A => fun x => G x i) (fun _ => id)
      (fun i => (mem_filter.mp i.property).2) (by rwa [Fintype.card_coe])
  apply project_avoid G (fun i : ↥(Aᶜ) => i.val) Subtype.val_injective
  refine apply_plan plan _ (fun i => ?_) (by rw [Fintype.card_coe,card_compl]; omega)
  rcases (hf i).resolve_left (fun e =>
    mem_compl.mp i.property (mem_filter.mpr ⟨mem_univ _,e⟩)) with he|he
  · exact fits_shape (by decide) he ha₃ plan.1 (by norm_num; exact hd)
  exact fits_shape hk he ha plan.1 (fun _ _ _ => le_rfl)

variable (G : Cube ι → Cube J)

theorem pure19 (hf : Family 3 G)
    (hn : 19*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  pure_plan G hf (by decide) (a := 5/2) (C := 19)
    (u := 7/25) (p := 31/10) (greedy := false) (by norm_num)
    (by norm_num; exact arbitrary3) hn

theorem pure33 (hf : Family 4 G)
    (hn : 33*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  pure_plan G hf (by decide) (a := 7/2) (C := 33)
    (u := 1/5) (p := 41/10) (greedy := false) (by norm_num)
    (by norm_num; exact arbitrary4) hn

theorem pure54 (hf : Family 5 G)
    (hn : 54*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  pure_plan G hf (by decide) (a := 9/2) (C := 54)
    (u := 4/25) (p := 53/10) (greedy := false) (by norm_num)
    (by norm_num; exact arbitrary5) hn

theorem pure12 (hf : Family 3 G)
    (hn : 12*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  pure_plan G hf (by decide) (a := 2) (C := 12)
    (u := 1/3) (p := 2) (greedy := true) (by norm_num)
    (by norm_num; exact greedy12) hn

theorem pure20 (hf : Family 4 G)
    (hn : 20*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  pure_plan G hf (by decide) (a := 14/5) (C := 20)
    (u := 13/50) (p := 5/2) (greedy := true) (by norm_num)
    (by norm_num; exact greedy20) hn

theorem pure9 (hf : Family 3 G)
    (hn : 9*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  pure_plan G hf (by decide) (a := 9/5) (C := 9)
    (u := 9/25) (p := 7/5) (greedy := true) (by norm_num)
    (by norm_num; exact greedy9) hn

theorem pure16 (hf : Family 4 G)
    (hn : 16*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G :=
  pure_plan G hf (by decide) (a := 11/4) (C := 16)
    (u := 27/100) (p := 17/10) (greedy := true) (by norm_num)
    (by norm_num; exact greedy16) hn

theorem mixed34 (hf : Mixed 4 G)
    (hn : 34*Fintype.card ι+33 ≤ Fintype.card J) : Avoid G := by
  refine mixture_plan G hf (by decide) (a := 7/2) (a₃ := 5/2) (C := 33)
    (u := 1/5) (p := 41/10) (greedy := false) (by norm_num)
    (by norm_num; exact arbitrary4) (by norm_num) ?_ (by omega)
  intro c hc hl
  unfold envelope
  apply max_le <;> rw [le_max_iff] <;> norm_num [shell] <;> by_contra! he <;> linarith

theorem mixed21 (hf : Mixed 4 G)
    (hn : 21*Fintype.card ι+20 ≤ Fintype.card J) : Avoid G := by
  refine mixture_plan G hf (by decide) (a := 14/5) (a₃ := 2) (C := 20)
    (u := 13/50) (p := 5/2) (greedy := true) (by norm_num)
    (by norm_num; exact greedy20) (by norm_num) ?_ (by omega)
  intro c hc hl
  unfold envelope
  apply max_le <;> rw [le_max_iff] <;> norm_num [shell] <;> by_contra! he <;> linarith

theorem mixed17 (hf : Mixed 4 G)
    (hn : 17*Fintype.card ι+16 ≤ Fintype.card J) : Avoid G := by
  refine mixture_plan G hf (by decide) (a := 11/4) (a₃ := 9/5) (C := 16)
    (u := 27/100) (p := 17/10) (greedy := true) (by norm_num)
    (by norm_num; exact greedy16) (by norm_num) ?_ (by omega)
  intro c hc hl
  unfold envelope
  apply max_le <;> rw [le_max_iff] <;> norm_num [shell] <;> by_contra! he <;> linarith

theorem mixed10 (hf : Mixed 3 G)
    (hn : 10*Fintype.card ι+9 ≤ Fintype.card J) : Avoid G := by
  refine mixture_plan G hf (by decide) (a := 9/5) (a₃ := 9/5) (C := 9)
    (u := 9/25) (p := 7/5) (greedy := true) (by norm_num)
    (by norm_num; exact greedy9) (by norm_num) ?_ (by omega)
  norm_num
