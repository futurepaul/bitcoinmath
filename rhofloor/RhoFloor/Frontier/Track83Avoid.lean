module

public import RhoFloor.Frontier.Track83Schedule

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

variable {ι J : Type} [Fintype ι] [Fintype J] {u p : ℚ} {F : ℚ → ℚ}
  {g : ℕ → ℚ} {greedy : Bool}

def Fits (u : ℚ) (F : ℚ → ℚ) (f : Cube ι → Bool) : Prop :=
  ∃ B E : Mat (Option ι), Major B E ∧ ∀ x c, 0 ≤ c → c < 1 →
    let z := liftSign x
    (u+c)*(z ⬝ᵥ B *ᵥ z) - sign (f x)*(z ⬝ᵥ E *ᵥ z) ≤ F c

theorem fits_shape {k : ℕ} (hk : 2 ≤ k) {f : Cube ι → Bool} (hf : ShapeAt k f)
    {a : ℚ} (ha : 0 < a) (hu : 0 < u)
    (h : ∀ c, 0 ≤ c → c < 1 → envelope a (2*(k:ℚ)-3) u c ≤ F c) :
    Fits u F f := by
  obtain ⟨v,w,hm,hx⟩ := factor hk hf ha
  refine ⟨_,_,hm,fun x c hc hl => ?_⟩
  obtain ⟨h₁,h₂,he⟩ := hx x
  dsimp only
  rw [he]
  exact (endpoint_cost ha (add_nonneg hu.le hc) h₁ h₂).trans (h c hc hl)

theorem signed_avoid [DecidableEq ι] [DecidableEq J] (G : Cube ι → Cube J)
    (B E : J → Mat (Option ι)) (h : ∀ i, Major (B i) (E i))
    (hF : ∀ i x c, 0 ≤ c → c < 1 →
      let z := liftSign x
      (u+c)*(z ⬝ᵥ B i *ᵥ z) - sign (G x i)*(z ⬝ᵥ E i *ᵥ z) ≤ F c)
    (pick : ∀ L : Finset J, L.Nonempty → J) (hpick : ∀ L h, pick L h ∈ L)
    (hu : 0 < u) (pr : Pricing greedy u p (Fintype.card ι+1) F g)
    (hn : g (Fintype.card J) + p*((Fintype.card ι+1:ℚ)/u) < 0) :
    let d := Fintype.card (Option ι)
    let e := -(g (Fintype.card J) + p*((d:ℚ)/u)) / ((d:ℚ)*u)
    ∃ y q, Run B E greedy pick univ (u • (e • 1 + ∑ i, B i)) y q ∧ ∀ x, G x ≠ y := by
  classical
  let d := Fintype.card (Option ι)
  let D := ∑ i, B i
  let w := -(g (Fintype.card J) + p*((d:ℚ)/u))
  have hp : 0 < w := neg_pos.mpr (by simpa [d] using hn)
  have hd : 0 < (d:ℚ) := by simp [d]; positivity
  let e := w / ((d:ℚ)*u)
  have he : 0 < e := by unfold e; positivity
  let T := e • (1 : Mat (Option ι)) + D
  have ht : T.PosDef := (PosDef.one.smul he).add_posSemidef
    (posSemidef_sum _ (fun i _ => (h i).psd))
  let S := u • T
  have hs : S.PosDef := ht.smul hu
  have hψ : phi D S ≤ (d:ℚ)/u := by
    have h₀ : phi T S = d/u := start_phi ht hu
    have hnn := weighted_nonneg (PosDef.one.smul he).posSemidef (qnn hs.inv.posSemidef)
    rw [← h₀,phi,phi,show T = e • (1 : Mat (Option ι)) + D from rfl,add_mul,trace_add]
    exact le_add_of_nonneg_left hnn
  have pr' : Pricing greedy u p d F g := by simpa [d]
  obtain ⟨y,q,run,hq,hpd,_,_,hcost⟩ := shrinking_schedule B E h
    pick hpick univ hs hψ pr'
  refine ⟨y,q,run,fun x hx => ?_⟩
  let z := liftSign x
  have hv : z ⬝ᵥ z = (d:ℚ) := by
    simp only [z,d,dotProduct,← sq,lift_square,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have hz : z ≠ 0 := fun h => by simp [h] at hv; exact hd.ne hv
  have hn' := qpos hpd hz
  have hub := sum_le_sum (s := univ) fun i hi =>
    hF i x _ (tilt_identity (hq i hi)).1 (tilt_identity (hq i hi)).2.1
  simp only [hx,add_mul, sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at hub
  simp only [S,T,D,smul_mulVec,one_mulVec,add_mulVec,sub_mulVec,sum_mulVec,
    dotProduct_smul,dotProduct_add,dotProduct_sub,dotProduct_sum,smul_eq_mul,hv,
    sum_sub_distrib] at hn'
  rw [card_univ] at hcost
  have e₀ : u*e*d = w := by unfold e; field_simp
  have hlast := hcost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hψ pr.price))
  dsimp only [w] at e₀
  dsimp only [z] at hn'
  linarith only [e₀,hn',hub,hlast]

theorem priced_avoid (G : Cube ι → Cube J) (hf : ∀ i, Fits u F (fun x => G x i))
    (hu : 0 < u) (pr : Pricing greedy u p (Fintype.card ι+1) F g)
    (hn : g (Fintype.card J) + p*((Fintype.card ι+1:ℚ)/u) < 0) :
    Avoid G := by
  classical
  choose B E h hF using hf
  obtain ⟨y,_,_,hy⟩ := signed_avoid G B E h hF
    (fun _ h => h.choose) (fun _ h => h.choose_spec) hu pr hn
  exact ⟨y,hy⟩

def Plan (greedy : Bool) (C : ℕ) (u p : ℚ) (F : ℚ → ℚ) : Prop :=
  0 < u ∧ ∀ d : ℕ, 0 < d → ∃ g, Pricing greedy u p d F g ∧
    g (C*d) + p*((d:ℚ)/u) < 0

theorem apply_plan {C : ℕ} (plan : Plan greedy C u p F)
    (G : Cube ι → Cube J) (hf : ∀ i, Fits u F (fun x => G x i))
    (hn : C*(Fintype.card ι+1) ≤ Fintype.card J) : Avoid G := by
  obtain ⟨A,_,he⟩ := exists_subset_card_eq (s := (univ : Finset J)) (by rwa [card_univ])
    (n := C*(Fintype.card ι+1))
  obtain ⟨g,pr,hs⟩ := plan.2 (Fintype.card ι+1) (by omega)
  apply project_avoid G (fun i : A => i.val) Subtype.val_injective
  apply priced_avoid (fun x (i : A) => G x i) (fun i => hf i.val) plan.1 pr
  simpa [he] using hs
