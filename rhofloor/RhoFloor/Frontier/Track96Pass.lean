module

public import RhoFloor.Frontier.Track96Minimum

@[expose] public section
namespace RhoFloor.Track96
open Track73 Matrix Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Gate (ι : Type) := Vec ι × Vec ι × ℚ × ℚ

def gateD (G : Gate ι) := vecMulVec G.1 G.1 + p₀ • vecMulVec G.2.1 G.2.1
def baseQ (G : Gate ι) : Form ι :=
  (gateD G, -(G.2.2.1 • G.1 + (p₀*(G.2.2.2+t₀)) • G.2.1),
    G.2.2.1^2+p₀*(G.2.2.2+t₀)^2)
def pinVal (G : Gate ι) (z : Vec ι) := G.1 ⬝ᵥ z + G.2.2.1
def tailVal (G : Gate ι) (z : Vec ι) := G.2.1 ⬝ᵥ z + G.2.2.2

def leverage (F : Form ι) (G : Gate ι) :=
  (G.1 ⬝ᵥ F.1⁻¹ *ᵥ G.1,G.2.1 ⬝ᵥ F.1⁻¹ *ᵥ G.2.1)

def priceStep (F : Form ι) (G : Gate ι) (g f : ℚ) (i : Bool) :=
  let t := offset g (g+p₀*f)
  stepQ F G.1 G.2.1 G.2.2.1 (G.2.2.2+t) (pin g f (tail t) (cross t)) (tail t) (sign i*cross t)

def localCost (G : Gate ι) (z : Vec ι) (w : Bool × ℚ × ℚ) :=
  let x := pinVal G z
  let y := tailVal G z
  let g := w.2.1
  let f := w.2.2
  let t := offset g (g+p₀*f)
  x^2+p₀*(y+t₀)^2+pin g f (tail t) (cross t)*x^2+tail t*(y+t)^2-
    2*cross t*(sign w.1*x)*(y+t)

def Hit (G : Gate ι) (z : Vec ι) (i : Bool) :=
  let σ := sign i*pinVal G z
  let w := tailVal G z
  pinVal G z ^ 2 = 1 ∧ ((w = -2 ∧ σ = -1) ∨ (w = 0 ∧ σ = 1) ∨ (w = 2 ∧ σ = 1))

omit [DecidableEq ι] in
theorem local_bound (G : Gate ι) (z : Vec ι) (w : Bool × ℚ × ℚ)
    (hg : 0 ≤ w.2.1) (hf : 0 ≤ w.2.2) (h : Hit G z w.1) :
    localCost G z w < rate*(w.2.1+p₀*w.2.2)-fee+eps := by
  have e := equal_loss w.2.1 (w.2.1+p₀*w.2.2) _ _ h.2
  have k := (prices hg hf).2.2.2.2.2
  simp only [localCost,h.1,mul_one]
  linarith only [e,k]

omit [DecidableEq ι] in
theorem cost_identity (F : Form ι) (G : Gate ι) (z : Vec ι) (g f : ℚ) (i : Bool) :
    valQ (priceStep F G g f i) z + valQ (baseQ G) z =
      valQ F z + localCost G z (i,g,f) := by
  rw [priceStep,step_eval]
  simp only [localCost,pinVal,tailVal,valQ,baseQ,gateD,add_mulVec,smul_mulVec,vecMulVec_mulVec,
    op_smul_eq_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,neg_dotProduct,add_dotProduct,
    smul_dotProduct,dotProduct_comm z G.1,dotProduct_comm z G.2.1]
  ring

omit [DecidableEq ι] in
private theorem initial_eval (G : Gate ι) (z : Vec ι) :
    valQ (baseQ G) z = pinVal G z ^ 2 + p₀*(tailVal G z+t₀)^2 := by
  simp only [pinVal,tailVal,valQ,baseQ,gateD,add_mulVec,smul_mulVec,vecMulVec_mulVec,
    op_smul_eq_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,neg_dotProduct,add_dotProduct,
    smul_dotProduct,dotProduct_comm z G.1,dotProduct_comm z G.2.1]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem gate_psd (G : Gate ι) : (gateD G).PosSemidef := by
  have pos (x : Vec ι) : (vecMulVec x x).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star x
  exact (pos _).add ((pos _).smul (by norm_num [p₀]))

variable {J : Type} (G : J → Gate ι)

def pickBit (D : Mat ι) (T : Bool → Form ι) :=
  decide (potential D (T true) < potential D (T false))

theorem drop_step (F : Form ι) (h : F.1.PosDef) (D : Mat ι) (hd : D.PosSemidef) (A : Gate ι) :
    let w := leverage F A
    let T := priceStep F A w.1 w.2
    let i := pickBit D T
    (T i).1.PosDef ∧ potential D (T i) ≤ potential (gateD A + D) F - rate*(w.1+p₀*w.2) := by
  intro w T i
  have hg : 0 ≤ w.1 := qnn h.inv.posSemidef _
  have hf : 0 ≤ w.2 := qnn h.inv.posSemidef _
  obtain ⟨hb,hr,ha,hu,hv,_⟩ := prices hg hf
  obtain ⟨pd,j,hj⟩ : (∀ k, (T k).1.PosDef) ∧ ∃ k, potential D (T k) ≤ potential D F :=
    choose_sign h hd _ _ hb hr ha hu hv
  have he : phi (gateD A) F.1 = w.1+p₀*w.2 := by
    rw [phi,trace_mul_comm,gateD,mul_add,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,
      mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,dotProduct_comm _ A.1,
      dotProduct_comm _ A.2.1]
    rfl
  refine ⟨pd i,le_trans ?_ (show potential D F ≤ _ from ?_)⟩
  · apply le_trans _ hj
    unfold i pickBit
    cases j <;> by_cases e : potential D (T true) < potential D (T false) <;> simp [e] <;> linarith
  unfold potential phi at *
  rw [add_mul,trace_add,he]
  linarith

def init (l : List J) : Form ι :=
  (eps • (1 : Mat ι),0,0) + (l.map (baseQ ∘ G)).sum

omit [DecidableEq ι] in
private theorem sum_data (l : List J) :
    (l.map (baseQ ∘ G)).sum.1 = (l.map (gateD ∘ G)).sum ∧
    (l.map (gateD ∘ G)).sum.PosSemidef ∧ ∀ z, 0 ≤ valQ (l.map (baseQ ∘ G)).sum z := by
  induction l with
  | nil => simp [valQ,PosSemidef.zero]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,Prod.fst_add,ih.1]
    refine ⟨rfl,(gate_psd _).add ih.2.1,fun z => ?_⟩
    have h : 0 ≤ valQ (baseQ (G i)) z := by rw [initial_eval]; unfold p₀; positivity
    have k := ih.2.2 z
    simp only [valQ,Prod.fst_add,Prod.snd_add,add_mulVec,dotProduct_add,add_dotProduct] at h k ⊢
    linarith

theorem start (l : List J) :
    (init G l).1.PosDef ∧ potential (l.map (gateD ∘ G)).sum (init G l) ≤ rate*Fintype.card ι := by
  let D := (l.map (gateD ∘ G)).sum
  let E := eps • (1 : Mat ι)
  have he : E.PosDef := PosDef.one.smul (by norm_num [eps])
  obtain ⟨eq,hd,hv⟩ := sum_data G l
  have h₁ : (init G l).1 = E+D := by simp only [init,Prod.fst_add,eq]; rfl
  have hs := he.add_posSemidef hd
  have h : (init G l).1.PosDef := h₁.symm ▸ hs
  refine ⟨h,?_⟩
  have hm : 0 ≤ minimumQ (init G l) := by
    rw [← (attained h).1]
    generalize center (init G l) = z
    have k := hv z
    simp only [init,valQ,Prod.fst_add,Prod.snd_add,add_mulVec,dotProduct_add,zero_add] at k ⊢
    linarith only [k,qnn he.posSemidef z]
  have e : phi (E+D) (E+D) = Fintype.card ι := by simpa using start_phi hs (u := 1) (by norm_num)
  refine le_trans (sub_le_self _ hm) (mul_le_mul_of_nonneg_left ?_ (by norm_num [rate]))
  rw [h₁,← e,phi,phi,add_mul,trace_add]
  exact le_add_of_nonneg_left (weighted_nonneg he.posSemidef (qnn hs.inv.posSemidef))


variable [DecidableEq J]

def sweep : List J → Form ι → (J → Bool × ℚ × ℚ) × Form ι :=
  List.rec (motive := fun _ : List J => Form ι → (J → Bool × ℚ × ℚ) × Form ι)
    (fun F => (fun _ => (false,0,0), F)) fun j l next F =>
    let w := leverage F (G j)
    let T := priceStep F (G j) w.1 w.2
    let i := pickBit (l.map (gateD ∘ G)).sum T
    let y := next (T i)
    (Function.update y.1 j (i,w), y.2)

def credit (w : Bool × ℚ × ℚ) := rate*(w.2.1+p₀*w.2.2)

theorem sweep_law (l : List J) (hl : l.Nodup) (F : Form ι) (hs : F.1.PosDef) :
    let y := sweep G l F
    y.2.1.PosDef ∧ (∀ j ∈ l, 0 ≤ (y.1 j).2.1 ∧ 0 ≤ (y.1 j).2.2) ∧
    (∑ j ∈ l.toFinset, credit (y.1 j)) - minimumQ y.2 ≤ potential (l.map (gateD ∘ G)).sum F ∧
    ∀ z, valQ y.2 z = valQ F z - valQ (l.map (baseQ ∘ G)).sum z +
      ∑ j ∈ l.toFinset, localCost (G j) z (y.1 j) := by
  induction l generalizing F with
  | nil => simp [sweep,hs,potential,phi,valQ]
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    let w := leverage F (G j)
    let T := priceStep F (G j) w.1 w.2
    let D := (l.map (gateD ∘ G)).sum
    let i := pickBit D T
    let y := sweep G l (T i)
    have step : (T i).1.PosDef ∧ potential D (T i) ≤ potential (gateD (G j)+D) F -
        credit (i,w) := drop_step F hs D (sum_data G l).2.1 (G j)
    obtain ⟨hp,hg,hc,hv⟩ := ih hl (T i) step.1
    have hne : j ∉ l.toFinset := by simpa
    have eq (k) (hk : k ∈ l.toFinset) : Function.update y.1 j (i,w) k = y.1 k :=
      Function.update_of_ne (by rintro rfl; contradiction) ..
    rw [show sweep G (j::l) F = (Function.update y.1 j (i,w),y.2) from rfl]
    simp only [List.toFinset_cons,sum_insert hne,Function.update_self,List.map_cons,
      List.sum_cons,Function.comp_apply]
    refine ⟨hp,?_,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|h
      · rw [Function.update_self]
        exact ⟨qnn hs.inv.posSemidef _,qnn hs.inv.posSemidef _⟩
      rw [eq k (by simpa)]
      exact hg k h
    · rw [sum_congr (s₂ := l.toFinset) (g := fun k => credit (y.1 k)) rfl
        (fun k hk => congrArg credit (eq k hk))]
      change credit (i,w) + _ - _ ≤ potential (gateD (G j)+D) F
      rw [add_sub_assoc]
      exact add_le_of_le_sub_left (hc.trans step.2)
    intro z
    rw [sum_congr (s₂ := l.toFinset) (g := fun k => localCost (G k) z (y.1 k)) rfl
      (fun k hk => congrArg (localCost (G k) z) (eq k hk))]
    have he := cost_identity F (G j) z w.1 w.2 i
    change valQ (T i) z + _ = _ + localCost (G j) z (i,w) at he
    have hu := hv z
    dsimp only [y] at *
    simp only [valQ,Prod.fst_add,Prod.snd_add,add_mulVec,dotProduct_add,add_dotProduct] at he hu ⊢
    linarith only [he,hu]

theorem certificate [Fintype J] (l : List J) (hl : l.Nodup) (hall : l.toFinset = univ)
    (hn : 951301*Fintype.card ι ≤ 256909*Fintype.card J) :
    let y := sweep G l (init G l)
    y.2.1.PosDef ∧ (∀ z, valQ y.2 z = eps*(z ⬝ᵥ z)+∑ j, localCost (G j) z (y.1 j)) ∧
      eps*Fintype.card ι + (∑ j, (credit (y.1 j)-fee+eps)) ≤ minimumQ y.2 ∧
      ∀ j z, Hit (G j) z (y.1 j).1 → localCost (G j) z (y.1 j) < credit (y.1 j)-fee+eps := by
  intro y
  obtain ⟨hs,hp⟩ := start G l
  obtain ⟨hd,hg,hc,hv⟩ := sweep_law G l hl (init G l) hs
  rw [hall] at hc
  refine ⟨hd,fun z => ?_,?_,fun j z h => ?_⟩
  · have he := hv z
    rw [hall] at he
    unfold y
    rw [he]
    simp only [init,valQ,Prod.fst_add,Prod.snd_add,add_mulVec,dotProduct_add,zero_add,
      smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
    ring
  · rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    have ht : (951301:ℚ)*Fintype.card ι ≤ 256909*Fintype.card J := by exact_mod_cast hn
    have hb := hc.trans hp
    unfold y
    unfold eps fee rate at *
    linarith only [hb,ht]
  have hmem : j ∈ l := List.mem_toFinset.mp (hall.symm ▸ mem_univ j)
  exact local_bound _ _ _ (hg j hmem).1 (hg j hmem).2 h

theorem pure_avoid [Fintype J] [Nonempty J] (l : List J) (hl : l.Nodup) (hall : l.toFinset = univ)
    (hn : 951301*Fintype.card ι ≤ 256909*Fintype.card J) (z : Vec ι)
    (hz : z ⬝ᵥ z = Fintype.card ι) :
    ¬∀ j, Hit (G j) z ((sweep G l (init G l)).1 j).1 := by
  obtain ⟨hd,hv,hc,hh⟩ := certificate G l hl hall hn
  intro h
  have k := (attained hd).2 z
  rw [hv,hz] at k
  exact (add_lt_add_right (sum_lt_sum_of_nonempty univ_nonempty
    (fun j _ => hh j z (h j))) _).not_ge (hc.trans k)
