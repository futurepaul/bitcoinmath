module
public import RhoFloor.Frontier.Track104Forest

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

def Gap {W : Type} (yes : Prop) (score : W → ℝ) :=
  (yes → ∃ w, score w = 0) ∧ (¬yes → ∀ w, 1/2 ≤ score w)

theorem score_contract {W : Type} {yes : Prop} (score est : W → ℝ)
    (gap : Gap yes score) (err : ∀ w, |score w - est w| ≤ 1/8) :
    (yes → ∃ w, score w = 0 ∧ est w < 1/4) ∧
    (¬yes → ∀ w, 1/2 ≤ score w ∧ 1/4 < est w) := by
  constructor
  · intro y
    obtain ⟨w,h⟩ := gap.1 y
    exact ⟨w,h,by linarith [(abs_le.mp (err w)).1]⟩
  · intro no w
    exact ⟨gap.2 no w,by linarith [(abs_le.mp (err w)).2,gap.2 no w]⟩

theorem gap_model :
    Gap True (fun w : Bool => if w then 0 else 1) ∧
    Gap False (fun _ : Bool => 1/2) ∧ (∃ w : Bool, (if w then 0 else 1 : ℝ) ≠ 0) := by
  exact ⟨⟨fun _ => ⟨true,rfl⟩,fun h => (h trivial).elim⟩,
    ⟨fun h => h.elim,fun _ _ => le_rfl⟩,false,one_ne_zero⟩

theorem endpoint_mass (B δ a b : ℝ) (e : |a-b| ≤ 2*B*δ)
    (small : B*δ ≤ 1/16) : |a-b| ≤ 1/8 := by linarith

theorem distinct_clocks (N u clocks : ℕ) (read : 2^N ≤ clocks) :
    ¬ clocks < 2^N ∧ 256909*(u+1) < 951301*u + 256909 + 1 ∧
    (0 < u → 256909*(u+1) < 951301*u) := by omega

def descBits (N s : ℕ) := (2*s+1)*Nat.clog 2 (s+N+2)+4*s

theorem table_length (N s : ℕ) (pos : 0 < s) :
    let b := descBits N s
    let d := Nat.clog 2 (2*b)
    2*b ≤ 2^d ∧ 2^d < 4*b := by
  intro b d
  have h : 0 < b := by unfold b descBits; omega
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have u := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2*b)
  change 2^d.pred < 2*b at u
  cases e : d with
  | zero => simp; omega
  | succ j => rw [pow_succ]; rw [e,Nat.pred_succ] at u; omega

def screen {D T : Type} [Zero T] (U : D → T) (L : List T) :=
  (L.find? (fun y => decide (¬∃ d, U d = y))).getD 0

theorem screened {D T : Type} [Zero T] (U : D → T) (L : List T)
    (hit : ∃ y ∈ L, ¬∃ d, U d = y) :
    screen U L ∈ L ∧ ¬∃ d, U d = screen U L := by
  unfold screen
  cases e : L.find? (fun y => decide (¬∃ d, U d = y)) with
  | none =>
    obtain ⟨y,hy,hard⟩ := hit
    exact ((List.find?_eq_none.mp e y hy) (decide_eq_true hard)).elim
  | some z =>
    have h := List.find?_some e
    exact ⟨List.mem_of_find?_eq_some e,of_decide_eq_true h⟩

theorem image_certificate {D I : Type} (U : D → I → Bit) (f : I → Bit) :
    (∃ d, U d = f) ↔ ∃ d, ∀ i, U d i = f i :=
  ⟨fun ⟨d,h⟩ => ⟨d,congrFun h⟩,fun ⟨d,h⟩ => ⟨d,funext h⟩⟩

theorem oracle_clock (c t N trials make query : ℕ)
    (list : trials ≤ 2^(c*N)) (gen : make ≤ 2^(t*N)) (check : query ≤ 2^(t*N)) :
    trials * (make+query) ≤ 2^((c+t)*N+1) := by
  calc
    _ ≤ 2^(c*N) * (2^(t*N)+2^(t*N)) := by gcongr
    _ = _ := by rw [add_mul,pow_succ,pow_add]; ring

def padded {d N : ℕ} (h : d ≤ N) (f : Bits d → Bit) (x : Bits N) :=
  f (fun i => x (Fin.castLE h i))

theorem pin_padding {d N : ℕ} (h : d ≤ N) (f : Bits d → Bit) (x : Bits d) :
    padded h f (fun i => if u : i.val < d then x ⟨i.val,u⟩ else 0) = f x := by
  simp [padded]

def budget (N : ℕ) := ⌈(N : ℝ)^((11:ℝ)/10)⌉₊

theorem power_slack (ε C : ℝ) (small : ε < 1/10) :
    ∃ m : ℕ, ∀ N ≥ m, C*(N : ℝ)^((1:ℝ)+ε) ≤ (budget N : ℝ) := by
  let δ := (1:ℝ)/10-ε
  have pos : 0 < δ := sub_pos.mpr small
  obtain ⟨m,hm⟩ := exists_nat_gt ((max C 1)^(δ⁻¹))
  refine ⟨m+1, fun N hn => ?_⟩
  have h : (max C 1)^(δ⁻¹) ≤ (N : ℝ) := hm.le.trans (by exact_mod_cast (by omega : m ≤ N))
  have u := Real.rpow_le_rpow (by positivity) h pos.le
  rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ pos.ne',Real.rpow_one] at u
  have v : 0 < N := by omega
  apply le_trans _ (Nat.le_ceil _)
  rw [show (11:ℝ)/10 = δ+(1+ε) by unfold δ; ring,Real.rpow_add (by positivity) δ (1+ε)]
  exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans u) (by positivity)

-- The description verifier and restriction closure are parameters of
-- the charged basis. One list family defines one padded language.
theorem short_list (d b : ℕ → ℕ) (fit : ∀ n, d n ≤ n)
    (U : ∀ n, Bits (b n) → Bits (d n) → Bit) (L : ∀ n, List (Bits (d n) → Bit))
    (charged : ∀ n, (Bits n → Bit) → ℕ)
    (complete : ∀ n f, charged (d n) f ≤ budget n → ∃ z, U n z = f)
    (pin : ∀ n f, charged (d n) f ≤ charged n (padded (fit n) f))
    (hitsIO : ∀ m, ∃ n ≥ m, ∃ f ∈ L n, ¬∃ z, U n z = f) :
    ∃ language : ∀ n, Bits n → Bit,
      (∀ n, language n = padded (fit n) (screen (U n) (L n))) ∧
      ∀ ε : ℝ, ε < 1/10 → ∀ C : ℝ, ∀ m : ℕ, ∃ n ≥ m,
        budget n < charged n (language n) ∧ C*(n : ℝ)^((1:ℝ)+ε) < (charged n (language n) : ℝ) := by
  refine ⟨fun n => padded (fit n) (screen (U n) (L n)),fun _ => rfl,?_⟩
  intro ε small C m
  obtain ⟨k,hk⟩ := power_slack ε C small
  obtain ⟨n,hn,hit⟩ := hitsIO (max m k)
  have h : budget n < charged n (padded (fit n) (screen (U n) (L n))) := by
    by_contra! e
    exact (screened _ _ hit).2 (complete _ _ ((pin _ _).trans e))
  exact ⟨n,(le_max_left ..).trans hn,h,(hk n ((le_max_right ..).trans hn)).trans_lt
    (by exact_mod_cast h)⟩

theorem finite_screen :
    let U := fun a : Bit => fun x : Three => a*x.1
    let hard := fun x : Three => x.1*x.2.1*x.2.2
    screen U [U 0,U 1,hard] = hard ∧ ¬∃ a, U a = hard := by
  intro U hard
  have h : ¬∃ a, U a = hard := by
    rintro ⟨a,ha⟩
    have r := congrFun ha (1,1,1)
    have s := congrFun ha (1,0,0)
    simp [U,hard] at r s
    exact one_ne_zero (r.symm.trans s)
  exact ⟨by simp [screen,List.find?,h,show ∃ a, U a = U 0 from ⟨_,rfl⟩,
    show ∃ a, U a = U 1 from ⟨_,rfl⟩],h⟩

end RhoFloor.Track104
