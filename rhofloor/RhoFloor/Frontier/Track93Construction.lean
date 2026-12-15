module

public import RhoFloor.Frontier.Track93Selection
public import RhoFloor.Frontier.Track93Fixed

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Filter Real
variable {l t w u count red blue : ℕ} {p ρ α τ b loss γ : ℝ}
  {C : Finset (Cube l)} {A : Cube l → Finset (Fin l)} {V : Cube l → Finset (Cube l)}
  {D : Cube l → Finset (Finset (Cube l))}

def Slack (p ρ α τ : ℝ) (red blue l t w u count centers : ℕ) (b loss : ℝ) :=
  0 < count ∧
  (τ+1/(l:ℝ)*t)*log 2 + 1/l*log (l+1) < 1/l*log ((centers:ℝ)/2) ∧
  p*log 2 < 1/(l:ℝ)*log count ∧
  p+1/(l:ℝ)*t < τ ∧ τ < 1/(l:ℝ)*(l-t:ℕ) ∧
  1/(l:ℝ)*(Nat.clog 2 (2*l^2))+α < ρ ∧ 1/(l:ℝ)*w < α ∧
  (1/(l:ℝ)*w + 1/(l:ℝ)*u*(2*b*(1-b)))*(red+1) < α*red ∧
  1/(l:ℝ)*(t+loss)*(blue+1) < (1-τ)*blue

theorem from_selection (hl : 0 < l) (hc : 0 < C.card)
    (slack : Slack p ρ α τ red blue l t w u count C.card b loss)
    (sel : ∃ Q G, Table (l := l) Q G (Nat.clog 2 (2*l^2)) t w u count blue b loss ∧
      C.card ≤ 2*G.card) : Witness p ρ α τ red blue := by
  obtain ⟨Q,G,table,size⟩ := sel
  obtain ⟨large,vol,rest⟩ := slack
  refine ⟨l,_,t,w,u,count,b,loss,Q,G,table,hl,by omega,large,vol.trans_le ?_,rest⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by norm_num),mul_comm]
  exact_mod_cast size

theorem baseline_slack :
    let s : ℝ := 1469/10000
    let b : ℝ := 1643/10000
    (s+(1-2*s)*(2*b*(1-b)))*100000 < (34085:ℝ)/100000*99999 ∧
    ((793:ℝ)/1000/2)*1000 < (1-60201/100000)*999 := by norm_num

theorem upgrade_slack :
    let s : ℝ := 159537/1000000
    let b : ℝ := 187219/1000000
    (s+(1-2*s)*(2*b*(1-b)))*1000000 < (366769:ℝ)/1000000*999999 ∧
    ((634:ℝ)/1000*(576/1000))*1000 < (1-6332003/10000000)*999 := by norm_num

theorem baseline_construction (hl : 0 < l) (shape : Shape C A V w u count b)
    (budget : Budget C D t (793/1000*l))
    (cover : ∀ x ∈ C, ∀ F ⊆ (dirs id (V x)).erase 0, F.card ≤ 1000*1000 → F.Nonempty → F ∈ D x)
    (slack : Slack (602/1000) (3409/10000) (34085/100000) (60201/100000)
      99999 999 l t w u count C.card b (793/1000*l/2)) :
    ∀ᶠ n in atTop, let P := family (fun j => 602*j/1000) (fun j => 3409*j/10000) n
                   Equiv.Perm.sign P = 1 ∧ 2*n+602*n/1000-3409*n/10000-2 ≤ Tclean P ∧
                     (22611:ℚ)/10000*n-3 ≤ Tclean P := by
  exact fixed_baseline (from_selection hl shape.2.1 slack
    (select_original hl shape (by positivity) budget cover))

theorem upgrade_construction {tests : Cube l → Cube l → Finset (Finset (Cube l))}
    (hl : 0 < l) (shape : Shape C A V w u (2*count) b)
    (budget : AnchorBudget C V tests t (634/1000*l))
    (cover : ∀ x ∈ C, ∀ T ⊆ V x, T.card ≤ 1000 → 2 ≤ T.card → ∀ a ∈ T, dirs id T ∈ tests x a)
    (slack : Slack (6332/10000) (36677/100000) (366769/1000000) (6332003/10000000)
      999999 999 l t w u count C.card b (634/1000*l*(576/1000))) :
    ∀ᶠ n in atTop, let P := family (fun j => 6332*j/10000) (fun j => 36677*j/100000) n
                   Equiv.Perm.sign P = 1 ∧ 2*n+6332*n/10000-36677*n/100000-2 ≤ Tclean P ∧
                     (226643:ℚ)/100000*n-3 ≤ Tclean P := by
  exact fixed_upgrade (from_selection hl shape.2.1 slack
    (select_retained hl slack.1 shape (by positivity) budget cover))


end RhoFloor.Track93
