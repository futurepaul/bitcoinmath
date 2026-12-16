module

public import RhoFloor.Frontier.Track95Circuit
public import RhoFloor.Frontier.Track95Compiler

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

open Filter
variable {n s : ℕ}

theorem affine_input {f : Cube n → F} (h : mc n s f) (A : Cube n →ₗ[F] Cube n)
    (b : Cube n) : mc n s (fun x => f (A x+b)) := by
  obtain ⟨u,v,l,r,Y,o,t,hl,hr,ho,hY,hf⟩ := h
  have off (a : Cube s) (p : Fin s → Cube s → F) (hp : triangularOffset p) :
      triangularOffset (fun i y => a i+p i y) :=
    fun i => ⟨(Deg.const _ _).add (hp i).1,fun x y e => by dsimp only; rw [(hp i).2 x y e]⟩
  refine ⟨u.comp A,v.comp A,_,_,(fun x => Y (A x+b)),(fun y => o y+t b),t.comp A,
    off (u b) l hl,off (v b) r hr,ho.add (.const ..),?_,?_⟩
  · intro x i
    simp only [hY,map_add,Pi.add_apply,LinearMap.comp_apply,add_assoc]
  intro x
  dsimp only
  rw [hf,map_add,LinearMap.comp_apply]; ac_rfl

theorem share_translation (l r : Cube n → F) (hl : Deg 1 l) (hr : Deg 1 r) (δ : Cube n) :
    ∃ a : Cube n → F, Deg 1 a ∧ ∀ x, l (x+δ)*r (x+δ) = l x*r x+a x := by
  let c := diff l δ 0
  let d := diff r δ 0
  refine ⟨fun x => c*r x+d*l x+c*d,?_,?_⟩
  · exact (((Deg.const c 0).mul hr).add ((Deg.const d 0).mul hl)).add (.const ..)
  intro x
  have he (g : Cube n → F) (h : Deg 1 g) : g (x+δ) = g x+diff g δ 0 := by
    rw [← h δ x 0,diff,add_comm (g (x+δ)),← add_assoc,twice,zero_add]
  rw [he l hl,he r hr]
  exact (shared_prefix (show 0 ≤ 0 from le_rfl) (l x) (r x) c d).1

def designated (f : Cube n → F) (i : Fin n) :=
  influence (fun x t => f (Function.update x i t))

/-- Cost of all calls, padding and polynomial overhead. The saving dominates
every constant multiple of the logarithm of the padded input length. -/
theorem estimator_clock (N save bill : ℕ → ℕ) (d : ℕ) (grows : Tendsto N atTop atTop)
    (saving : ∀ c : ℕ, ∀ᶠ n in atTop, c*Nat.clog 2 n ≤ save n ∧ save n ≤ n)
    (cost : ∀ᶠ m in atTop, m ≤ N m ∧ N m ≤ m + d*Nat.clog 2 (N m) ∧
      bill m ≤ 2^(d*Nat.clog 2 (N m))*2^(N m-save (N m))) :
    ∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m) := by
  filter_upwards [cost,grows.eventually (saving (2*d+1))] with m hc hs
  apply hc.2.2.trans (padding_clock _ _ _ _ hc.2.1 _ hs.2)
  rw [add_mul,one_mul,mul_assoc] at hs
  exact (Nat.add_le_add_left (Nat.clog_mono_right 2 hc.1) _).trans hs.1

/-- Theory of the reduction on actual, possibly redundant descriptions.
The bias guarantee is universal over descriptions, including all malformed-word
guesses that survive syntax validation. -/
theorem influence_exclusion (H : ℕ → Prop) (Fast : (ℕ → Prop) → Prop) (hierarchy : ¬Fast H)
    (ENP : ((n : ℕ) → Cube n → F) → Prop) (W : (n : ℕ) → Cube n → F) (canon : ENP W)
    (D : ℕ → Type) (eval : (n : ℕ) → D n → Cube n → F)
    (describe : ∀ n f, mc n (3*n) f → ∃ d, eval n d = f)
    (N Q L K J : ℕ → ℕ) (grows : Tendsto N atTop atTop)
    (A : (m : ℕ) → Fin (Q m) → Cube (N m) →ₗ[F] Cube (N m))
    (b : (m : ℕ) → Fin (Q m) → Cube (N m)) (i : (m : ℕ) → Fin (N m))
    (a : (m : ℕ) → Fin (Q m) → ℝ) (c : ℕ → ℝ)
    (project : (m : ℕ) → D (N m) → Fin (Q m) → D (N m))
    (same : ∀ m d j x, eval (N m) (project m d j) x = eval (N m) d (A m j x+b m j))
    (estimate : (m : ℕ) → D (N m) → ℝ)
    (solver : ∀ᶠ m in atTop, ∀ d, |estimate m d - designated (eval (N m) d) (i m)| ≤
      1/(8*budget (L m) (K m) (J m)))
    (ref : (m : ℕ) → Fin (N m)) (bill save : ℕ → ℕ) (d : ℕ)
    (saving : ∀ c : ℕ, ∀ᶠ n in atTop, c*Nat.clog 2 n ≤ save n ∧ save n ≤ n)
    (cost : ∀ᶠ m in atTop, m ≤ N m ∧ N m ≤ m + d*Nat.clog 2 (N m) ∧
      bill m ≤ 2^(d*Nat.clog 2 (N m))*2^(N m-save (N m))) :
    let z := fun m (C : Cube (N m) → F) j => designated (fun x => C (A m j x+b m j)) (i m)
    (∀ᶠ m in atTop, 0 < budget (L m) (K m) (J m) ∧
      (∑ j, |a m j| ≤ budget (L m) (K m) (J m)) ∧
      ∀ C, ∃ (score : Cube (N m) → ℝ) (bad : Cube (N m) → F),
        tally (a m) (z m C) (c m) = (𝔼 x, score x) ∧
        (¬H m → 1/2 ≤ 𝔼 x, val (bad x)) ∧
        ∀ x, compiledSeed (L m) (K m) (fun s t => C (Function.update s (ref m) t))
          (fun s t => Neighbor s t ∧ s (ref m) = 0 ∧ t (ref m) = 0)
          (H m ∧ C = W (N m)) (bad x) (score x)) →
    (∀ U : ℕ → Prop, (∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m)) →
      (∀ᶠ m in atTop, U m ↔ ∃ d, tally (a m) (estimate m ∘ project m d) (c m) < 1/4) → Fast U) →
    ¬∀ f, ENP f → ∀ᶠ n in atTop, mc n (3*n) (f n) := by
  intro z pcp machine cover
  apply hierarchy (machine H (estimator_clock N save bill d grows saving cost) _)
  filter_upwards [pcp,solver,grows.eventually (cover W canon)] with m hp he hw
  obtain ⟨d,hd⟩ := describe _ _ hw
  apply decision_gap hp.1 (a m) (c m) (fun w => z m (eval (N m) w))
    (fun w => estimate m ∘ project m w) hp.2.1
  · intro hy
    obtain ⟨score,_,ht,_,paths⟩ := hp.2.2 (W (N m))
    refine ⟨d,?_⟩
    rw [hd,ht]
    simp [show ∀ x, score x = 0 from fun x => seed_zero (paths x) ⟨hy,rfl⟩]
  · intro hn w
    obtain ⟨score,bad,ht,no,paths⟩ := hp.2.2 (eval (N m) w)
    rw [ht]
    exact compiled_average _ _ bad score (no hn) paths
  intro w j
  have h := he (project m w j)
  rw [funext (same m w j)] at h
  exact h

end RhoFloor.Track95
