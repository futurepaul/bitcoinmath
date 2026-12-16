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

def rails (ref : Fin n) (C : Cube n → F) (s : Cube n) (t : F) := C (Function.update s ref t)

def baseEdge (ref : Fin n) (s t : Cube n) := Neighbor s t ∧ s ref = 0 ∧ t ref = 0

/-- The finite compiler premise at one length, shared with the concrete model below. -/
def compiledInstance {q : ℕ} (L K J : ℕ) (σ : Fin L → Fin 3 → F)
    (final : Cube n → Fin L → Fin 3 → Cube n) (ref : Fin n) (yes : Prop) (W : Cube n → F)
    (a : Fin q → ℝ) (c : ℝ) (z : (Cube n → F) → Fin q → ℝ) :=
  0 < budget L K J ∧ (∑ j, |a j| ≤ budget L K J) ∧
    ∀ C, ∃ (score : Cube n → ℝ) (bad : Cube n → F),
      tally a (z C) c = (𝔼 x, score x) ∧
      (¬yes → 1/2 ≤ 𝔼 x, val (bad x)) ∧
      ∀ x, compiledSeed L K σ (final x) (rails ref C) (baseEdge ref)
        (yes ∧ C = W) (bad x) (score x)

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
    (σ : (m : ℕ) → Fin (L m) → Fin 3 → F)
    (final : (m : ℕ) → Cube (N m) → Fin (L m) → Fin 3 → Cube (N m))
    (ref : (m : ℕ) → Fin (N m)) (bill save : ℕ → ℕ) (d : ℕ)
    (saving : ∀ c : ℕ, ∀ᶠ n in atTop, c*Nat.clog 2 n ≤ save n ∧ save n ≤ n)
    (cost : ∀ᶠ m in atTop, m ≤ N m ∧ N m ≤ m + d*Nat.clog 2 (N m) ∧
      bill m ≤ 2^(d*Nat.clog 2 (N m))*2^(N m-save (N m))) :
    let z := fun m (C : Cube (N m) → F) j => designated (fun x => C (A m j x+b m j)) (i m)
    (∀ᶠ m in atTop, compiledInstance (L m) (K m) (J m) (σ m) (final m) (ref m)
      (H m) (W (N m)) (a m) (c m) (z m)) →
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
    exact compiled_average _ _ (final m) bad score (no hn) paths
  intro w j
  have h := he (project m w j)
  rw [funext (same m w j)] at h
  exact h

/-- A two-clause decoder. At mode zero the first clause has mixed signs.
At mode one the two clauses demand opposite values of one proof bit. -/
def modelSigns (mode : F) : Fin 2 → Fin 3 → F := ![![1,mode,1],![0,0,0]]

def modelWeights (mode : F) : Fin 3 → ℝ := ![2+val mode,9-3*val mode,13]

def modelTests (T : Cube 2 → F → F) : Fin 3 → ℝ :=
  ![val (decode T 0),val (T 0 0+T ![1,0] 0),val (T 0 1+T ![1,0] 1)]

def roundTrip (T : Cube 2 → F → F) (σ : Fin 3 → F) (i : Fin 4) :=
  edge T (pairWeights i) (pairSigns σ i) 0 ![1,0] + edge T |pairWeights i| 0 ![1,0] 0

private theorem model_cost (mode : F) (T : Cube 2 → F → F) :
    tally (modelWeights mode) (modelTests T) (val mode) =
    (∑ j, clauseCost T (modelSigns mode j) (fun _ => 0) 0 (roundTrip T (modelSigns mode j))) +
      edge T 1 0 0 ![1,0] := by
  have flipVal (x : F) : val (1+x) = 1-val x := by
    rcases bit x with rfl|rfl <;> simp [val]
  have flipEdge (x y : F) : val (1+x+y) = 1-val (x+y) := by rw [add_assoc,flipVal]
  rcases bit mode with rfl|rfl <;>
    norm_num [tally,modelWeights,modelTests,Fin.sum_univ_three,Fin.sum_univ_two,clauseCost,
      modelSigns,singles,literal,Fin.sum_univ_four,roundTrip,pairWeights,pairSigns,edge,
      flipEdge,flipVal,show val 0 = 0 by simp [val],show val 1 = 1 by simp [val],
      add_comm (T ![1,0] 0) (T 0 0),add_comm (T ![1,0] 1) (T 0 1)] <;> ring

private theorem model_seed (mode : F) (C : Cube 2 → F) :
    compiledSeed 2 1 (modelSigns mode) (fun _ _ => ![1,0]) (rails 1 C) (baseEdge 1)
      (mode = 0 ∧ C = 0) (rejection (rails 1 C) (modelSigns mode) (fun _ _ => ![1,0]))
      (tally (modelWeights mode) (modelTests (rails 1 C)) (val mode)) := by
  have forward : baseEdge (n := 2) 1 0 ![1,0] := by
    refine ⟨⟨0,zero_ne_one,?_⟩,rfl,rfl⟩
    intro j h
    fin_cases j <;> simp_all
  have back : baseEdge (n := 2) 1 ![1,0] 0 := by
    refine ⟨⟨0,one_ne_zero,?_⟩,rfl,rfl⟩
    intro j h
    fin_cases j <;> simp_all
  have rep (i : Fin 4) : (![0,0,0,0] : Fin 4 → Cube 2) i = 0 := by fin_cases i <;> rfl
  refine ⟨rfl,fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => ![1,0],
    fun j => roundTrip (rails 1 C) (modelSigns mode j),fun _ => edge (rails 1 C) 1 0 0 ![1,0],
    ?_,?_,?_,?_,?_⟩
  · intro j i
    simp only [rep]
    exact ⟨0,![1,0],[],[(![1,0],0)],rfl,forward,⟨rfl,back,rfl⟩,by simp [roundTrip,toll]⟩
  · intro i
    exact ⟨0,![1,0],[],[],rfl,forward,rfl,by simp [toll]⟩
  · intro agree j k
    exact congrArg (fun b => modelSigns mode j k + b)
      ((show ∀ a b : F, a+b = 0 → a = b by decide) _ _ (agree 0))
  · rintro ⟨rfl,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro j
      fin_cases j <;> simp [modelSigns,violation,literal,decode,rails]
    · intro j i
      simp [roundTrip,edge,rails,decode,val]
    · intro i
      simp [edge,rails,val]
  simpa using model_cost mode (rails 1 C)

private theorem model_rejects (T : Cube 2 → F → F) :
    rejection T (modelSigns 1) (fun _ _ => ![1,0]) = 1 := by
  apply ite_eq_left
  rcases bit (decode T ![1,0]) with h|h
  · exact ⟨0,by simp [violation,literal,modelSigns,h]⟩
  exact ⟨1,by simp [violation,literal,modelSigns,h]⟩

/-- Even though all unsigned route mismatches vanish, the zero word is rejected.
The actual physical score is one and every valid rejection count is positive. -/
theorem zero_word_rejection :
    let run := compiledSeed 2 1 (modelSigns 1) (fun _ _ => ![1,0])
      (fun _ _ => 0) (baseEdge (n := 2) 1) False
    run 1 1 ∧ ∀ bad score, run bad score → 0 < val bad ∧ 1 ≤ score := by
  intro run
  constructor
  · have h := model_seed 1 0
    rw [model_rejects] at h
    simpa [run,tally,modelTests,Fin.sum_univ_three,decode,rails,val] using! h
  intro bad score h
  have hb : bad = 1 := h.1.trans (model_rejects _)
  have lower := seed_lower h
  simpa [hb,val] using lower

private theorem model_projection (u v : Cube 2) (C : Cube 2 → F) :
    designated (fun x : Cube 2 => C (x 0 • u + v)) 0 = val (C v + C (u+v)) := by
  simp [designated,oriented]

/-- Both decoder modes use a single two-bit word. Three affine calls read its
reference derivative and the two horizontal derivatives. Descriptions are
truth tables, with exact designated influence as the estimator. -/
theorem finite_nonvacuity (mode : F) :
    ∃ (A : Fin 3 → Cube 2 →ₗ[F] Cube 2) (b : Fin 3 → Cube 2)
      (project : (Cube 2 → F) → Fin 3 → Cube 2 → F) (estimate : (Cube 2 → F) → ℝ),
      (∀ C j x, project C j x = C (A j x+b j)) ∧
      (∀ C, |estimate C - designated C 0| ≤ 1/(8*budget 2 1 2)) ∧
      compiledInstance 2 1 2 (modelSigns mode) (fun _ _ _ => ![1,0]) 1 (mode = 0) 0
        (modelWeights mode) (val mode) (fun C j => designated (fun x => C (A j x+b j)) 0) ∧
      (mode = 0 ↔ ∃ C, tally (modelWeights mode) (estimate ∘ project C) (val mode) < 1/4) := by
  let u : Fin 3 → Cube 2 := ![![0,1],![1,0],![1,0]]
  let b : Fin 3 → Cube 2 := ![0,0,![0,1]]
  let A (j : Fin 3) : Cube 2 →ₗ[F] Cube 2 :=
    (LinearMap.proj (R := F) (φ := fun _ : Fin 2 => F) 0).smulRight (u j)
  let project := fun (C : Cube 2 → F) j x => C (A j x + b j)
  let estimate := fun (C : Cube 2 → F) => designated C 0
  let z := fun (C : Cube 2 → F) j => designated (project C j) 0
  have tests (C) : z C = modelTests (rails 1 C) := by
    funext j
    change designated (fun x : Cube 2 => C (x 0 • u j + b j)) 0 = _
    rw [model_projection]
    fin_cases j <;> simp [u,b,modelTests,rails,decode] <;>
      congr 3 <;> funext k <;> fin_cases k <;> simp
  have acc (C) : |estimate C - designated C 0| ≤ 1/(8*budget 2 1 2) := by
    norm_num [estimate,budget]
  have hp : compiledInstance 2 1 2 (modelSigns mode) (fun _ _ _ => ![1,0]) 1 (mode = 0) 0
      (modelWeights mode) (val mode) z := by
    refine ⟨by norm_num [budget],?_,?_⟩
    · rcases bit mode with rfl|rfl <;> norm_num [budget,modelWeights,Fin.sum_univ_three,val]
    intro C
    refine ⟨fun _ => tally (modelWeights mode) (modelTests (rails 1 C)) (val mode),
      fun _ => rejection (rails 1 C) (modelSigns mode) (fun _ _ => ![1,0]),
      by simp [tests],?_,fun _ => model_seed mode C⟩
    intro hn
    rw [(bit mode).resolve_left hn]
    norm_num [model_rejects,val]
  refine ⟨A,b,project,estimate,fun _ _ _ => rfl,acc,hp,?_⟩
  apply decision_gap hp.1 (modelWeights mode) (val mode) z (fun C => estimate ∘ project C) hp.2.1
  · intro yes
    obtain ⟨score,_,ht,_,paths⟩ := hp.2.2 0
    exact ⟨0,ht.trans (by simp [show ∀ x, score x = 0 from fun x => seed_zero (paths x) ⟨yes,rfl⟩])⟩
  · intro no C
    obtain ⟨score,bad,ht,hn,paths⟩ := hp.2.2 C
    rw [ht]
    exact compiled_average _ _ _ bad score (hn no) paths
  exact fun C j => acc (project C j)

end RhoFloor.Track95
