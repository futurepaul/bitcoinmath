module

public import RhoFloor.Frontier.Track98Minimum
public import RhoFloor.Frontier.Track98Entropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Equiv

variable {X I : Type}

/-- A node stores the whole u-bit word. False selects the left child. -/
def path (D : X → X × X) (x : X) (p : List Bool) :=
  p.foldl (fun y b => if b then (D y).2 else (D y).1) x

def joinNodes (pre : X × X → Option X) (l r : X ⊕ (X × X)) : X ⊕ (X × X) :=
  l.elim (fun x => r.elim (fun y => (pre (x,y)).elim (.inr (x,y)) Sum.inl) Sum.inr) Sum.inr

def ascend (pre : X × X → Option X) (d : ℕ) : (List Bool → X) → X ⊕ (X × X) :=
  Nat.rec (fun T => .inl (T [])) (fun _ go T =>
    joinNodes pre (go (fun p => T (false::p))) (go (fun p => T (true::p)))) d

def Oracle (D : X → X × X) (pre : X × X → Option X) :=
  (∀ p x, pre p = some x → D x = p) ∧ (∀ p, pre p = none → p ∉ Set.range D)

theorem ascend_correct (D : X → X × X) (pre : X × X → Option X) (ok : Oracle D pre)
    (d : ℕ) (T : List Bool → X) :
    (∀ x, ascend pre d T = .inl x → ∀ p : List Bool, p.length = d → path D x p = T p) ∧
    (∀ p, ascend pre d T = .inr p → p ∉ Set.range D) := by
  induction d generalizing T with
  | zero =>
    simp [ascend,path]
  | succ d ih =>
    have l := ih (fun p => T (false::p))
    have r := ih (fun p => T (true::p))
    rw [show ascend pre (d+1) T = joinNodes pre (ascend pre d (fun p => T (false::p)))
        (ascend pre d (fun p => T (true::p))) by rfl]
    cases hl : ascend pre d (fun p => T (false::p)) with
    | inr p => simpa [joinNodes] using l.2 p hl
    | inl x =>
      cases hr : ascend pre d (fun p => T (true::p)) with
      | inr p => simpa [joinNodes] using r.2 p hr
      | inl y =>
        cases hp : pre (x,y) with
        | none => simpa [joinNodes,hp] using ok.2 _ hp
        | some z =>
          simp only [joinNodes,Sum.elim_inl,hp,Option.elim_some,Sum.inl.injEq,Sum.inl_ne_inr,
            false_implies,implies_true,and_true]
          rintro _ rfl (_|⟨b,p⟩) h
          · simp at h
          have e : p.length = d := by simpa using h
          cases b
          · simpa [path,ok.1 _ _ hp] using l.1 _ hl p e
          · simpa [path,ok.1 _ _ hp] using r.1 _ hr p e

theorem tree_contradiction (D : X → X × X) (pre : X × X → Option X) (ok : Oracle D pre)
    (d s : ℕ) (T : List Bool → X) (cost : (List Bool → X) → ℕ)
    (hard : s < cost T) (wire : ∀ x, (∀ p : List Bool, p.length = d → path D x p = T p) → cost T ≤ s) :
    ∃ p, ascend pre d T = .inr p ∧ p ∉ Set.range D := by
  have h := ascend_correct D pre ok d T
  cases e : ascend pre d T with
  | inl x => exact (hard.not_ge (wire x (h.1 x e))).elim
  | inr p => exact ⟨p,rfl,h.2 _ e⟩

theorem fourth_power {M a c d : ℕ} (pos : 0 < M) (exp : 1 ≤ a) (small : 2*c < M)
    (depth : d ≤ c * Nat.log 2 M) :
    d*(M^2+M) < (M^4)^a ∧ (M^4)^a = M^(4*a) := by
  have h := Nat.log_le_self 2 M
  have hd : 2*d < M^2 := by nlinarith
  refine ⟨?_,pow_mul M 4 a |>.symm⟩
  calc
    _ ≤ d*(2*M^2) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = (2*d)*M^2 := by ring
    _ < M^2*M^2 := Nat.mul_lt_mul_of_pos_right hd (by positivity)
    _ = (M^4)^1 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) exp

theorem padding_rate {m a : ℕ} (ha : 0 < a) (hm : 3*a ≤ m) :
    let N := 2^(m/(3*a))
    2^(m/3-a) ≤ N^a ∧ N^a ≤ 2^(m/3) ∧
    Nat.clog 2 (32 * budget N (N^a)) ≤ 2*(m/3)+9 := by
  intro N
  have h : 1 ≤ m/(3*a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have hn : 2 ≤ N := Nat.pow_le_pow_right (n := 2) (by decide) h
  have hi : 3*(m/(3*a)*a) ≤ m := by nlinarith [Nat.mul_div_le m (3*a)]
  have lo : m < 3*(m/(3*a)*a)+3*a := by
    nlinarith [Nat.mod_lt m (show 0 < 3*a by omega), Nat.mod_add_div m (3*a)]
  have upper : N^a ≤ 2^(m/3) := by
    unfold N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,upper,?_⟩
  · unfold N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : N ≤ N^a := by simpa using Nat.pow_le_pow_right (n := N) (by omega) (show 1 ≤ a from ha)
  obtain ⟨_,_,_,bound,_⟩ := enumeration (by omega : 0 < N) hs
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add,mul_comm 2 (m/3),pow_mul]
  nlinarith [Nat.pow_le_pow_left upper 2]

theorem selector_E {a m d : ℕ} (ha : 0 < a) (hm : 3*a ≤ m) (width : d ≤ m)
    (selectorP restricted paddedE : Prop) (sim : selectorP → restricted)
    (pad : restricted → d ≤ m → paddedE) (cost localCost : ℕ)
    (hard : (2^(m/(3*a)))^a < localCost) (restrict : localCost ≤ cost) :
    selectorP → paddedE ∧ 2^(m/3-a) < cost := by
  have lower := (padding_rate ha hm).1
  exact fun h => ⟨pad (sim h) width,(lower.trans_lt hard).trans_le restrict⟩

/-- Finite padding model with the literal description budget and the first d coordinates. -/
theorem selector_E_witness :
    let a := 1
    let m := 36
    let N := 2^(m/(3*a))
    let d := Nat.clog 2 (32 * budget N (N^a))
    N = 4096 ∧ d = 32 ∧ d ≤ m ∧
    (∃ f : Fin d ↪ Fin m, ∀ i, (f i).val = i.val) ∧ 2^(m/3-a) < 4097 := by
  intro a m N d
  have width : d = 32 := by decide +kernel
  have fits : d ≤ m := width.le.trans (by decide +kernel)
  have hard : N^a < 4097 := by decide +kernel
  refine ⟨by decide +kernel,width,fits,?_⟩
  exact selector_E (a := a) (by decide +kernel) (by decide +kernel) fits
    (N^a < 4097) (N^a < 4097) _ id (fun _ h => ⟨Fin.castLEEmb h,fun _ => rfl⟩)
    4097 4097 hard le_rfl hard

def treeOutput (pre : X × X → Option X) (d : ℕ) (back : X × X → X × Bool)
    (T : List Bool → X) : X × Bool := (ascend pre d T).elim (fun x => (x,false)) back

/-- Closure under the two specific transductions, separate from correctness.
The instance index can range over arbitrary descriptions of a fixed format. -/
theorem selector_equivalence {L n s d a : ℕ} (ha : 0 < a)
    (C : I → X → X × Bool) (D : I → X → X × X) (pre : I → X × X → Option X)
    (back : I → X × X → X × Bool) (family : I → Bits L → Perm (Cube n))
    (read : I → ℕ → Bits L) (enc : I → I) (pack : X × Bool → Bits L)
    (table : I → Bits L → List Bool → X) (cost : I → (List Bool → X) → ℕ)
    (fpA : (I → X × Bool) → Prop) (fpS : (I → Bits L) → Prop)
    (replay : ∀ i, Replay (family i) (read i) a s d)
    (compile : ∀ i z, pack z ∈ Set.range (decoder (read i)) → z ∈ Set.range (C (enc i)))
    (query : ∀ i, Oracle (D i) (pre i))
    (resolve : ∀ i p, p ∉ Set.range (D i) → back i p ∉ Set.range (C i))
    (restriction : ∀ i z, LocalHard (family i z) s d → s < cost i (table i z))
    (wire : ∀ i z x, (∀ p : List Bool, p.length = d → path (D i) x p = table i z p) →
      cost i (table i z) ≤ s)
    (compileTime : ∀ f, fpA f → fpS (fun i => pack (f (enc i))))
    (queryTime : ∀ g, fpS g → fpA (fun i => treeOutput (pre i) d (back i) (table i (g i)))) :
    (∃ f, fpA f ∧ ∀ i, f i ∉ Set.range (C i)) ↔
    (∃ g, fpS g ∧ ∀ i, ¬ Bad (family i (g i)) s d) := by
  constructor
  · rintro ⟨f,t,h⟩
    refine ⟨_,compileTime f t,fun i bad => ?_⟩
    obtain ⟨w,_,e⟩ := compression ha _ _ (replay i) _ bad
    exact h _ (compile i _ ⟨w,e⟩)
  rintro ⟨g,t,h⟩
  refine ⟨_,queryTime g t,fun i => ?_⟩
  have hard := restriction i _ (not_not.mp (not_or.mp (h i)).2)
  obtain ⟨p,e,m⟩ := tree_contradiction _ _ (query i) d s _ _ hard (wire i (g i))
  simpa [treeOutput,e] using resolve i p m

theorem rr_window {a c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    (∃ α : ℝ, 1 < α*ε ∧ 1+α*c < a) ↔ 1+c/ε < a := by
  constructor
  · rintro ⟨α,l,u⟩
    have := (div_lt_iff₀ he).mpr (show c < α*c*ε by nlinarith [mul_lt_mul_of_pos_right l hc])
    linarith
  intro h
  have e : 1/ε < (a-1)/c := by
    rw [lt_div_iff₀ hc,div_mul_eq_mul_div,one_mul]
    linarith
  obtain ⟨α,l,u⟩ := exists_between e
  exact ⟨α,(div_lt_iff₀ he).mp l,by linarith [(lt_div_iff₀ hc).mp u]⟩

theorem support_density {L N gap : ℕ} (keys : Bits L → Bits (2^N)) (h : L+gap ≤ 2^N) :
    (Finset.univ.image keys).card * 2^gap ≤ Fintype.card (Bits (2^N)) := by
  apply le_trans (Nat.mul_le_mul_right _ Finset.card_image_le)
  rw [Finset.card_univ]
  simp only [Bits,Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

end RhoFloor.Track98
