module

public import RhoFloor.Frontier.Track58Bias

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

variable {V : Type} [AddCommGroup V]
abbrev Gate (V : Type) := BoolFn V × BoolFn V
abbrev Wires (V : Type) := Submodule Bit (BoolFn V)

/-- Most recent gate first. -/
def wires : List (Gate V) → Wires V
  | [] => RM V 1
  | g::l => wires l ⊔ Bit ∙ (g.1 * g.2)

def Legal : List (Gate V) → Prop
  | [] => True
  | g::l => Legal l ∧ g.1 ∈ wires l ∧ g.2 ∈ wires l

structure Circuit (V : Type) [AddCommGroup V] where
  gates : List (Gate V)
  legal : Legal gates

def Circuit.mcSize (C : Circuit V) := C.gates.length

def IsDCleanGate (d : ℕ) (g : Gate V) :=
  g.1 ∈ RM V d ∧ g.2 ∈ RM V d ∧ g.1 * g.2 ∈ RM V d

def IsDegDProgram (d : ℕ) (l : List (Gate V)) := Legal l ∧ ∀ g ∈ l, IsDCleanGate d g

open Classical in
def wild (d : ℕ) : List (Gate V) → List (BoolFn V)
  | [] => []
  | g::l => if IsDCleanGate d g then wild d l else g.1 * g.2 :: wild d l

def generated : List (BoolFn V) → Wires V
  | [] => ⊥
  | f::l => generated l ⊔ Bit ∙ f

omit [AddCommGroup V] in
theorem generated_append (l t : List (BoolFn V)) :
    generated (l ++ t) = generated l ⊔ generated t := by
  induction l with
  | nil => simp [generated]
  | cons a l ih => simp only [List.cons_append, generated, ih]; ac_rfl

variable [Fintype V] {d r A : ℕ}

def wildExcessRank (d : ℕ) (C : Circuit V) :=
  let U := generated (wild d C.gates)
  finrank Bit U - finrank Bit (U ⊓ RM V d : Wires V)

def Gap (d A : ℕ) (O : Wires V) :=
  O ≤ RM V d ∧ ∀ f ∈ O, f ≠ 0 → bias d f ≤ (1/2 : ℚ)^A

def Cheap (d : ℕ) (f : BoolFn V) := f ∈ RM V d ∧ (1/2 : ℚ)^(2^d) ≤ bias d f

omit [AddCommGroup V] in
theorem sum_dim (B D : Wires V) :
    finrank Bit (B ⊔ D : Wires V) ≤ finrank Bit B + finrank Bit D :=
  (Nat.le_add_right _ _).trans (finrank_sup_add_finrank_inf_eq B D).le

omit [AddCommGroup V] in
theorem generated_cost (l : List (BoolFn V)) : finrank Bit (generated l) ≤ l.length := by
  induction l with
  | nil => rw [generated, finrank_bot]; exact le_rfl
  | cons a l ih =>
    have h1 : finrank Bit (Bit ∙ a) ≤ 1 := by
      by_cases ha : a = 0
      · subst a; rw [span_singleton_eq_bot.mpr rfl, finrank_bot]; decide
      · rw [finrank_span_singleton ha]
    exact (sum_dim _ _).trans (Nat.add_le_add ih h1)

theorem correct_all (hd : 2 ≤ d) (l : List (Gate V)) (hl : Legal l) :
    ∃ t : List (BoolFn V), t.length + (wild d l).length = l.length ∧
      (∀ f ∈ t, Cheap d f) ∧ wires l ≤ RM V 1 ⊔ generated t ⊔ generated (wild d l) := by
  classical
  induction l with
  | nil => exact ⟨[], by simp [wild, generated, wires]⟩
  | cons g l ih =>
    obtain ⟨t, ht, hc, hw⟩ := ih hl.1
    rw [wild, wires]
    split_ifs with hg
    · obtain ⟨c, he, hb⟩ := corr_gate g.1 g.2
      have hm (U : Wires V) (h : g.1 ∈ U) (h' : g.2 ∈ U) : c ∈ U := by
        rcases he with rfl|rfl|rfl|rfl
        exacts [U.zero_mem, h, h', U.add_mem h h']
      have hlow := (RM V d).add_mem hg.2.2 (hm _ hg.1 hg.2.1)
      refine ⟨(g.1*g.2+c)::t, by simp [ht, Nat.succ_add], ?_, ?_⟩
      · simpa only [List.forall_mem_cons] using And.intro
          (show Cheap d (g.1*g.2+c) from ⟨hlow, corrected_gate_bias hd hlow hb⟩) hc
      · rw [generated, ← sup_assoc, sup_right_comm]
        refine sup_le (hw.trans le_sup_left) ((span_singleton_le_iff_mem _ _).mpr ?_)
        have hh := hw (hm _ hl.2.1 hl.2.2)
        have ha : g.1*g.2+c ∈ (RM V 1 ⊔ generated t ⊔ generated (wild d l)) ⊔
            Bit ∙ (g.1*g.2+c) := mem_sup_right (mem_span_singleton_self _)
        simpa using sub_mem ha (mem_sup_left hh)
    · refine ⟨t, by simp; omega, hc, ?_⟩
      rw [generated, ← sup_assoc]
      exact sup_le_sup_right hw _

theorem cheap_span (hd : 2 ≤ d) (l : List (BoolFn V)) (hc : ∀ f ∈ l, Cheap d f) :
    ∀ f ∈ RM V 1 ⊔ generated l, f ∈ RM V d ∧ (1/2 : ℚ)^(l.length * 2^d) ≤ bias d f := by
  induction l with
  | nil =>
    simp only [generated, sup_bot_eq, List.length_nil, zero_mul, pow_zero]
    exact fun f hf => ⟨affine_low hd hf, (affine_bias hd hf).ge⟩
  | cons a l ih =>
    rw [generated, ← sup_assoc]
    intro f hf
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hf
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
    obtain ⟨h1, h2⟩ := ih (fun x hx => hc x (by simp [hx])) u hu
    have h3 : Cheap d (c • a) := by
      rcases bit_cases c with rfl | rfl
      · simp only [zero_smul, Cheap, zero_mem, bias_zero, true_and]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      · simpa using hc a (by simp)
    refine ⟨add_mem h1 h3.1, ?_⟩
    rw [List.length_cons, Nat.succ_mul, pow_add]
    exact le_trans (mul_le_mul h2 h3.2 (by positivity) (le_trans (by positivity) h2))
      (multilin_tensorBias_mul_le_add h1 h3.1)


omit [AddCommGroup V] in
theorem disjoint_cost {O B D : Wires V} (ho : O ≤ B ⊔ D) (hb : O ⊓ B = ⊥) :
    finrank Bit O ≤ finrank Bit D := by
  have h := finrank_sup_add_finrank_inf_eq O B
  rw [hb, finrank_bot, add_zero] at h
  have hm := finrank_mono (show O ⊔ B ≤ B ⊔ D from sup_le ho le_sup_left)
  exact Nat.le_of_add_le_add_right
    (h.ge.trans (hm.trans ((sum_dim _ _).trans (Nat.add_comm _ _).le)))

theorem budget {k m : ℕ} (hk : 0 < k)
    (h : (1/2 : ℚ)^(m*k) ≤ (1/2 : ℚ)^A) : (A+k-1)/k ≤ m := by
  have := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℚ) < 1/2)
    (by norm_num : (1/2:ℚ) < 1)).mp h
  rw [Nat.div_le_iff_le_mul hk]
  omega

theorem gap_cost (C : Circuit V) (O : Wires V)
    (hd : 2 ≤ d) (hA : 1 ≤ A) (ho : O ≤ wires C.gates) (hg : Gap d A O) :
    finrank Bit O + wildExcessRank d C ≤ C.mcSize ∧
    ((wild d C.gates).length < finrank Bit O + wildExcessRank d C →
      finrank Bit O + wildExcessRank d C + (A + 2^d - 1)/2^d - 1 ≤ C.mcSize) := by
  obtain ⟨t, ht, hc, hw⟩ := correct_all hd C.gates C.legal
  let U := generated (wild d C.gates)
  let L := U ⊓ RM V d
  have hL : finrank Bit L + wildExcessRank d C ≤ (wild d C.gates).length := by
    exact (Nat.add_sub_of_le (finrank_mono (show L ≤ U from inf_le_left))).le.trans
      (generated_cost _)
  have hO : O ≤ RM V 1 ⊔ generated t ⊔ L := by
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (hw (ho hf))
    have ha' := (cheap_span hd t hc a ha).1
    exact mem_sup.mpr ⟨a, ha, b, ⟨hb, by simpa using sub_mem (hg.1 hf) ha'⟩, rfl⟩
  have hz : O ⊓ RM V 1 = ⊥ := by
    by_contra hn
    obtain ⟨a, ha, hne⟩ := exists_mem_ne_zero_of_ne_bot hn
    have h := hg.2 a ha.1 hne
    rw [affine_bias hd ha.2] at h
    exact (not_lt.mpr h) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hr := (disjoint_cost (D := generated t ⊔ L) (by rwa [← sup_assoc]) hz).trans
    ((sum_dim _ _).trans (Nat.add_le_add_right (generated_cost _) _))
  unfold Circuit.mcSize
  refine ⟨by omega, fun hwild => ?_⟩
  let m := C.gates.length - (finrank Bit O + wildExcessRank d C) + 1
  have hb : O ≤ RM V 1 ⊔ generated (t.take m) ⊔ (generated (t.drop m) ⊔ L) := by
    rw [sup_assoc (RM V 1), ← sup_assoc (generated _), ← generated_append,
      List.take_append_drop, ← sup_assoc]
    exact hO
  have hn : O ⊓ (RM V 1 ⊔ generated (t.take m)) ≠ ⊥ := by
    intro h
    have hm := (disjoint_cost hb h).trans
      ((sum_dim _ _).trans (Nat.add_le_add_right (generated_cost _) _))
    rw [List.length_drop] at hm
    unfold m at hm
    omega
  obtain ⟨a, ha, hne⟩ := exists_mem_ne_zero_of_ne_bot hn
  have hc' := (cheap_span hd (t.take m) (fun x hx => hc x (List.mem_of_mem_take hx)) a ha.2).2
  have hb' := budget (by positivity) (hc'.trans (hg.2 a ha.1 hne))
  rw [List.length_take] at hb'
  unfold m at hb'
  omega

theorem hybridDegD_wild_penalty_prefix_lb (C : Circuit V) (O : Wires V)
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hA : 1 ≤ A) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : Gap d A O)
    (hw : (wild d C.gates).length < r + wildExcessRank d C) :
    r + wildExcessRank d C + (A + 2^d - 1)/2^d - 1 ≤ C.mcSize := by
  subst r
  exact (gap_cost C O hd hA ho hg).2 hw


variable [Module Bit V]

def onSpace (S : Submodule Bit V) : Wires V where
  carrier := {f | ∀ x ∈ S, ∀ y ∈ S, f (x+y) - f x = f y - f 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg x hx y hy := by
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, hf x hx y hy, hg x hx y hy, add_sub_add_comm (f y)]
  smul_mem' c f hf x hx y hy := by simp only [Pi.smul_apply, ← smul_sub, hf x hx y hy]

omit [Fintype V] in
theorem cube_restrict (S : Submodule Bit V) (d : ℕ) (y : Fin d → S) (f : BoolFn V) (x : S) :
    cube d (fun i => (y i : V)) f x = cube d y (fun z : S => f z) x := by
  induction d generalizing f with
  | zero => rfl
  | succ n ih => exact ih (Fin.tail y) (diff (y 0 : V) f)

theorem freeze (l : List (Gate V)) (hl : Legal l) :
    ∃ S : Submodule Bit V, finrank Bit V ≤ finrank Bit S + l.length ∧ wires l ≤ onSpace S := by
  induction l with
  | nil =>
    refine ⟨⊤, by simp, ?_⟩
    intro f hf x _ y _
    simpa [cube, diff_apply] using hf (fun _ => y) x
  | cons g l ih =>
    obtain ⟨S, hs, hw⟩ := ih hl.1
    have hu := hw hl.2.1
    let L : S →ₗ[Bit] Bit := {
      toFun := fun x => g.1 x - g.1 0
      map_add' := fun x y => by
        simp only [Submodule.coe_add]
        rw [← sub_add_sub_cancel (g.1 (x.val+y.val)) (g.1 x) (g.1 0),
          hu x x.property y y.property, add_comm]
      map_smul' := fun c x => by
        rcases bit_cases c with rfl | rfl <;> simp }
    let T := L.ker.map S.subtype
    have ht : T ≤ S := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hz (x : V) (hx : x ∈ T) : g.1 x = g.1 0 := by
      obtain ⟨z,hz,rfl⟩ := hx
      exact sub_eq_zero.mp (show L z = 0 from hz)
    have hw' : wires l ≤ onSpace T := fun _ h x hx y hy => hw h x (ht hx) y (ht hy)
    refine ⟨T, ?_, sup_le hw' ((span_singleton_le_iff_mem _ _).mpr ?_)⟩
    · unfold T
      rw [finrank_map_subtype_eq, List.length_cons]
      have h := L.finrank_range_add_finrank_ker
      have hh := L.range.finrank_le
      rw [Module.finrank_self] at hh
      omega
    · intro x hx y hy
      simp only [Pi.mul_apply, hz (x+y) (T.add_mem hx hy), hz x hx, hz y hy, ← mul_sub,
        hw' hl.2.2 x hx y hy]

theorem unrestricted_bias (C : Circuit V) (hd : 2 ≤ d) {f : BoolFn V}
    (hf : f ∈ RM V d) (ho : f ∈ wires C.gates) :
    (1/2 : ℚ)^(d*C.mcSize) ≤ bias d f := by
  classical
  obtain ⟨S, hs, hw⟩ := freeze C.gates C.legal
  have h : (fun x : S => f x) ∈ RM S 1 := by
    intro y x
    simpa [cube, diff_apply] using hw ho x x.property (y 0) (y 0).property
  have hv (y : Fin d → S) : Phi_d d f (fun i => y i) = 0 := by
    unfold Phi_d
    change cube d _ f ((0 : S) : V) = 0
    rw [cube_restrict S d y f, affine_high hd h]; rfl
  refine le_trans ?_ (bias_ge_subspace S hd hf hv)
  rw [Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [Module.card_eq_pow_finrank (K := Bit), Module.card_eq_pow_finrank (K := Bit) (V := V)]
  simp only [Bit, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hs

theorem unrestricted_mc_ge_arank_div_d (C : Circuit V) (hd : 2 ≤ d) {f : BoolFn V}
    (hf : f ∈ RM V d) (ho : f ∈ wires C.gates) (hb : bias d f ≤ (1/2 : ℚ)^A) :
    (A+d-1)/d ≤ C.mcSize := by
  have h := (unrestricted_bias C hd hf ho).trans hb
  rw [Nat.mul_comm] at h
  exact budget (by omega) h

theorem postDegD_indicator_conditioning_lb (C : Circuit V) (h : ℕ)
    (_hh : h ≤ C.mcSize) (_base : IsDegDProgram d (C.gates.drop h))
    (hd : 2 ≤ d) {f : BoolFn V} (hf : f ∈ RM V d) (ho : f ∈ wires C.gates)
    (hb : bias d f ≤ (1/2 : ℚ)^A) : (A+2^d-1)/2^d ≤ C.mcSize := by
  have h₁ := unrestricted_bias C hd hf ho
  refine budget (by positivity) (le_trans ?_ (h₁.trans hb))
  apply (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℚ) < 1/2) (by norm_num)).mpr
  rw [Nat.mul_comm d]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le

theorem postDegD_multi (C : Circuit V) (h : ℕ)
    (hh : h ≤ C.mcSize) (base : IsDegDProgram d (C.gates.drop h))
    (O : Wires V) (hd : 2 ≤ d) (hr : 1 ≤ r) (hA : 1 ≤ A) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : Gap d A O) :
    max (r + wildExcessRank d C) ((A+2^d-1)/2^d) ≤ C.mcSize := by
  subst r
  obtain ⟨f,hf,hne⟩ := exists_mem_ne_zero_of_ne_bot (show O ≠ ⊥ by
    intro h'; rw [h', finrank_bot] at hr; omega)
  exact max_le (gap_cost C O hd hA ho hg).1
    (postDegD_indicator_conditioning_lb C h hh base hd (hg.1 hf) (ho hf) (hg.2 f hf hne))


abbrev Cube (n : ℕ) := Fin n → Bit
abbrev Pairs (k : ℕ) := Cube k × Cube k

def S₂ (k : ℕ) (x : Pairs k) : Bit := ∑ i, x.1 i * x.2 i

theorem pair_diff {k : ℕ} (a b x : Pairs k) :
    diff b (diff a (S₂ k)) x = ∑ i, (b.1 i * a.2 i + a.1 i * b.2 i) := by
  simp only [diff_apply, S₂, ← sum_sub_distrib, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  exact sum_congr rfl (fun i _ => by ring)

theorem pair_low (k : ℕ) : S₂ k ∈ RM (Pairs k) 2 := by
  rw [rm_succ]
  intro a
  rw [rm_succ]
  intro b y x
  simp only [cube, LinearMap.id_apply, pair_diff]

theorem pair_bias (k : ℕ) : bias 2 (S₂ k) = (1/2 : ℚ)^(2*k) := by
  have he (a : Pairs k) : bias 1 (diff a (S₂ k)) = if a = 0 then 1 else 0 := by
    rw [bias_succ]
    have hb (b : Pairs k) : bias 0 (diff b (diff a (S₂ k))) =
        phase (diff b (diff a (S₂ k)) 0) := by simp [bias, Phi_d, cube, avg_const]
    simp_rw [hb]
    have h := last_add (rm_succ.mp (pair_low k) a) Fin.elim0
    change ∀ x y, diff (x+y) (diff a (S₂ k)) 0 =
      diff x (diff a (S₂ k)) 0 + diff y (diff a (S₂ k)) 0 at h
    rw [char_avg h]
    congr 1
    apply propext
    constructor
    · intro hv
      apply Prod.ext
      · funext i
        simpa [-diff_apply, pair_diff, Pi.single_apply] using hv (0, Pi.single i 1)
      · funext i
        simpa [-diff_apply, pair_diff, Pi.single_apply] using hv (Pi.single i 1, 0)
    · rintro rfl b; simp [-diff_apply, pair_diff]
  rw [bias_succ]
  simp_rw [he]
  simp [avg, Pairs, Cube, Bit, ZMod.card, two_mul, pow_add]

omit [Fintype V] [Module Bit V] in
theorem build_parallel {ι : Type} (u v : ι → BoolFn V)
    (hu : ∀ i, u i ∈ RM V 1) (hv : ∀ i, v i ∈ RM V 1) (l : List ι) :
    let t := l.map fun i => (u i,v i)
    Legal t ∧ RM V 1 ≤ wires t ∧ ∀ i ∈ l, u i * v i ∈ wires t := by
  induction l with
  | nil => simp [wires, Legal]
  | cons i l ih =>
    simp only [List.map_cons, Legal, wires, List.forall_mem_cons]
    exact ⟨⟨ih.1, ih.2.1 (hu i), ih.2.1 (hv i)⟩, ih.2.1.trans le_sup_left,
      mem_sup_right (mem_span_singleton_self _), fun j hj => mem_sup_left (ih.2.2 j hj)⟩

theorem S₂_exact_mc (k : ℕ) :
    IsLeast {m | ∃ C : Circuit (Pairs k), C.mcSize = m ∧ S₂ k ∈ wires C.gates} k := by
  constructor
  · let u (i : Fin k) (x : Pairs k) := x.1 i
    let v (i : Fin k) (x : Pairs k) := x.2 i
    have h := build_parallel u v (by intro i y x; simp [cube, u])
      (by intro i y x; simp [cube, v]) (List.finRange k)
    refine ⟨⟨_,h.1⟩, by simp [Circuit.mcSize], ?_⟩
    rw [show S₂ k = ∑ i, u i * v i from funext fun x => by simp [S₂,u,v,Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ => h.2.2 i (by simp)
  · rintro m ⟨C,rfl,hC⟩
    have := unrestricted_mc_ge_arank_div_d C (by decide) (pair_low k) hC (pair_bias k).le
    omega


open Matrix
variable {n : ℕ}

def xorConvolution (f : BoolFn (Cube n)) : Matrix (Cube n) (Cube n) Bit :=
  Matrix.of fun x a => f (x+a)

def weight (f : BoolFn (Cube n)) := (univ.filter fun a => f a = 1).card

theorem sum_weight (f : BoolFn (Cube n)) : ∑ a, f a = (weight f : Bit) := by
  rw [weight, ← sum_boole]
  apply sum_congr rfl
  intro a _
  rcases bit_cases (f a) with h|h <;> simp [h]

theorem cube_twice (x : Cube n) : x + x = 0 := funext fun _ => twice _

theorem xorConvolution_sq_eq_weight_smul_one (f : BoolFn (Cube n)) :
    xorConvolution f * xorConvolution f = (weight f : Bit) • (1 : Matrix _ _ _) := by
  ext x y
  simp only [Matrix.mul_apply, xorConvolution, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl, mul_one, ← sum_weight, ← Equiv.sum_comp (Equiv.addLeft x) f]
    apply sum_congr rfl
    intro a _
    rw [add_comm a x, Equiv.coe_addLeft]
    rcases bit_cases (f (x+a)) with h|h <;> simp [h]
  rw [ite_eq_right he, mul_zero]
  apply sum_involution (fun a _ => x+a+y)
  · intro a _
    rw [← add_assoc, ← add_assoc, cube_twice, zero_add, add_assoc (x+a), cube_twice, add_zero,
      mul_comm (f (a+y)), twice]
  · intro a _ _ h
    rw [add_right_comm, add_eq_right] at h
    exact he (add_right_cancel (h.trans (cube_twice y).symm))
  · exact fun _ _ => mem_univ _
  · intro a _
    rw [← add_assoc, ← add_assoc, cube_twice, zero_add, add_assoc, cube_twice, add_zero]

theorem xor_swap (f g : BoolFn (Cube n)) :
    xorConvolution f *ᵥ g = xorConvolution g *ᵥ f := by
  funext x
  simp only [xorConvolution, mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun a => g (x+a)*f a)]
  simp only [Equiv.coe_addLeft, ← add_assoc, cube_twice, zero_add, mul_comm]

def d₁ (f : BoolFn (Cube n)) := span Bit (Set.range fun a => diff a f)

theorem shift_range (f : BoolFn (Cube n)) :
    LinearMap.range (xorConvolution f).mulVecLin = d₁ f ⊔ Bit ∙ f := by
  rw [Matrix.range_mulVecLin]
  have hs (a : Cube n) : (xorConvolution f).col a = diff a f + f :=
    funext fun x => (sub_add_cancel _ _).symm
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [hs]
    exact add_mem (mem_sup_left (subset_span ⟨a,rfl⟩)) (mem_sup_right (mem_span_singleton_self _))
  · have h (a : Cube n) : (xorConvolution f).col a ∈ span Bit (Set.range (xorConvolution f).col) :=
      subset_span ⟨a,rfl⟩
    have h0 := h 0
    rw [show (xorConvolution f).col 0 = f from funext fun x => by simp [Matrix.col,xorConvolution]] at h0
    refine sup_le (span_le.mpr ?_) ((span_singleton_le_iff_mem _ _).mpr h0)
    rintro _ ⟨a,rfl⟩
    change diff a f ∈ span Bit (Set.range (xorConvolution f).col)
    simpa only [hs, add_sub_cancel_right] using sub_mem (h a) h0

theorem shift_not_derivative (f : BoolFn (Cube n)) (hf : f ≠ 0) : f ∉ d₁ f := by
  intro h
  have witness (u : BoolFn (Cube n)) (hu : u ∈ d₁ f) :
      ∃ g : BoolFn (Cube n), xorConvolution f *ᵥ g = u ∧ ∑ a, g a = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a,rfl⟩ := hu
      refine ⟨Pi.single a 1 - Pi.single 0 1, ?_, ?_⟩
      · rw [mulVec_sub, mulVec_single_one, mulVec_single_one]
        ext x; simp [Matrix.col, xorConvolution, Function.swap]
      · simp [sum_sub_distrib, Pi.single_apply]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨b,rfl,hb⟩ := hy
      exact ⟨a+b, by simp [mulVec_add, sum_add_distrib, ha, hb]⟩
    | smul c x _ hx =>
      obtain ⟨a,rfl,ha⟩ := hx
      exact ⟨c • a, by simp [mulVec_smul, ← Finset.mul_sum, ha]⟩
  obtain ⟨g, hg, hz⟩ := witness f h
  rw [xor_swap] at hg
  have ht := congrArg (fun v => xorConvolution g *ᵥ v) hg
  change xorConvolution g *ᵥ xorConvolution g *ᵥ f = xorConvolution g *ᵥ f at ht
  rw [mulVec_mulVec] at ht
  simp only [xorConvolution_sq_eq_weight_smul_one, ← sum_weight, hz,
    zero_smul, zero_mulVec, hg] at ht
  exact hf ht.symm

theorem derivative_dim (f : BoolFn (Cube n)) (hf : f ≠ 0) :
    finrank Bit (d₁ f) + 1 = (xorConvolution f).rank := by
  have h : d₁ f ⊓ Bit ∙ f = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hu.2
    rcases bit_cases c with rfl|rfl
    · simp
    · exact (shift_not_derivative f hf (by simpa using hu.1)).elim
  have hh := finrank_sup_add_finrank_inf_eq (d₁ f) (Bit ∙ f)
  rw [h, finrank_bot, add_zero, finrank_span_singleton hf, ← shift_range] at hh
  exact hh.symm

theorem xorConvolution_parity (f : BoolFn (Cube n)) :
    ((weight f : Bit) = 0 → finrank Bit (d₁ f) ≤ 2^(n-1)-1) ∧
    ((weight f : Bit) = 1 → finrank Bit (d₁ f) = 2^n-1) := by
  let L := (xorConvolution f).mulVecLin
  have hcard : Fintype.card (Cube n) = 2^n := by simp [Cube, Bit, ZMod.card]
  constructor
  · intro he
    by_cases hz : f = 0
    · subst f
      have hd : d₁ (0 : BoolFn (Cube n)) = ⊥ := by simp [d₁]
      rw [hd, finrank_bot]; omega
    have hi : L.range ≤ L.ker := by
      rintro _ ⟨v,rfl⟩
      change xorConvolution f *ᵥ xorConvolution f *ᵥ v = 0
      rw [mulVec_mulVec, xorConvolution_sq_eq_weight_smul_one, he, zero_smul, zero_mulVec]
    have h := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, hcard] at h
    have h1 : finrank Bit (d₁ f) + 1 = finrank Bit L.range := derivative_dim f hz
    have h2 := finrank_mono hi
    cases n with
    | zero => simp only [pow_zero] at h; omega
    | succ n => rw [pow_succ] at h; simp only [Nat.add_sub_cancel]; omega
  · intro he
    have hz : f ≠ 0 := by
      rw [← sum_weight] at he
      rintro rfl; simp at he
    have hi : L.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      have h : xorConvolution f *ᵥ v = 0 := hv
      have hh := congrArg (fun w => xorConvolution f *ᵥ w) h
      change v = 0
      simpa only [mulVec_mulVec, xorConvolution_sq_eq_weight_smul_one, he, one_smul,
        one_mulVec, mulVec_zero] using hh
    have h := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, hcard, hi, finrank_bot] at h
    have h1 : finrank Bit (d₁ f) + 1 = finrank Bit L.range := derivative_dim f hz
    omega

section Fourier
variable {V : Type} [Fintype V] [AddCommGroup V]

omit [AddCommGroup V] in
/-- Expanding the two left-input indicators gives four signed correlations. -/
theorem split_gate_fourier (f u v : BoolFn V) :
    2*corr (f+u*v) = corr f + corr (f+u) + corr (f+v) - corr (f+(u+v)) := by
  have h (a b c : Bit) : 2 * phase (a+b*c) =
      phase a + phase (a+b) + phase (a+c) - phase (a+(b+c)) := by
    rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
      rcases bit_cases c with rfl|rfl <;> simp [phase] <;> norm_num
  unfold corr avg
  rw [← mul_div_assoc,Finset.mul_sum,← add_div,← add_div,← sub_div,
    ← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact congrArg (fun z : ℚ => z / Fintype.card V) (sum_congr rfl fun i _ => h (f i) (u i) (v i))

omit [AddCommGroup V] in
theorem eliminate_gate (W : Wires V) (f u v : BoolFn V) (hu : u ∈ W) (hv : v ∈ W) :
    ∃ g ∈ W, |corr (f+u*v)|/2 ≤ |corr (f+g)| := by
  by_contra! h
  have he := split_gate_fourier f u v
  have h0 := abs_lt.mp (h _ W.zero_mem)
  rw [add_zero] at h0
  have h1 := abs_lt.mp (h _ hu)
  have h2 := abs_lt.mp (h _ hv)
  have h3 := abs_lt.mp (h _ (W.add_mem hu hv))
  cases le_total 0 (corr (f+u*v)) with
  | inl hp => rw [abs_of_nonneg hp] at *; linarith
  | inr hn => rw [abs_of_nonpos hn] at *; linarith

theorem suffix_correlation (l : List (Gate V)) (hl : Legal l)
    (h : ℕ) (hh : h ≤ l.length) (f : BoolFn V) (w : BoolFn V) (hw : w ∈ wires l) :
    ∃ g ∈ wires (l.drop h), |corr (f+w)| * (1/2 : ℚ)^h ≤ |corr (f+g)| := by
  induction h generalizing l w with
  | zero => exact ⟨w,hw,by simp⟩
  | succ h ih =>
    cases l with
    | nil => simp at hh
    | cons a l =>
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hw
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
      have hstep : ∃ w ∈ wires l, |corr (f + (u + c • (a.1*a.2)))|/2 ≤ |corr (f+w)| := by
        rcases bit_cases c with rfl | rfl
        · exact ⟨u,hu,by simp⟩
        obtain ⟨b,hb,he⟩ := eliminate_gate _ (f+u) _ _ hl.2.1 hl.2.2
        exact ⟨u+b,add_mem hu hb,by simpa [add_assoc] using he⟩
      obtain ⟨w,hw,hc⟩ := hstep
      obtain ⟨g,hg,he⟩ := ih l hl.1 (by simpa using hh) w hw
      refine ⟨g,hg,le_trans ?_ he⟩
      rw [pow_succ',← mul_assoc,← div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem postDegD_indicator_witness {d : ℕ} (C : Circuit V) (h : ℕ)
    (hh : h ≤ C.mcSize) (base : IsDegDProgram d (C.gates.drop h)) (hd : 2 ≤ d)
    (f : BoolFn V) (hf : f ∈ RM V d) (ho : f ∈ wires C.gates) :
    ∃ g ∈ wires (C.gates.drop h), (1/2:ℚ)^h ≤ |corr (f+g)| ∧
      (1/2:ℚ)^(h*2^d) ≤ bias d (f+g) := by
  obtain ⟨g,hg,he⟩ := suffix_correlation _ C.legal h hh f f ho
  have hz : f+f = 0 := funext fun _ => twice _
  have hc : (1/2:ℚ)^h ≤ |corr (f+g)| := by simpa [hz,corr,phase,avg_const] using he
  have low (l : List (Gate V)) (h : IsDegDProgram d l) : wires l ≤ RM V d := by
    induction l with
    | nil => exact affine_low hd
    | cons a l ih =>
      exact sup_le (ih ⟨h.1.1,fun b hb => h.2 b (by simp [hb])⟩)
        ((span_singleton_le_iff_mem _ _).mpr (h.2 a (by simp)).2.2)
  refine ⟨g,hg,hc,le_trans ?_ (gowers_mono (add_mem hf (low _ base hg)))⟩
  rw [pow_mul]
  have he' := pow_le_pow_left₀ (by positivity) hc (2^d)
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ corr (f+g) ^ (2^d) by
    cases d with
    | zero => omega
    | succ d => rw [pow_succ,pow_mul]; exact sq_nonneg _)] at he'
  exact he'

end Fourier

section Outputs

omit [Module Bit V] in
/-- The coefficient map sends an output selector to the corresponding XOR.
The bias gap itself rules out dependence among the outputs. -/
theorem selector_gap (C : Circuit V) (L : (Fin r → Bit) →ₗ[Bit] BoolFn V)
    (hA : 1 ≤ A) (hc : ∀ c, L c ∈ wires C.gates)
    (hd : ∀ c, L c ∈ RM V d) (hb : ∀ c, c ≠ 0 → bias d (L c) ≤ (1/2:ℚ)^A) :
    finrank Bit L.range = r ∧ L.range ≤ wires C.gates ∧ Gap d A L.range := by
  have hi : L.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro c h
    by_contra hn
    have h' := hb c hn
    rw [LinearMap.mem_ker.mp h,bias_zero] at h'
    exact (not_lt.mpr h') (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hi),
      Module.finrank_pi,Fintype.card_fin]
  · rintro _ ⟨c,rfl⟩; exact hc c
  · rintro _ ⟨c,rfl⟩; exact hd c
  · rintro _ ⟨c,rfl⟩ hn; exact hb c (fun he => hn (by rw [he,map_zero]))

end Outputs

end
end RhoFloor.Track58
