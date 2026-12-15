module

public import RhoFloor.Frontier.Track80Projection

/-! Freezing a linear part costs one observation, even after a long frozen prefix. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule

variable {n k j : ℕ} {P V : Bank n} {a b c g h : Signal n}

theorem drop_wire (ha : a ∈ plus P g) (hb : b ∈ plus P g) :
    a ∈ P ∨ b ∈ P ∨ a+b ∈ P := by
  rcases cases_plus ha with h|⟨u,hu,rfl⟩
  · exact Or.inl h
  rcases cases_plus hb with h|⟨v,hv,rfl⟩
  · exact Or.inr (Or.inl h)
  right; right
  simpa [add_add_add_comm u g v g] using (show u+v ∈ P from add_mem hu hv)

/-- Normalize a gate so that at most one input uses the newest wire. -/
theorem normalize_gate (ho : 1 ≤ P) (ha : a ∈ plus P g) (hb : b ∈ plus P g) :
    ∃ r ∈ plus P g, ∃ s ∈ P, a*b = r*s := by
  rcases drop_wire ha hb with h|h|h
  · exact ⟨_,hb,_,h,mul_comm _ _⟩
  · exact ⟨_,ha,_,h,rfl⟩
  exact ⟨_,ha,_,add_mem (one_le.mp ho) h,by simp [mul_add,← add_assoc]⟩

private theorem reduce_pair (ha : a ∈ plus P g) (hn : a ∉ P) (hb : b ∈ plus P g) :
    b ∈ P ∨ a+b ∈ P := (drop_wire ha hb).resolve_left hn

theorem pigeonhole (ha : a ∈ plus (plus P g) h) (hb : b ∈ plus (plus P g) h)
    (hc : c ∈ plus (plus P g) h) :
    a ∈ P ∨ b ∈ P ∨ c ∈ P ∨ a+b ∈ P ∨ a+c ∈ P ∨ b+c ∈ P ∨ a+b+c ∈ P := by
  by_cases h1 : a ∈ plus P g
  · rcases drop_wire hb hc with hb'|hc'|he
    · have := drop_wire h1 hb'; tauto
    · have := drop_wire h1 hc'; tauto
    · have := drop_wire h1 he; rw [← add_assoc] at this; tauto
  rcases reduce_pair ha h1 hb with b'|b' <;> rcases reduce_pair ha h1 hc with c'|c'
  · have := drop_wire b' c'; tauto
  · have := drop_wire b' c'; rw [add_left_comm b a c,← add_assoc] at this; tauto
  · have := drop_wire b' c'; tauto
  · have := drop_wire b' c'; rw [add_add_add_comm a b a c,double,zero_add] at this; tauto

abbrev Base (V : Bank n) := A n ⊔ flat V 1

theorem base_aff : Base V ≤ flat V (A n) := sup_le global_flat (raise_flat unitA)
theorem base_up (a : Signal n) : Base V ≤ Base (plus V a) :=
  sup_le_sup_left (refine_flat le_sup_left) _

theorem lock (ha : a ∈ Base V) :
    ∃ q ∈ A n, a ∈ flat (plus V q) 1 := by
  obtain ⟨q,hq,r,hr,rfl⟩ := mem_sup.mp ha
  exact ⟨_,hq,add_mem (frozen (new_mem _ _)) (refine_flat le_sup_left hr)⟩

theorem freeze_prefix (hp : Program (A n) j P) :
    ∃ V, Tests .linear (2*j) V ∧ P ≤ Base V := by
  induction hp with
  | start => exact ⟨_,.start,le_sup_left⟩
  | @gate j P a b _ ha hb ih =>
    obtain ⟨V,hv,h⟩ := ih
    obtain ⟨q,hq,hqa⟩ := lock (h ha)
    obtain ⟨r,hr,hrb⟩ := lock (base_up q (h hb))
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    exact ⟨_,(hv.step hq).step hr,plus_le ((h.trans (base_up q)).trans (base_up r))
      (mem_sup_right (flat_scale (refine_flat le_sup_left hqa) hrb))⟩

private theorem pair_constant (ha : a ∈ flat V (A n)) (he : a+b ∈ flat V 1) :
    a*b ∈ flat V (A n) := by
  have e := flat_scale he ha
  rw [add_mul,idem,mul_comm b] at e
  simpa [← add_assoc] using add_mem ha e

private theorem triple_constant (ha : a ∈ flat V (A n)) (hb : b ∈ flat V (A n))
    (he : a+b+c ∈ flat V 1) : a*b*c ∈ flat V (Q n) := by
  have eq : (a+b+c)*(a*b) = a*b*c := by
    rw [add_mul, add_mul, ← mul_assoc a, idem, mul_left_comm b a b, idem,
      double,zero_add,mul_comm]
  rw [← eq]
  exact flat_scale he (flat_prod ha hb)

theorem lock_triple (hv : Tests .linear k V) (hp : P ≤ Base V)
    (ha : a ∈ plus (plus P g) h) (hb : b ∈ plus (plus P g) h)
    (hc : c ∈ plus (plus P g) h) (hs : plus (plus P g) h ≤ flat V (A n)) :
    ∃ W, Tests .linear (k+1) W ∧ V ≤ W ∧ a*b*c ∈ flat W (Q n) := by
  have up (q : Signal n) : plus (plus P g) h ≤ flat (plus V q) (A n) :=
    hs.trans (refine_flat le_sup_left)
  rcases pigeonhole ha hb hc with e|e|e|e|e|e|e <;>
    obtain ⟨q,hq,he⟩ := lock (hp e) <;> refine ⟨_,hv.step hq,le_sup_left,?_⟩
  · exact flat_prod (flat_scale he (up q hb)) (up q hc)
  · rw [mul_comm a]; exact flat_prod (flat_scale he (up q ha)) (up q hc)
  · rw [mul_comm]; exact flat_scale he (flat_prod (up q ha) (up q hb))
  · exact flat_prod (pair_constant (up q ha) he) (up q hc)
  · rw [mul_right_comm]; exact flat_prod (pair_constant (up q ha) he) (up q hb)
  · rw [mul_assoc]; exact flat_prod (up q ha) (pair_constant (up q hb) he)
  · exact triple_constant (up q ha) (up q hb) he

theorem first_gate (hv : Tests .linear k V) (hp : P ≤ Base V) (ha : a ∈ P) (hb : b ∈ P) :
    ∃ W, Tests .linear (k+1) W ∧ P ≤ Base W ∧ plus P (a*b) ≤ flat W (A n) := by
  obtain ⟨q,hq,e⟩ := lock (hp ha)
  have hh := hp.trans (base_up q)
  exact ⟨_,hv.step hq,hh,plus_le (hh.trans base_aff) (flat_scale e (base_aff (hh hb)))⟩

theorem second_gate (hv : Tests .linear k V) (hp : P ≤ Base V) (ho : 1 ≤ P)
    (hs : plus P g ≤ flat V (A n)) (ha : a ∈ plus P g) (hb : b ∈ plus P g) :
    ∃ W, Tests .linear (k+1) W ∧ P ≤ Base W ∧ plus (plus P g) (a*b) ≤ flat W (A n) := by
  obtain ⟨r,hr,s,hss,e⟩ := normalize_gate ho ha hb
  obtain ⟨q,hq,eq⟩ := lock (hp hss)
  rw [e,mul_comm]
  have hh : plus P g ≤ flat (plus V q) (A n) := hs.trans (refine_flat le_sup_left)
  exact ⟨_,hv.step hq,hp.trans (base_up q),plus_le hh (flat_scale eq (hh hr))⟩

theorem finish_gate (hp : P ≤ flat V (A n)) (ha : a ∈ P) (hb : b ∈ P) :
    plus P (a*b) ≤ flat V (Q n) :=
  plus_le (hp.trans (raise_flat aq)) (flat_prod (hp ha) (hp hb))

theorem last_pair {u v : Signal n} (hv : Tests .linear k V) (hp : P ≤ Base V)
    (ho : 1 ≤ plus (plus P g) h) (hs : plus (plus P g) h ≤ flat V (A n))
    (ha : a ∈ plus (plus P g) h) (hb : b ∈ plus (plus P g) h)
    (hu : u ∈ plus (plus (plus P g) h) (a*b)) (hw : v ∈ plus (plus (plus P g) h) (a*b)) :
    ∃ W, Tests .linear (k+1) W ∧ plus (plus (plus (plus P g) h) (a*b)) (u*v) ≤ flat W (Q n) := by
  obtain ⟨r,hr,s,hss,e⟩ := normalize_gate ho hu hw
  obtain ⟨W,hW,l,ht⟩ := lock_triple hv hp ha hb hss hs
  have hh := hs.trans (refine_flat l)
  rw [e]
  refine ⟨_,hW,plus_le (finish_gate hh ha hb) ?_⟩
  rcases cases_plus hr with hr|⟨w,hww,rfl⟩
  · exact flat_prod (hh hr) (hh hss)
  rw [add_mul]
  exact add_mem (flat_prod (hh hww) (hh hss)) ht

end RhoFloor.Track80
