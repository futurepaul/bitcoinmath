module

public import RhoFloor.Frontier.Track80Pigeonhole

/-! Walls for unrestricted XOR–AND programs, including reconvergent use of wires. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule

variable {n k j s : ℕ} {P V : Bank n} {a b f g r w : Signal n}

theorem budget (h : MCle f s) : ∃ P, Program (A n) s P ∧ f ∈ P := by
  obtain ⟨j,hj,P,hP,hf⟩ := h
  induction hj with
  | refl => exact ⟨P,hP,hf⟩
  | step _ ih =>
    obtain ⟨U,hU,hu⟩ := ih
    exact ⟨_,hU.gate (zero_mem _) (zero_mem _),mem_sup_left hu⟩

theorem mc_mono (h : MCle f j) (hs : j ≤ s) : MCle f s := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk.trans hs,h⟩

theorem linear_one (h : MCle f 1) : waist_quad f = 0 := by
  obtain ⟨P,hp,hf⟩ := budget h
  exact Nat.eq_zero_of_le_zero (waist_le .start (global_flat (hp.degree unitA hf)))

theorem linear_two (h : MCle f 2) : waist_quad f ≤ 1 := by
  obtain ⟨P,hp,hf⟩ := budget h
  cases hp with | gate hp hc hd =>
    cases hp with | gate hp ha hb =>
      cases hp
      obtain ⟨V,hV,_,hS⟩ := first_gate .start le_sup_left ha hb
      exact waist_le hV (finish_gate hS hc hd hf)

theorem linear_three (h : MCle f 3) : waist_quad f ≤ 2 := by
  obtain ⟨P,hp,hf⟩ := budget h
  cases hp with | gate hp he hf' =>
    cases hp with | gate hp hc hd =>
      cases hp with | gate hp ha hb =>
        cases hp
        obtain ⟨V,hV,hB,hS⟩ := first_gate .start le_sup_left ha hb
        obtain ⟨W,hW,_,hT⟩ := second_gate hV hB unitA hS hc hd
        exact waist_le hW (finish_gate hT he hf' hf)

theorem linear_tail (h : MCle f (s+4)) : waist_quad f ≤ 2*s+3 := by
  obtain ⟨P,hp,hf⟩ := budget h
  cases hp with | gate hp hu hv =>
    cases hp with | gate hp he hf' =>
      have ho := unitA.trans hp.le
      cases hp with | gate hp hc hd =>
        cases hp with | gate hp ha hb =>
          obtain ⟨V,hV,hB⟩ := freeze_prefix hp
          obtain ⟨W,hW,hC,hS⟩ := first_gate hV hB ha hb
          obtain ⟨U,hU,hD,hT⟩ := second_gate hW hC (unitA.trans hp.le) hS hc hd
          obtain ⟨T,hT,hL⟩ := last_pair hU hD ho hT he hf' hu hv
          exact waist_le hT (hL hf)

theorem linear_large (hs : 4 ≤ s) (h : MCle f s) : waist_quad f ≤ 2*s-5 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact (linear_tail h).trans (by omega)

theorem linear_small (hs : 2 ≤ s) (ht : s ≤ 4) (h : MCle f s) :
    waist_quad f ≤ s-1 := by
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl|rfl|rfl
  · exact linear_two h
  · exact linear_three h
  · exact linear_large (by decide) h

def Single (P : Bank n) (f : Signal n) :=
  ∃ u ∈ P, ∃ v ∈ P, ∃ l ∈ P, f = u*v + l

theorem single_aff (ha : a ∈ P) : Single P a :=
  ⟨0,zero_mem _,0,zero_mem _,a,ha,by simp⟩
theorem single_prod (ha : a ∈ P) (hb : b ∈ P) : Single P (a*b) :=
  ⟨a,ha,b,hb,0,zero_mem _,by simp⟩
theorem single_flat (h : Single P f) (hp : P ≤ flat V (A n)) : f ∈ flat V (Q n) := by
  obtain ⟨u,hu,v,hv,l,hl,rfl⟩ := h
  exact add_mem (flat_prod (hp hu) (hp hv)) (raise_flat aq (hp hl))

/-- The only remaining product after taking out a free quadratic term. -/
private theorem sr_residual (ho : 1 ≤ P) (hp : P ≤ flat V (A n)) (hg : Single P g)
    (ha : a ∈ plus P g) (hb : b ∈ plus P g) (hr : r ∈ plus P g) (hw : w ∈ P) :
    ∃ q, Single P q ∧ (r+a*b)*w ∈ flat (plus V q) (Q n) := by
  have hg' : plus P g ≤ flat V (Q n) :=
    plus_le (hp.trans (raise_flat aq)) (single_flat hg hp)
  obtain ⟨d,hd,e,he,eq⟩ := normalize_gate ho ha hb
  rw [eq]
  rcases cases_plus hd with hd|⟨u,hu,rfl⟩
  · refine ⟨_,single_aff hw,?_⟩
    rw [mul_comm]
    exact flat_scale (frozen (new_mem _ _)) (refine_flat le_sup_left
      (add_mem (hg' hr) (flat_prod (hp hd) (hp he))))
  have reduce (t l : Signal n) (ht : t ∈ P) (hl : l ∈ P)
      (h : r+(u+g)*e = l+(u+g)*t) :
      ∃ q, Single P q ∧ (r+(u+g)*e)*w ∈ flat (plus V q) (Q n) := by
    refine ⟨_,single_prod ht hw,?_⟩
    rw [h,add_mul,mul_assoc,mul_comm (u+g)]
    exact add_mem (refine_flat le_sup_left (flat_prod (hp hl) (hp hw)))
      (flat_scale (frozen (new_mem _ _)) (refine_flat le_sup_left (hg' (add_mem
        (mem_sup_left hu) (new_mem _ _)))))
  rcases cases_plus hr with hr|⟨l,hl,rfl⟩
  · exact reduce _ _ he hr rfl
  apply reduce _ _ (add_mem (one_le.mp ho) he) (add_mem hl hu)
  simp [mul_add,← add_assoc]; simp [add_assoc]

theorem sr_last (ho : 1 ≤ P) (hp : P ≤ flat V (A n)) (hg : Single P g)
    (ha : a ∈ plus P g) (hb : b ∈ plus P g)
    (hr : r ∈ plus (plus P g) (a*b)) (hw : w ∈ plus (plus P g) (a*b))
    (hf : f ∈ plus (plus (plus P g) (a*b)) (r*w)) :
    ∃ q, Single P q ∧ f ∈ flat (plus V q) (Q n) := by
  have easy (q : Signal n) (hq : Single P q) (h : g ∈ flat (plus V q) (A n))
      (e : f ∈ plus (plus P g) (a*b) ∨ ∃ s ∈ plus P g, ∃ t ∈ plus (plus P g) (a*b),
        s ∈ flat (plus V q) 1 ∧ f ∈ plus (plus (plus P g) (a*b)) (t*s)) :
      ∃ q, Single P q ∧ f ∈ flat (plus V q) (Q n) := by
    have hT := finish_gate (plus_le (hp.trans (refine_flat le_sup_left)) h) ha hb
    refine ⟨q,hq,?_⟩
    rcases e with he|⟨s,_,t,ht,hs,he⟩
    · exact hT he
    exact plus_le hT (by rw [mul_comm]; exact flat_scale hs (hT ht)) he
  rcases cases_plus hf with hf|⟨z,hz,rfl⟩
  · exact easy _ hg (raise_flat unitA (frozen (new_mem _ _))) (.inl hf)
  obtain ⟨t,ht,s,hs,e⟩ := normalize_gate (ho.trans le_sup_left) hr hw
  rcases cases_plus hs with hs'|⟨v,hv,ev⟩
  · have hQ : plus P g ≤ flat V (Q n) :=
      plus_le (hp.trans (raise_flat aq)) (single_flat hg hp)
    rw [e]
    rcases cases_plus ht with ht'|⟨l,hl,rfl⟩
    · refine ⟨_,hg,?_⟩
      have hT := plus_le (hp.trans (refine_flat (show V ≤ plus V g from le_sup_left)))
        (raise_flat unitA (frozen (new_mem V g)))
      exact add_mem (finish_gate hT ha hb hz) (flat_prod (hT ht') (hT hs))
    rcases cases_plus hz with hz'|⟨p,hp',rfl⟩
    · obtain ⟨q,hq,hres⟩ := sr_residual ho hp hg ha hb hl hs'
      exact ⟨q,hq,add_mem (refine_flat le_sup_left (hQ hz')) hres⟩
    obtain ⟨q,hq,hres⟩ := sr_residual ho hp hg ha hb hl (add_mem (one_le.mp ho) hs')
    have eq : p+a*b+(l+a*b)*s = (p+l)+(l+a*b)*(1+s) := by
      simp [mul_add,← add_assoc]; simp [add_assoc]
    rw [eq]
    exact ⟨q,hq,add_mem (refine_flat le_sup_left (hQ (add_mem hp' hl))) hres⟩
  · have hq : Single P s := by
      obtain ⟨u,hu,d,hd,l,hl,rfl⟩ := hg
      exact ⟨u,hu,d,hd,_,add_mem hv hl,by rw [ev,add_left_comm]⟩
    have hsg : g ∈ flat (plus V s) (A n) := by
      have hh := add_mem (refine_flat (show V ≤ plus V s from le_sup_left) (hp hv))
        (raise_flat unitA (frozen (new_mem V s)))
      rwa [show v+s = g by rw [ev,← add_assoc,double,zero_add]] at hh
    apply easy s hq hsg
    exact .inr ⟨s,hs,t,ht,frozen (new_mem _ _),by
      rw [e]; exact add_mem (mem_sup_left hz) (new_mem _ _)⟩

theorem sr_witness (h : MCle f 3) :
    ∃ q, SR q ∧ f ∈ flat (plus 1 q) (Q n) := by
  obtain ⟨P,hp,hf⟩ := budget h
  cases hp with | gate hp hr hw =>
    cases hp with | gate hp ha hb =>
      cases hp with | gate hp hu hv =>
        cases hp
        exact sr_last unitA global_flat (single_prod hu hv) ha hb hr hw hf

theorem sr_wall (h : MCle f 3) : waist_SR1 f ≤ 1 := by
  obtain ⟨q,hq,hf⟩ := sr_witness h
  exact waist_le (.step .start hq) hf

theorem sr_obstruction (h : 2 ≤ waist_SR1 f) (hc : MCle f s) : 4 ≤ s := by
  by_contra! hs
  exact (by decide : ¬ 2 ≤ 1) (h.trans (sr_wall (mc_mono hc (by omega))))

theorem tri_prefix (hp : Program (A n) j P) :
    ∃ V, Tests .tri j V ∧ P ≤ flat V (A n) := by
  induction hp with
  | start => exact ⟨_,.start,global_flat⟩
  | @gate j P a b _ ha hb ih =>
    obtain ⟨V,hV,hS⟩ := ih
    exact ⟨_,hV.step (flat_prod (hS ha) (hS hb)),
      plus_le (hS.trans (refine_flat le_sup_left)) (raise_flat unitA (frozen (new_mem _ _)))⟩

theorem triangular_wall (hs : 3 ≤ s) (h : MCle f s) : waist_tri f ≤ s-2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨P,hp,hf⟩ := budget h
  cases hp with | gate hp hr hw =>
    cases hp with | gate hp ha hb =>
      cases hp with | gate hp hu hv =>
        obtain ⟨V,hV,hS⟩ := tri_prefix hp
        obtain ⟨q,hq,eq⟩ := sr_last (unitA.trans hp.le) hS (single_prod hu hv) ha hb hr hw hf
        exact waist_le (hV.step (single_flat hq hS)) eq

end RhoFloor.Track80
