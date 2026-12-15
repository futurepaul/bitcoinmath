module

public import RhoFloor.Frontier.Track74Dickson

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

/-- A gate exposes its product as one new input to the continuation.
The tail has one unrestricted layer of terminal products. -/
inductive Helpers : {V : Type} → [AddCommGroup V] → ℕ → (V → F) → Prop
  | done {V : Type} [AddCommGroup V] {q : V → F} (h : Layer V 1 q) : Helpers 0 q
  | gate {V : Type} [AddCommGroup V] {a b : V → F} {h : ℕ} {f : V × F → F}
      (ha : Deg 1 a) (hb : Deg 1 b) (next : Helpers h f) :
      Helpers (h+1) (fun x => f (x, a x * b x))

variable {U V : Type} [AddCommGroup U] [AddCommGroup V] {n h : ℕ}

def Aff (t : U → V) := ∀ u, ∃ v, ∀ x, t (x+u) = t x + v

theorem Deg.comp {d} {f : V → F} {t : U → V} (hf : Deg d f) (ht : Aff t) :
    Deg d (fun x => f (t x)) := by
  induction d generalizing f with
  | zero => exact fun _ _ => hf _ _
  | succ d ih =>
    intro u
    obtain ⟨v,hv⟩ := ht u
    convert ih (hf v) using 1
    funext x; simp only [diff, hv]

theorem Aff.extend {t : U → V} {g : U → F} (ht : Aff t) (hg : Deg 1 g) :
    Aff fun x => (t x, g x) := by
  intro u
  obtain ⟨v,hv⟩ := ht u
  refine ⟨(v,diff g u 0), fun x => Prod.ext (hv x) ?_⟩
  change g (x+u) = g x + diff g u 0
  rw [← hg u x 0, add_comm (g x), diff, cancel]

/-- A verified evaluation tree. A leaf records the actual signed Dickson
answer. Internal nodes only partition by affine equations. -/
inductive Solve : Finset (Cube n) → (Cube n → F) → ℕ → ℝ → Prop
  | leaf {s : Finset (Cube n)} {f q : Cube n → F} {m : ℕ} {c : ℝ}
      (hs : Flat s) (hq : Deg 2 q) (agree : ∀ x ∈ s, f x = q x) (hn : Normal q s m c) :
      Solve s f 1 ((s.card - s.card * c / 2^m) / 2)
  | fork {s : Finset (Cube n)} {f l : Cube n → F} {i j : ℕ} {r t : ℝ}
      (hl : Deg 1 l) (left : Solve (cut s l 0) f i r) (right : Solve (cut s l 1) f j t) :
      Solve s f (i+j) (r+t)

theorem Solve.correct {s : Finset (Cube n)} {f : Cube n → F} {k : ℕ} {r : ℝ}
    (h : Solve s f k r) : r = sat s f := by
  induction h with
  | @leaf s f q m c _ _ ha hn =>
    rw [exact_sat, ← hn.formula.2.2, mul_div_cancel_right₀ _ (by positivity)]
    unfold bias
    congr 2
    exact sum_congr rfl fun x hx => congrArg sign (ha x hx).symm
  | @fork s f l i j r t _ _ _ a b =>
    rw [a,b, ← Nat.cast_add]
    have hp := cut_partition (cut s f 1) l
    have e (b : F) : cut (cut s l b) f 1 = cut (cut s f 1) l b := by
      ext; simp [and_right_comm]
    unfold sat
    rw [e,e, ← card_union_of_disjoint hp.1,hp.2]

private theorem branch {p : V → F} (hp : Helpers h p) (f : Cube n → F)
    (s : Finset (Cube n)) (hs : Flat s) (hne : s.Nonempty) (t : Cube n → V)
    (ht : Aff t) (ha : ∀ x ∈ s, f x = p (t x)) :
    ∃ k r, Solve s f k r ∧ k ≤ 2^h ∧ k ≤ s.card := by
  induction hp generalizing s with
  | done hq =>
    have h2 : Deg 2 _ := hq.degree.comp ht
    obtain ⟨_,_,hn⟩ := normal_exists hs h2
    exact ⟨_,_,.leaf hs h2 ha hn,le_rfl,card_pos.mpr hne⟩
  | @gate V _ a b h g hl hr _ ih =>
    let l := fun x => a (t x)
    have hd : Deg 1 l := hl.comp ht
    have descend (c : F) (w : Finset (Cube n)) (hw : Flat w) (hn : w.Nonempty)
        (he : ∀ x ∈ w, x ∈ s ∧ l x = c) :
        ∃ k r, Solve w f k r ∧ k ≤ 2^h ∧ k ≤ w.card := by
      have hb : Deg 1 (fun x => c * b (t x)) := (Deg.const c 0).mul (hr.comp ht)
      apply ih w hw hn _ (ht.extend hb)
      intro x hx
      obtain ⟨hxs,hc⟩ := he x hx
      rw [ha x hxs]
      change a (t x) = c at hc
      simp only [hc]
    by_cases he : ∃ c, ∀ x ∈ s, l x = c
    · obtain ⟨c,hc⟩ := he
      obtain ⟨k,r,hk,hb,hw⟩ := descend c s hs hne fun x hx => ⟨hx,hc x hx⟩
      exact ⟨k,r,hk,hb.trans (by rw [pow_succ]; omega),hw⟩
    have hn (c : F) : (cut s l c).Nonempty := by
      have h0 : ∃ x ∈ s, l x = c := by
        by_contra! hh
        exact he ⟨1+c, fun x hx => (show ∀ i j : F, i ≠ j → i = 1+j by decide) _ _ (hh x hx)⟩
      simpa [cut, Finset.filter_nonempty_iff] using h0
    have sub (c : F) := descend c _ (hs.cut hd c) (hn c) fun _ hx => (mem_cut ..).mp hx
    obtain ⟨i,r,hi,bi,ci⟩ := sub 0
    obtain ⟨j,u,hj,bj,cj⟩ := sub 1
    refine ⟨_,_,.fork hd hi hj,by rw [pow_succ]; omega,?_⟩
    have hp := cut_partition s l
    exact (Nat.add_le_add ci cj).trans_eq ((card_union_of_disjoint hp.1).symm.trans
      (congrArg Finset.card hp.2))

theorem helper_sat {p : Cube n → F} (hp : Helpers h p) :
    ∃ k, Solve univ p k (sat univ p) ∧ k ≤ 2^(min h n) := by
  obtain ⟨k,r,hk,hb,hs⟩ := branch hp p univ (by intro _ _ _ _ _ _; simp)
    univ_nonempty id (fun u => ⟨u,fun _ => rfl⟩) (fun _ _ => rfl)
  rw [hk.correct] at hk
  rw [card_univ,cube_size] at hs
  exact ⟨k,hk,by rcases le_total h n with h|h <;> simp [h, hb, hs]⟩

end RhoFloor.Track74
