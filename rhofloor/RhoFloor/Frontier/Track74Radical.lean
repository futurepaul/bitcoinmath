module

public import RhoFloor.Frontier.Track74Dickson

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open Classical
variable {n : ℕ} {V : Finset (Cube n)} {q l : Cube n → F} {u v r : Cube n}

/-- The polar kernel on a slice consists of the directions with constant
first difference on the slice. -/
def radical (V : Finset (Cube n)) (q : Cube n → F) :=
  univ.filter fun r => Stable V r ∧ ∀ x ∈ V, ∀ y ∈ V, diff q r x = diff q r y

theorem radical_iff : r ∈ radical V q ↔
    Stable V r ∧ ∀ x ∈ V, ∀ y ∈ V, diff q r x = diff q r y := by simp [radical]

theorem polar_symm (q : Cube n → F) (r u x : Cube n) :
    diff (diff q r) u x = diff (diff q u) r x := by
  simp only [diff, add_right_comm x u r]
  exact add_add_add_comm _ _ _ _

theorem stable_up (hs : Stable V u) (ht : ∀ z, diff l u z = 1)
    (hr : Stable (cut V l 0) r) : Stable V r := by
  intro x hx
  rcases bit (l x) with h|h
  · exact ((mem_cut ..).mp (hr x ((mem_cut ..).mpr ⟨hx,h⟩))).1
  have hy : x+u ∈ cut V l 0 := by simp [hs x hx,toggle_eq ht,h]
  have he := hs _ ((mem_cut ..).mp (hr _ hy)).1
  rwa [add_right_comm x u r,undo] at he

theorem constant_up (hs : Stable V u) (ht : ∀ z, diff l u z = 1)
    {f : Cube n → F} (hu : ∀ x, diff f u x = 0)
    (h : ∀ x ∈ cut V l 0, ∀ y ∈ cut V l 0, f x = f y) :
    ∀ x ∈ V, ∀ y ∈ V, f x = f y := by
  have rep (x) (hx : x ∈ V) : ∃ a ∈ cut V l 0, f a = f x := by
    rcases bit (l x) with h|h
    · exact ⟨x,by simp [hx,h],rfl⟩
    exact ⟨x+u,by simp [hs x hx,toggle_eq ht,h],
      add_right_cancel ((hu x).trans (twice (f x)).symm)⟩
  intro x hx y hy
  obtain ⟨a,ha,he⟩ := rep x hx
  obtain ⟨b,hb,hf⟩ := rep y hy
  exact he.symm.trans ((h a ha b hb).trans hf)

theorem Pivot.radical_eq (p : Pivot V q u v) (hq : Deg 2 q) (hn : V.Nonempty) :
    radical V q = radical (residual V q u v) q := by
  have hne : (residual V q u v).Nonempty := by
    have := card_pos.mpr hn
    have := p.size
    rw [← card_pos]; omega
  ext r; rw [radical_iff,radical_iff]
  constructor
  · rintro ⟨hs,h⟩
    have inv (a) (ha : Stable V a) (x) (hx : x ∈ V) : diff q a (x+r) = diff q a x := by
      apply add_right_cancel (b := diff q a x)
      change diff (diff q a) r x = _
      rw [polar_symm,diff,h _ (ha _ hx) x hx,twice,twice]
    constructor
    · intro x hx
      simp only [residual,mem_cut] at *
      exact ⟨⟨hs _ hx.1.1,(inv u p.left x hx.1.1).trans hx.1.2⟩,
        (inv v p.right x hx.1.1).trans hx.2⟩
    · intro x hx y hy
      simp only [residual,mem_cut] at hx hy
      exact h _ hx.1.1 _ hy.1.1
  · rintro ⟨hs,h⟩
    refine ⟨stable_up p.right p.cross (stable_up p.stable p.reverse hs),?_⟩
    obtain ⟨z,hz⟩ := hne
    have hr := hs z hz
    simp only [residual,mem_cut] at hz hr
    have e (a) (ha : diff q a z = 0) (hb : diff q a (z+r) = 0) (x) :
        diff (diff q r) a x = 0 := by
      rw [hq r a x z,polar_symm,diff,ha,hb,add_zero]
    exact constant_up p.right p.cross (e v hz.2 hr.2)
      (constant_up p.stable p.reverse (e u hz.1.2 hr.1.2) h)

theorem radical_full (hV : Flat V) (hn : V.Nonempty)
    (h : ∀ r, Stable V r → r ∈ radical V q) : (radical V q).card = V.card := by
  obtain ⟨x,hx⟩ := hn
  exact card_bij' (fun r _ => x+r) (fun y _ => x+y)
    (fun _ hr => (radical_iff.mp hr).1 _ hx) (fun _ hy => h _ (hV.direction hx hy))
    (fun r _ => by rw [add_comm x (x+r),add_comm x r,undo])
    (fun y _ => by rw [add_comm x (x+y),add_comm x y,undo])

/-- The polar index is 2^(2m). Zero bias occurs exactly when the
restriction varies on a coset of the radical. -/
theorem Normal.rank {m : ℕ} {c : ℝ} (h : Normal q V m c)
    (hV : Flat V) (hn : V.Nonempty) (hq : Deg 2 q) :
    V.card = 2^(2*m) * (radical V q).card ∧
    (c = 0 ↔ ∃ r ∈ radical V q, ∃ x ∈ V, diff q r x = 1) := by
  have rev {s : Finset (Cube n)} {k : ℕ} {b : ℝ} (hs : Normal q s k b) (hne : s.Nonempty)
      (he : ∃ r ∈ radical s q, ∃ x ∈ s, diff q r x = 1) : b = 0 := by
    obtain ⟨r,hr,x,hx,hf⟩ := he
    obtain ⟨st,hc⟩ := radical_iff.mp hr
    have h0 := balanced st (fun y hy => (hc y hy x hx).trans hf)
    have h1 := hs.formula.2.2
    rw [h0,zero_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by exact_mod_cast (card_pos.mpr hne).ne')
  refine ⟨?_,fun hc => ?_,rev h hn⟩
  · induction h with
    | stop h =>
      simp only [mul_zero,pow_zero,one_mul]
      symm; apply radical_full hV hn
      intro r hr
      exact radical_iff.mpr ⟨hr,fun x hx y hy => by
        rw [diff,diff,h x hx,h y hy,h _ (hr x hx),h _ (hr y hy)]⟩
    | flip _ _ endSlice =>
      simp only [mul_zero,pow_zero,one_mul]
      symm; apply radical_full hV hn
      intro r hr
      refine radical_iff.mpr ⟨hr,?_⟩
      intro x hx y hy
      by_contra he
      exact endSlice ⟨_,_,hr,hV.direction hx hy,toggle_of_ne (hq r) he⟩
    | @pair s u v m c p _ ih =>
      have hne : (residual s q u v).Nonempty := by
        have := card_pos.mpr hn; have := p.size; rw [← card_pos]; omega
      rw [p.size,p.radical_eq hq hn,ih ((hV.cut (hq u) 0).cut (hq v) 0) hne, Nat.mul_add,
        pow_add]; ring
  · induction h with
    | stop _ => simp [sign] at hc; split at hc <;> norm_num at hc
    | @flip s u hs hh _ =>
      obtain ⟨x,hx⟩ := hn
      exact ⟨u,radical_iff.mpr ⟨hs,fun a ha b hb => (hh a ha).trans (hh b hb).symm⟩,x,hx,hh x hx⟩
    | @pair s u v m c p _ ih =>
      have hne : (residual s q u v).Nonempty := by
        have := card_pos.mpr hn; have := p.size; rw [← card_pos]; omega
      obtain ⟨r,hr,x,hx,he⟩ := ih ((hV.cut (hq u) 0).cut (hq v) 0) hne hc
      simp only [residual,mem_cut] at hx
      exact ⟨r,by rw [p.radical_eq hq hn]; exact hr,x,hx.1.1,he⟩

end RhoFloor.Track74
