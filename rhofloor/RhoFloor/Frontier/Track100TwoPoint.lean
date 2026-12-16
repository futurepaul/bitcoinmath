module

public import RhoFloor.Frontier.Track67Circuit
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

variable {m j u k : ℕ}

def closedFlat (F : Finset (Cube m)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x+y+z ∈ F

def affineOn (F : Finset (Cube m)) (f : Word (Cube m)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, f (x+y+z) = f x + f y + f z

def directional (k : ℕ) (f : Word (Cube m)) : Prop :=
  ∀ F : Finset (Cube m), closedFlat F → 2^k ≤ F.card →
    ∀ h : Cube m, h ≠ 0 → ∀ b : B, ∃ z ∈ F, f (z+h) + f z ≠ b

private theorem sum_aff {F : Finset (Cube m)} {f g : Word (Cube m)}
    (a : affineOn F f) (b : affineOn F g) : affineOn F (f+g) := by
  intro x hx y hy z hz
  simp only [Pi.add_apply,a x hx y hy z hz,b x hx y hy z hz]
  abel

private theorem input_aff {f : Word (Cube m)} (h : f ∈ aff (coords id)) :
    affineOn Finset.univ f := by
  obtain ⟨g,hg,t,ht,rfl⟩ := mem_sup.mp h
  apply sum_aff
  · rcases const_cases hg with rfl|rfl <;> intro x _ y _ z _ <;> simp
  clear h
  induction ht using span_induction with
  | mem v hv => obtain ⟨i,rfl⟩ := hv; intro _ _ _ _ _ _; rfl
  | zero => intro _ _ _ _ _ _; simp
  | add _ _ _ _ ha hb => exact sum_aff ha hb
  | smul a _ _ h => rcases bit a with rfl|rfl <;> simp [h]; intro _ _ _ _ _ _; simp

private theorem slice_size (F : Finset (Cube m)) (hf : closedFlat F)
    (x : Cube m) (hx : x ∈ F) (l : Word (Cube m)) (hl : affineOn F l) :
    F.card ≤ 2 * (F.filter (fun z => l z = l x)).card := by
  let G := F.filter (fun z => l z = l x)
  by_cases h : ∀ y ∈ F, l y = l x
  · rw [Finset.filter_true_of_mem h]; omega
  push Not at h
  obtain ⟨y,hy,ne⟩ := h
  have sub : F ⊆ G ∪ G.image (fun z => z+y+x) := by
    intro z hz
    by_cases e : l z = l x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,e⟩)
    have zy : l z = l y := by
      rcases bit (l x) with a|a <;> rcases bit (l y) with b|b <;>
        rcases bit (l z) with c|c <;> simp_all only [not_true_eq_false] <;> grind
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z+y+x,Finset.mem_filter.mpr
      ⟨hf _ hz _ hy _ hx,by rw [hl _ hz _ hy _ hx,zy,twice,zero_add]⟩,?_⟩)
    rw [add_right_comm (z+y),add_assoc z y y,double,add_zero,add_assoc,double,add_zero]
  have ub := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [two_mul]
  exact ub.trans (Nat.add_le_add_left Finset.card_image_le _)

/-- Fix an unchanged operand or their XOR. This gives a *single* slice
through both prescribed points, even if both operands change. -/
private theorem operand (a b a' b' : B) :
    ∃ i : Fin 3, (if i = 0 then a else if i = 1 then b else a+b) =
      (if i = 0 then a' else if i = 1 then b' else a'+b') := by
  revert a b a' b'; decide

private theorem fixed_product (i : Fin 3) (a b : Word (Cube m)) (F : Finset (Cube m))
    (ha : affineOn F a) (hb : affineOn F b) (c : B)
    (fix : ∀ z ∈ F, (if i = 0 then a z else if i = 1 then b z else a z + b z) = c) :
    affineOn F (a*b) := by
  intro x hx y hy z hz
  simp only [Pi.mul_apply,ha _ hx _ hy _ hz,hb _ hx _ hy _ hz]
  have alg (p q r s t u : B) (h : (if i = 0 then p else if i = 1 then q else p+q) = c)
      (j' : (if i = 0 then r else if i = 1 then s else r+s) = c)
      (k' : (if i = 0 then t else if i = 1 then u else t+u) = c) :
      (p+r+t)*(q+s+u) = p*q+r*s+t*u := by
    split_ifs at * <;> grind
  exact alg _ _ _ _ _ _ (fix _ hx) (fix _ hy) (fix _ hz)

theorem through_points {P : Space (Cube m)} (hist : Program (aff (coords id)) j P)
    (x y : Cube m) :
    ∃ F : Finset (Cube m), closedFlat F ∧ x ∈ F ∧ y ∈ F ∧ 2^m ≤ 2^j * F.card ∧
      ∀ f ∈ P, affineOn F f := by
  induction hist with
  | start =>
    exact ⟨Finset.univ,fun _ _ _ _ _ _ => Finset.mem_univ _,Finset.mem_univ _,
      Finset.mem_univ _,by simp [Cube,Word,B,ZMod.card],fun _ => input_aff⟩
  | @gate j P a b _ ha hb ih =>
    obtain ⟨F,hf,hx,hy,sz,af⟩ := ih
    obtain ⟨i,hi⟩ := operand (a x) (b x) (a y) (b y)
    let l := if i = 0 then a else if i = 1 then b else a+b
    have hl : affineOn F l := by
      unfold l; split_ifs
      · exact af _ ha
      · exact af _ hb
      · exact sum_aff (af _ ha) (af _ hb)
    have eq (z) : l z = if i = 0 then a z else if i = 1 then b z else a z + b z := by
      unfold l; split_ifs <;> rfl
    let G := F.filter (fun z => l z = l x)
    have inc (f) (h : f ∈ P) : affineOn G f := fun _ hp _ hq _ hr =>
      af _ h _ (Finset.mem_filter.mp hp).1 _ (Finset.mem_filter.mp hq).1 _ (Finset.mem_filter.mp hr).1
    refine ⟨G,?_,Finset.mem_filter.mpr ⟨hx,rfl⟩,Finset.mem_filter.mpr
      ⟨hy,by rw [eq,eq,hi]⟩,?_,?_⟩
    · intro p hp q hq r hr
      obtain ⟨pF,e⟩ := Finset.mem_filter.mp hp
      obtain ⟨qF,f⟩ := Finset.mem_filter.mp hq
      obtain ⟨rF,g⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hf _ pF _ qF _ rF,by rw [hl _ pF _ qF _ rF,e,f,g,twice,zero_add]⟩
    · rw [pow_succ,mul_assoc]
      exact sz.trans (Nat.mul_le_mul_left _ (slice_size F hf x hx l hl))
    · intro f h
      rcases cases_plus h with h|⟨g,hg,rfl⟩
      · exact inc _ h
      apply sum_aff (inc _ hg)
      apply fixed_product i _ _ _ (inc _ ha) (inc _ hb) (l x)
      exact fun z hz => (eq z).symm.trans (Finset.mem_filter.mp hz).2


theorem split_history {X : Type} {S W : Space X} (hist : Program S j W) (cut : ℕ) :
    ∃ P, Program S (min j cut) P ∧ Program P (j-cut) W := by
  induction hist with
  | start => rw [Nat.zero_sub]; exact ⟨_,.start,.start⟩
  | @gate j P a b h ha hb ih =>
    by_cases lo : j < cut
    · rw [min_eq_left (by omega),Nat.sub_eq_zero_of_le (by omega)]
      exact ⟨_,.gate h ha hb,.start⟩
    obtain ⟨Q,hq,tail⟩ := ih
    rw [min_eq_right (by omega)] at hq
    rw [min_eq_right (by omega),show j+1-cut=j-cut+1 by omega]
    exact ⟨Q,hq,.gate tail ha hb⟩

/-- Direct operand contributions are selected before either point is known. -/
theorem strip_suffix {X : Type} {P W : Space X} (hist : Program P u W) :
    ∃ U : Finset (Word X), U.card ≤ 2*u ∧ (∀ f ∈ U, f ∈ P) ∧
      ∀ f ∈ W, ∃ g ∈ P, ∀ x y, (∀ a ∈ U, a x = a y) → f x + f y = g x + g y := by
  classical
  induction hist with
  | start => exact ⟨∅,by simp,by simp,fun f hf => ⟨f,hf,by intros; rfl⟩⟩
  | @gate u W a b _ ha hb ih =>
    obtain ⟨U,sz,inc,prop⟩ := ih
    obtain ⟨p,hp,ep⟩ := prop _ ha
    obtain ⟨q,hq,eq'⟩ := prop _ hb
    refine ⟨insert p (insert q U),?_,?_,?_⟩
    · have := Finset.card_insert_le p (insert q U)
      have := Finset.card_insert_le q U
      omega
    · simp only [Finset.mem_insert]
      rintro f (rfl|rfl|hf)
      · exact hp
      · exact hq
      · exact inc _ hf
    · intro f hf
      rcases cases_plus hf with h|⟨w,hw,rfl⟩
      · obtain ⟨g,hg,e⟩ := prop f h
        exact ⟨g,hg,fun x y r => e x y fun l hl => r l (by simp [hl])⟩
      obtain ⟨g,hg,e⟩ := prop w hw
      refine ⟨g,hg,fun x y r => ?_⟩
      have r' : ∀ l ∈ U, l x = l y := fun l hl => r _ (by simp [hl])
      have ax : a x = a y := add_right_cancel (b := a y)
        (show a x + a y = a y + a y by rw [ep x y r',r p (by simp),twice,twice])
      have bx : b x = b y := add_right_cancel (b := b y)
        (show b x + b y = b y + b y by rw [eq' x y r',r q (by simp),twice,twice])
      simp only [Pi.add_apply,Pi.mul_apply,ax,bx]
      rw [add_add_add_comm,twice,add_zero,e x y r']

theorem two_point_bound (f : Word (Cube m)) (hard : directional k f) (hk : k ≤ m)
    (cost : Cheap (aff (coords id)) j f) : m-k + (m+1)/2 ≤ j := by
  classical
  by_contra! low
  obtain ⟨t,tj,W,hist,hf⟩ := cost
  obtain ⟨P,front,back⟩ := split_history hist (m-k)
  obtain ⟨U,sz,inc,prop⟩ := strip_suffix back
  let read (x : Cube m) (a : U) := a.val x
  have less : Fintype.card (U → B) < Fintype.card (Cube m) := by
    simp only [Cube,Word,B,Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_coe]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt read less
  obtain ⟨F,hF,hx,hy,large,af⟩ := through_points front x y
  have size : 2^k ≤ F.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(min t (m-k)))
    rw [← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
  have nz : x+y ≠ 0 := fun h => ne (add_right_cancel
    (show x+y = y+y by rw [h,double]))
  obtain ⟨g,hg,out⟩ := prop f hf
  obtain ⟨z,hz,bad⟩ := hard F hF size _ nz (g x + g y)
  apply bad
  rw [add_comm z, out (x+y+z) z, af g hg x hx y hy z hz,add_assoc,twice,add_zero]
  intro a ha
  have same : a x = a y := congrFun eq ⟨a,ha⟩
  rw [af _ (inc a ha) x hx y hy z hz,same,twice,zero_add]

/-- A nonconstant derivative in every direction on the whole two-cube. -/
theorem two_point_example :
    let f : Word (Cube 2) := fun x => x 0 * x 1
    directional 2 f ∧ Cheap (aff (coords id)) 1 f := by
  intro f
  constructor
  · intro F _ sz h hn b
    have all : F = Finset.univ := Finset.eq_univ_of_card F
      (le_antisymm (Finset.card_le_univ F) (by simpa [Cube,Word,B,ZMod.card] using sz))
    subst F
    simp only [Finset.mem_univ,true_and]
    revert b hn h
    decide
  · let a := coords (id : Cube 2 → Cube 2)
    exact ⟨1,le_rfl,_,.gate .start (aff_mem a 0) (aff_mem a 1),new_mem _ _⟩

end RhoFloor.Track100
