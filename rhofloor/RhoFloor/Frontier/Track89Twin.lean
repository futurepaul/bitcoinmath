module

public import RhoFloor.Frontier.Track89Coloring

@[expose] public section
namespace RhoFloor.Track89
open Finset
noncomputable section
variable {A B : Type} (R : A → B → Prop) (P : Finset (A × B))

def noFour := ∀ a c b d, R a b → R c b → R a d → R c d → a = c ∨ b = d

def activeL (x : A) := ∃ y, (x,y) ∈ P
def activeR (y : B) := ∃ x, (x,y) ∈ P

def gray (x : A) (y : B) := R x y ∧ (x,y) ∉ P ∧ activeL P x ∧ activeR P y

def flagL (x a : A) := activeL P a ∧ (a = x ∨ ∃ b, gray R P a b ∧ gray R P x b)

def flagR (y : B) (a : A) := ∃ x, flagL R P x a ∧ gray R P x y

private theorem five_needed {a c e : A} {b d f : B}
    (h : noFour R) (pos : ∀ z ∈ P, R z.1 z.2) (hp : (a,f) ∈ P) (hf : R a f)
    (ha : gray R P a b) (hc : gray R P c b)
    (hd : gray R P c d) (he : gray R P e d) (hne : ¬flagL R P e a) : 5 ≤ P.card := by
  classical
  have hab := ha.1
  have hcb := hc.1
  have hcd := hd.1
  have hed := he.1
  have hbf : b ≠ f := by rintro rfl; exact ha.2.1 hp
  have hbd : b ≠ d := fun h' => hne ⟨⟨f,hp⟩,Or.inr ⟨b,ha,h' ▸ he⟩⟩
  have hce : c ≠ e := by rintro rfl; exact hne ⟨⟨f,hp⟩,Or.inr ⟨b,ha,hc⟩⟩
  have hae : a ≠ e := fun h' => hne ⟨⟨f,hp⟩,Or.inl h'⟩
  have hac : a ≠ c := by rintro rfl; exact hne ⟨⟨f,hp⟩,Or.inr ⟨d,hd,he⟩⟩
  have hdf : d ≠ f := by
    rintro rfl
    exact (h a c b d hab hcb hf hcd).elim hac hbd
  have heb : ¬ R e b := fun h' => (h c e b d hcb h' hcd hed).elim hce hbd
  obtain ⟨u,hu⟩ := ha.2.2.2
  obtain ⟨v,hv⟩ := hc.2.2.1
  obtain ⟨w,hw⟩ := hd.2.2.2
  obtain ⟨t,ht⟩ := he.2.2.1
  have h1 : u ≠ c := by rintro rfl; exact hc.2.1 hu
  have h2 : w ≠ c := by rintro rfl; exact hd.2.1 hw
  have h3 : w ≠ e := by rintro rfl; exact he.2.1 hw
  have h4 : t ≠ b := by
    intro eq
    subst t
    exact heb (pos _ ht)
  have sub : ({(a,f),(u,b),(c,v),(w,d),(e,t)} : Finset (A × B)) ⊆ P := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
  have ht' := card_le_card sub
  simpa [card_insert_of_notMem,hbf.symm,hdf.symm,hac,hae,h1,h2.symm,h3,h4.symm,hbd,hce] using ht'

theorem gray_flag (h : noFour R) (hp : ∀ e ∈ P, R e.1 e.2) (hs : P.card ≤ 4)
    (x y) (hx : gray R P x y) : flagL R P x = flagR R P y := by
  funext a
  apply propext
  refine ⟨fun hl => ⟨x,hl,hx⟩,?_⟩
  rintro ⟨c,⟨⟨f,hf⟩,rfl|⟨b,ha,hc⟩⟩,hd⟩
  · exact ⟨⟨f,hf⟩,Or.inr ⟨y,hd,hx⟩⟩
  by_contra hn
  have := five_needed R P h hp hf (hp _ hf) ha hc hd hx hn
  omega

theorem positive_flag (h : noFour R) (x y) (hp : (x,y) ∈ P) (hr : R x y) :
    flagL R P x ≠ flagR R P y := by
  intro eq
  have hl : flagL R P x x := ⟨⟨y,hp⟩,Or.inl rfl⟩
  rw [eq] at hl
  obtain ⟨c,⟨_,hc⟩,hd⟩ := hl
  have hn : x ≠ c := by rintro rfl; exact hd.2.1 hp
  obtain ⟨b,hb,he⟩ := hc.resolve_left hn
  have hm : b ≠ y := by rintro rfl; exact hb.2.1 hp
  exact (h x c b y hb.1 he.1 hr hd.1).elim hn hm

abbrev TwinColor := Bit × Bit

def encodeL (i : Fin 3) : TwinColor :=
  if i = 0 then (1,0) else if i = 1 then (0,1) else (1,1)

def encodeR (i : Fin 3) := (encodeL i).swap

def dotTwo (x y : TwinColor) := x.1*y.1 + x.2*y.2

theorem color_dot : ∀ i j, dotTwo (encodeL i) (encodeR j) = if i = j then 0 else 1 := by
  decide +kernel

def twinHit : Prop := ∃ (u : A → TwinColor) (v : B → TwinColor),
  ∀ a b, R a b → (dotTwo (u a) (v b) = 1 ↔ (a,b) ∈ P)

theorem twin_four (h : noFour R) (hp : ∀ e ∈ P, R e.1 e.2) (hs : P.card ≤ 4) :
    twinHit R P := by
  classical
  let E := P.image (fun e => (flagL R P e.1,flagR R P e.2))
  obtain ⟨f,hf⟩ := three_color E (card_image_le.trans hs) (by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact positive_flag R P h _ _ he (hp _ he))
  refine ⟨fun x => if activeL P x then encodeL (f (flagL R P x)) else 0,
    fun y => if activeR P y then encodeR (f (flagR R P y)) else 0,fun a b hr => ?_⟩
  by_cases he : (a,b) ∈ P
  · have hn : f (flagL R P a) ≠ f (flagR R P b) := hf _ (mem_image_of_mem _ he)
    dsimp only
    rw [ite_eq_left (show activeL P a from ⟨b,he⟩),ite_eq_left (show activeR P b from ⟨a,he⟩)]
    simp [color_dot,hn,he]
  by_cases hl : activeL P a
  · by_cases hv : activeR P b
    · simp [he,hl,hv,color_dot,gray_flag R P h hp hs a b ⟨hr,he,hl,hv⟩]
    simp [he,hv,dotTwo]
  simp [he,hl,dotTwo]
