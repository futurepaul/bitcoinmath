module
public import RhoFloor.Frontier.Track104Isolation

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {I A N : Type}

theorem linear_onto {V W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]
    (f : V →ₗ[Bit] W) (h : ∀ L : Dual Bit W, ∀ y, ∃ x, L (f x) = L y) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  by_contra ne
  obtain ⟨L,hL,e⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
  apply hL
  ext y
  obtain ⟨x,hx⟩ := h L y
  exact hx.symm.trans (e (LinearMap.mem_range_self _ x))

-- Vertices are optional, with none grounded. Connectivity is the
-- existence of a path parity in the span of affine outputs.
def vertex (x : I → Bit) (v : Option I) := v.elim 0 x

def linked (F : (I → Bit) →ₗ[Bit] (A → Bit)) (u v : Option I) :=
  ∃ L : Dual Bit (A → Bit), ∀ x, L (F x) = vertex x u - vertex x v

variable (F : (I → Bit) →ₗ[Bit] (A → Bit))

theorem chain {u v w : Option I} (a : linked F u v) (b : linked F v w) : linked F u w := by
  obtain ⟨L,h⟩ := a
  obtain ⟨M,k⟩ := b
  exact ⟨L+M,fun x => by rw [LinearMap.add_apply,h,k]; abel⟩

theorem reverse_link {u v : Option I} (a : linked F u v) : linked F v u := by
  obtain ⟨L,h⟩ := a
  exact ⟨-L,fun x => by simp [h]⟩

theorem separated_vertices {u v : Option I} (h : ∀ x, vertex x u - vertex x v = 0) :
    u = v := by
  cases u <;> cases v
  · rfl
  · exact False.elim (by simpa [vertex] using h (fun _ => 1))
  · exact False.elim (by simpa [vertex] using h (fun _ => 1))
  rename_i a b
  by_contra ne
  have e : a ≠ b := fun t => ne (congrArg some t)
  simpa [vertex,Pi.single_apply,e.symm] using h (Pi.single a 1)

abbrev Output (A N : Type) := (A → Bit) × (N → Bit)
abbrev Three := Bit × Bit × Bit

def Prescribes {V Y : Type} [AddCommGroup Y] [Module Bit Y] (G : V → Y) :=
  ∀ (M : Y →ₗ[Bit] Three) (y : Y), ∃ x, M (G x) = M y

variable (G : (I → Bit) → (N → Bit)) (u : N → Bool → I) (req : N → Bool → Bit)
  (rare : N → Bit)

def events (G : (I → Bit) → (N → Bit)) (u : N → Bool → I) (req : N → Bool → Bit)
    (rare : N → Bit) := ∀ x j, G x j = rare j ↔ ∀ b, x (u j b) = req j b

theorem agreement (hit : Prescribes (fun x => (F x,G x))) (ev : events G u req rare)
    (j k : N) (b c : Bool) {v : Option I} (path : linked F (some (u j b)) v)
    (endpoint : v = none ∨ v = some (u k c)) :
    v = some (u j b) ∧ (v = some (u k c) → req j b = req k c) := by
  obtain ⟨L,h⟩ := path
  let M : Output A N →ₗ[Bit] Three :=
    (L.comp (LinearMap.fst ..)).prod (((LinearMap.proj j).comp (LinearMap.snd ..)).prod
      ((LinearMap.proj k).comp (LinearMap.snd ..)))
  have all (y : A → Bit) : L y = req j b - (if v = none then 0 else req k c) := by
    obtain ⟨x,hx⟩ := hit M (y,rare)
    change (L (F x),G x j,G x k) = (L y, rare j,rare k) at hx
    obtain ⟨e,p,q⟩ := Prod.mk.inj hx |>.imp_right Prod.mk.inj
    rw [← e,h]
    rcases endpoint with rfl|rfl <;> simp [vertex,(ev _ _).mp p b,(ev _ _).mp q c]
  have zero (y : A → Bit) : L y = 0 := (all y).trans ((all 0).symm.trans (map_zero L))
  refine ⟨(separated_vertices (fun x => (h x).symm.trans (zero _))).symm,?_⟩
  intro e
  have t := all 0
  rw [map_zero,e,ite_eq_right (by simp)] at t
  exact sub_eq_zero.mp t.symm

theorem private_leaf (hit : Prescribes (fun x => (F x,G x))) (ev : events G u req rare)
    (y : N → Bit) (j : N) (hj : y j ≠ rare j) :
    ∃ b, ¬∃ k c, y k = rare k ∧ u k c = u j b := by
  by_contra! bad
  obtain ⟨k,c,hk,ek⟩ := bad true
  obtain ⟨l,d,hl,el⟩ := bad false
  let P (i : N) : Output A N →ₗ[Bit] Bit := (LinearMap.proj i).comp (LinearMap.snd ..)
  obtain ⟨x,hx⟩ := hit ((P j).prod ((P k).prod (P l))) (0,y)
  change (G x j,G x k,G x l) = (y j,y k,y l) at hx
  simp only [Prod.mk.injEq] at hx
  apply hj
  rw [← hx.1,ev]
  have self (v : I) : linked F (some v) (some v) := ⟨0,by simp⟩
  intro b
  cases b
  · rw [← el,(ev x l).mp (hx.2.2.trans hl) d]
    exact (agreement F G u req rare hit ev j l false d (self _) (.inr (congrArg some el.symm))).2
      (congrArg some el.symm) |>.symm
  · rw [← ek,(ev x k).mp (hx.2.1.trans hk) c]
    exact (agreement F G u req rare hit ev j k true c (self _) (.inr (congrArg some ek.symm))).2
      (congrArg some ek.symm) |>.symm

theorem forest_forcing (edges : ∀ i, ∃ a b, ∀ x, F x i = vertex x a - vertex x b)
    (hit : Prescribes (fun x => (F x,G x))) (ev : events G u req rare) :
    Function.Surjective (fun x => (F x,G x)) := by
  rintro ⟨z,y⟩
  have onto : Function.Surjective F := by
    apply linear_onto
    intro L t
    obtain ⟨x,h⟩ := hit ((L.comp (LinearMap.fst ..)).prod 0) (t,0)
    exact ⟨x,congrArg Prod.fst h⟩
  obtain ⟨x,hx⟩ := onto z
  let used (v : I) := ∃ j b, y j = rare j ∧ u j b = v
  let val (j : N) (b : Bool) := req j b + (if used (u j b) then 0 else 1)
  let touched (a : Option I) := ∃ j b, linked F (some (u j b)) a
  have pick (a) : ∃ d : Bit, (∀ j b, linked F (some (u j b)) a → d = val j b - x (u j b)) ∧
      (¬ touched a → d = 0) := by
    by_cases t : touched a
    · obtain ⟨j,b,path⟩ := t
      refine ⟨val j b - x (u j b), ?_,fun h => (h ⟨j,b,path⟩).elim⟩
      intro k c q
      obtain ⟨e,r⟩ := agreement F G u req rare hit ev j k b c (chain F path (reverse_link F q)) (.inr rfl)
      simp only [val,r rfl, Option.some.inj e]
    · exact ⟨0,fun j b h => (t ⟨j,b,h⟩).elim,fun _ => rfl⟩
  choose d hd using pick
  have same (a b) (e : linked F a b) : d a = d b := by
    by_cases t : touched a
    · obtain ⟨j,i,h⟩ := t
      exact ((hd a).1 j i h).trans ((hd b).1 j i (chain F h e)).symm
    · exact ((hd a).2 t).trans ((hd b).2 (by
        rintro ⟨j,i,h⟩; exact t ⟨j,i,chain F h (reverse_link F e)⟩)).symm
  let w (i : I) := x i + d (some i)
  have coord (v : Option I) : vertex w v = vertex x v + d v := by
    cases v with
    | some => rfl
    | none =>
      have e : ¬touched none := by
        rintro ⟨j,b,h⟩
        have no := (agreement F G u req rare hit ev j j b b h (.inl rfl)).1
        cases no
      simp [vertex,(hd none).2 e]
  have forced (j b) : w (u j b) = val j b := by
    unfold w
    rw [(hd _).1 j b ⟨0,by simp⟩]; abel
  refine ⟨w,Prod.ext ?_ ?_⟩
  · change F w = z
    rw [← hx]
    funext i
    obtain ⟨a,b,e⟩ := edges i
    rw [e,e,coord,coord,same a b ⟨LinearMap.proj i,e⟩]; abel
  · change G w = y
    funext j
    by_cases h : y j = rare j
    · rw [h,ev]
      intro b
      have t : used (u j b) := ⟨j,b,h,rfl⟩
      simp [forced,val,t]
    obtain ⟨b,t⟩ := private_leaf F G u req rare hit ev y j h
    have ne : G w j ≠ rare j := fun e => by
      have l := (ev w j).mp e b
      simp [forced,val,show ¬used (u j b) from t] at l
    exact (show ∀ a b c : Bit, a ≠ c → b ≠ c → a = b by decide) _ _ _ ne h

theorem local_dichotomy (f : Bit → Bit → Bit) :
    (∃ a b c : Bit, ∀ x y, f x y = a*x + b*y + c) ∨
    (∃ r u v : Bit, ∀ x y, f x y = r ↔ x = u ∧ y = v) := by
  let T (a b c d x y : Bit) := if x = 0 then if y = 0 then a else b else if y = 0 then c else d
  have e : f = T (f 0 0) (f 0 1) (f 1 0) (f 1 1) := by
    funext x y
    have h : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;> simp [T]
  rw [e]
  exact (show ∀ a b c d : Bit, (∃ i j k : Bit, ∀ x y, T a b c d x y = i*x+j*y+k) ∨
    (∃ r u v : Bit, ∀ x y, T a b c d x y = r ↔ x = u ∧ y = v) by unfold T; decide) _ _ _ _

theorem no_local_cover [Fintype I] [Fintype A] [Fintype N]
    (edges : ∀ i, ∃ a b, ∀ x, F x i = vertex x a - vertex x b)
    (ev : events G u req rare) (stretch : Fintype.card I < Fintype.card A + Fintype.card N) :
    ¬Prescribes (fun x => (F x,G x)) := by
  intro hit
  have h := Fintype.card_le_of_surjective _ (forest_forcing F G u req rare edges hit ev)
  simp [Bit,ZMod.card,← pow_add] at h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) stretch).not_ge h

def pathMap (a b c d e : Bit) := (a+b,b+c,a*d,c*e)

theorem coordinate_triples (x y z w : Bit) :
    (∃ a b c d e i, pathMap a b c d e = (i,y,z,w)) ∧
    (∃ a b c d e i, pathMap a b c d e = (x,i,z,w)) ∧
    (∃ a b c d e i, pathMap a b c d e = (x,y,i,w)) ∧
    (∃ a b c d e i, pathMap a b c d e = (x,y,z,i)) := by
  refine ⟨⟨1,y-1,1,z,w,1+(y-1),?_⟩,⟨1,x-1,1,z,w,x-1+1,?_⟩,
    ⟨x-(y-1),y-1,1,0,w,0,?_⟩,⟨1,x-1,y-(x-1),z,0,0,?_⟩⟩ <;> simp [pathMap]

theorem linear_triple :
    (∀ x y z : Bit, ∃ a b c d : Bit, a+b = x ∧ c = y ∧ d = z) ∧
    (∀ a b c d e : Bit, let v := pathMap a b c d e; (v.1+v.2.1,v.2.2) ≠ ((1,1,1) : Three)) := by
  refine ⟨fun x y z => ⟨x,0,y,z,by simp⟩,?_⟩
  unfold pathMap
  decide

end RhoFloor.Track104
