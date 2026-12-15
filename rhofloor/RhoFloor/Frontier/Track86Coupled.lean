module

public import RhoFloor.Frontier.Track86Gates

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

/-- Rows of the evaluation map restricted to the homogeneous fibre. -/
def column (L : Cube I → Cube K) (i : I) (x : {x // L x = L (fun _ => false)}) := x.val i

open scoped Classical in
def live (L : Cube I → Cube K) :=
  (univ.image (column L)).erase (fun _ => false)

theorem effective_size (L : Cube I → Cube K) : (live L).card ≤ Fintype.card I :=
  by classical exact (card_le_card (erase_subset _ _)).trans (card_image_le.trans_eq card_univ)

omit [Fintype I] [Fintype K] in
theorem equal_rows (L : Cube I → Cube K) (i j : I) :
    (column L i = (fun _ => false) ↔ ∀ x, L x = L (fun _ => false) → x i = false) ∧
    (column L i = column L j ↔ ∀ x, L x = L (fun _ => false) → x i = x j) := by
  constructor <;> constructor
  · exact fun h x hx => congrFun h ⟨x,hx⟩
  · exact fun h => funext fun x => h x x.property
  · exact fun h x hx => congrFun h ⟨x,hx⟩
  exact fun h => funext fun x => h x x.property

theorem kernel_projection (L : Cube I → Cube K) :
    ∃ w : I → Option ↥(live L), ∀ x, L x = L (fun _ => false) →
      ∃ z : Cube ↥(live L), ∀ i, (w i).elim false z = x i := by
  classical
  let w (i : I) : Option ↥(live L) :=
    if h : column L i = (fun _ => false) then none else
      some ⟨column L i,mem_erase.mpr ⟨h,mem_image_of_mem _ (mem_univ i)⟩⟩
  refine ⟨w,fun x hx => ⟨fun r => r.val ⟨x,hx⟩,fun i => ?_⟩⟩
  unfold w
  split
  · rename_i h
    exact ((equal_rows L i i).1.mp h x hx).symm
  rfl

omit [Fintype I] [Fintype K] [Fintype J] in
theorem pinned_rewire (w : I → Option K) {f : Cube I → Bool} (h : Pinned 2 f) :
    Pinned 2 (fun z : Cube K => f (fun i => (w i).elim false z)) := by
  obtain ⟨p,s,hs,hf⟩ := h
  let pull (a : Wire I) : Wire K := (a.1.bind w,a.2)
  refine ⟨pull p,s.map pull,by simp [hs],fun x => ?_⟩
  have he (a : Wire I) : literal a (fun i => (w i).elim false x) = literal (pull a) x := by
    rcases a with ⟨_|j,b⟩ <;> rfl
  simp only [hf,he,List.all_map,Function.comp_def]

theorem kernel_avoid (L : Cube I → Cube K) (G : Cube I → Cube J)
    (hg : ∀ i, Pinned 2 (fun x => G x i)) (hn : 9*((live L).card+1) ≤ 2*Fintype.card J) :
    ∃ y : Cube J, ∀ x, L x = L (fun _ => false) → G x ≠ y := by
  classical
  obtain ⟨w,hw⟩ := kernel_projection L
  obtain ⟨y,hy⟩ := pure03fc (fun z : Cube ↥(live L) => G fun i => (w i).elim false z)
    (fun i => pinned_rewire w (hg i)) (by rwa [Fintype.card_coe])
  refine ⟨y,fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := hw x hx
  simpa only [funext hz] using hy z

theorem coupled_avoid (L : Cube I → Cube K) (G : Cube I → Cube J)
    (hg : ∀ i, Pinned 2 (fun x => G x i))
    (hn : 11*Fintype.card I+9 ≤ 2*(Fintype.card K+Fintype.card J)) :
    Avoid (fun x => (L x,G x)) := by
  classical
  by_cases h : Function.Surjective L
  · have ht : Fintype.card K ≤ Fintype.card I := by
      have he := Fintype.card_le_of_surjective _ h
      simp only [Cube,Fintype.card_fun,Fintype.card_bool] at he
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
    obtain ⟨y,hy⟩ := kernel_avoid L G hg (by have := effective_size L; omega)
    exact ⟨(L (fun _ => false),y),fun x hx => hy x (congrArg Prod.fst hx) (congrArg Prod.snd hx)⟩
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨y,hy⟩ := h
  exact ⟨(y,fun _ => false),fun x hx => hy x (congrArg Prod.fst hx)⟩
