module

public import RhoFloor.Frontier.Track79Degree

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

def edge (i j : J) (p : Form J 2) := entry p ![i,j]
def cross (u v : Word (Fin 2)) := u 0 * v 1 + u 1 * v 0

theorem edge_minor (i j : J) (A : Frame J 2) : edge i j (plucker A) = cross (A i) (A j) := by
  rw [edge,minor,Matrix.det_fin_two,bit_sub]
  rfl

theorem edge_linear (i j : J) : edge i j ∈ RM (Form J 2) 1 := by
  unfold edge entry
  split <;> intro y x <;> simp [cube]

theorem cross_square : ∀ u v, ∑ x, cross u x * cross x v = cross u v := by decide +kernel

def path : List J → J → J → List (BoolFn (Form J 2))
  | [], a, b => [edge a b]
  | i::l, a, b => edge a i :: path l i b

def walk (l : List J) (a b : J) (p : Form J 2) := ((path l a b).map (· p)).prod

theorem path_size (l : List J) (a b : J) :
    (path l a b).length = l.length+1 ∧ ∀ f ∈ path l a b, f ∈ RM (Form J 2) 1 := by
  induction l generalizing a with
  | nil => simp [path,edge_linear]
  | cons i l ih =>
    simp only [path,List.length_cons,(ih i).1,true_and,List.forall_mem_cons]
    exact ⟨edge_linear _ _,(ih i).2⟩

theorem walk_cons (i : J) (l : List J) (a b : J) (A : Frame J 2) :
    walk (i::l) a b (plucker A) = cross (A a) (A i) * walk l i b (plucker A) := by
  simp [path,walk,edge_minor]

theorem irrelevant {i b a : J} {l : List J} (hi : i ∉ l) (ha : a ≠ i) (hb : b ≠ i)
    (A : Frame J 2) (x : Word (Fin 2)) :
    walk l a b (plucker (update A i x)) = walk l a b (plucker A) := by
  induction l generalizing a with
  | nil => simp [walk,path,edge_minor,ha,hb]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [walk_cons,walk_cons,ih hi.2 (Ne.symm hi.1),update_of_ne ha,update_of_ne (Ne.symm hi.1)]

theorem splice {i b a : J} {l : List J} (hi : i ∉ l) (ha : a ≠ i) (hb : b ≠ i)
    (A : Frame J 2) :
    ∑ x, walk (i::l) a b (plucker (update A i x)) = walk l a b (plucker A) := by
  cases l with
  | nil => simp [path,walk,edge_minor,ha,hb,cross_square]
  | cons j l =>
    simp only [List.mem_cons,not_or] at hi
    have hj := Ne.symm hi.1
    simp only [walk_cons,update_of_ne ha,update_of_ne hj,update_self,
      irrelevant hi.2 hj hb,← mul_assoc,← sum_mul,cross_square]

variable [Fintype J]

def layer (B : Frame J 2) (l : List J) : Finset (Frame J 2) :=
  univ.filter fun A => ∀ i, i ∉ l → A i = B i

theorem paths_sum (B : Frame J 2) (l : List J) (a b : J) (ha : a ∉ l) (hb : b ∉ l)
    (hl : l.Nodup) : ∑ A ∈ layer B l, walk l a b (plucker A) = cross (B a) (B b) := by
  induction l with
  | nil =>
    have he : layer B [] = {B} := by ext A; simp [layer,funext_iff]
    simp [he,walk,path,edge_minor]
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at ha hb
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have e : ∑ A ∈ layer B (i::l), walk (i::l) a b (plucker A) =
        ∑ C ∈ layer B l ×ˢ (univ : Finset (Word (Fin 2))),
          walk (i::l) a b (plucker (update C.1 i C.2)) := by
      symm
      apply sum_bij (fun C _ => update C.1 i C.2)
      · rintro ⟨A,x⟩ h
        simp only [layer,mem_product,mem_filter,mem_univ,true_and,and_true,
          List.mem_cons,not_or] at h ⊢
        rintro j ⟨hj,hjl⟩; rw [update_of_ne hj,h _ hjl]
      · rintro ⟨A,x⟩ h ⟨D,y⟩ g he
        simp only [layer,mem_product,mem_filter,mem_univ,true_and,and_true] at h g
        change update A i x = update D i y at he
        refine Prod.ext (funext fun j => ?_) (by simpa using congrFun he i)
        by_cases hj : j = i
        · subst j; exact (h i hi).trans (g i hi).symm
        · simpa [hj] using congrFun he j
      · intro A h
        simp only [layer,mem_filter,mem_univ,true_and,List.mem_cons,not_or] at h
        refine ⟨(update A i (B i),A i),?_,by simp⟩
        simp only [mem_product,layer,mem_filter,mem_univ,true_and,and_true]
        intro j hj
        by_cases hn : j = i
        · simp [hn]
        · rw [update_of_ne hn,h _ ⟨hn,hj⟩]
      · intros; rfl
    rw [e,sum_product]
    simp only [splice hi ha.1 hb.1]
    exact ih ha.2 hb.2 hl'

theorem cycle_odd (a b : J) (hab : a ≠ b) :
    ∃ L : List (BoolFn (Form J 2)), L.length = Fintype.card J ∧
      (∀ f ∈ L, f ∈ RM (Form J 2) 1) ∧
      ∑ p ∈ points J 2, (L.map (· p)).prod = 1 := by
  let B : Frame J 2 := standard ![a,b]
  let S := (univ.erase a).erase b
  have hb : b ∈ univ.erase a := by simp [Ne.symm hab]
  have ha : a ∉ S.toList := by simp [S]
  have hb' : b ∉ S.toList := by simp [S]
  refine ⟨edge a b :: path S.toList a b,?_,?_,?_⟩
  · rw [List.length_cons,(path_size _ _ _).1,length_toList]
    have h : S.card+1 = (univ.erase a).card := card_erase_add_one hb
    have h' := card_erase_add_one (mem_univ a)
    rw [card_univ] at h'
    omega
  · exact List.forall_mem_cons.mpr ⟨edge_linear _ _,(path_size _ _ _).2⟩
  have hl : univ.filter (fun A : Frame J 2 => select A ![a,b] = 1) = layer B S.toList := by
    ext A
    simp only [mem_filter,mem_univ,true_and,layer,mem_toList,S,mem_erase,not_and]
    have e : select B ![a,b] = 1 := standard_id (by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hab,Ne.symm hab])
    rw [← e]
    constructor
    · intro h i hi
      by_cases hx : i = b
      · subst i; exact congrArg (fun M => M 1) h
      · rw [show i = a from by by_contra hn; exact hi hx hn trivial]; exact congrArg (fun M => M 0) h
    · intro h
      ext i j; fin_cases i <;> simp [select,h a,h b]
  change ∑ p ∈ points J 2, entry p ![a,b] * walk S.toList a b p = 1
  have h (p : Form J 2) : entry p ![a,b] * walk S.toList a b p =
      if entry p ![a,b] = 1 then walk S.toList a b p else 0 := by
    rcases bit_cases (entry p ![a,b]) with h|h <;> simp [h]
  simp only [h]
  rw [← sum_filter,chart_sum,hl,paths_sum B _ a b ha hb' (nodup_toList _)]
  simp [cross,B,standard,hab,Ne.symm hab]

theorem gr2_degree (hn : 3 ≤ Fintype.card J) :
    anfDegree (points J 2) = (Fintype.card J).choose 2 - Fintype.card J := by
  refine le_antisymm (grassmannian_upper (by decide) hn) ?_
  by_contra! h
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne J
  obtain ⟨l,hl,ha,he⟩ := cycle_odd a b hab
  have hh := vanish_affine (anf_vanish (S := points J 2)) l ha []
    (by rw [hl,Fintype.card_finset_len]; simp; omega)
  simp [mprod,he] at hh

end Grass

end
end RhoFloor.Track79
