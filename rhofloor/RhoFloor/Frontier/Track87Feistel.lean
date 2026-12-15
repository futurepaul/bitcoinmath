module

public import RhoFloor.Frontier.Track87Inverse

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Submodule

variable {s : ℕ}

def chainMap (s : ℕ) (x : Cube (2*s+1)) (i : Fin (2*s+1)) :=
  if h : 2 ≤ i.val ∧ i.val % 2 = 0 then
    x i + x ⟨i.val-2,by omega⟩ * x ⟨i.val-1,by omega⟩
  else x i

theorem chain_injective (s : ℕ) : Function.Injective (chainMap s) := by
  intro x y e
  funext i
  suffices ∀ m, ∀ j : Fin (2*s+1), j.val = m → x j = y j from this _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hj
    have he := congrFun e j
    unfold chainMap at he
    split at he
    · rw [ih (j.val-2) (by omega) ⟨j.val-2,by omega⟩ rfl,ih (j.val-1) (by omega) ⟨j.val-1,by omega⟩ rfl] at he
      exact add_right_cancel he
    exact he

def FeistelChain (s : ℕ) : Equiv.Perm (Cube (2*s+1)) :=
  Equiv.ofBijective (chainMap s) (Finite.injective_iff_bijective.mp (chain_injective s))

theorem chain_cost (s : ℕ) : MC (FeistelChain s) ≤ s := by
  classical
  let a (i : Fin s) := coords (id : Cube (2*s+1) → Cube (2*s+1)) ⟨2*i.val, by omega⟩
  let b (i : Fin s) := coords (id : Cube (2*s+1) → Cube (2*s+1)) ⟨2*i.val+1, by omega⟩
  obtain ⟨P,p,hp⟩ := parallel a b (S := inputs _) (fun _ => aff_mem _ _) (fun _ => aff_mem _ _)
  rw [Fintype.card_fin] at p
  apply Nat.find_min' (cost_exists (FeistelChain s))
  refine ⟨_,p,aff_le ((aff_one _).trans p.le) (fun i => ?_)⟩
  have hi := p.le (aff_mem (coords (id : Cube (2*s+1) → Cube (2*s+1))) i)
  change (fun x => chainMap s x i) ∈ P
  by_cases h : 2 ≤ i.val ∧ i.val % 2 = 0
  · let j : Fin s := ⟨i.val/2-1,by omega⟩
    convert add_mem hi (hp j) using 1
    funext x
    simp only [chainMap,dite_eq_left h,coords,a,b,Pi.add_apply,Pi.mul_apply,id_eq]
    have e : i.val-2 = 2*j.val := by unfold j; simp; omega
    have e' : i.val-1 = 2*j.val+1 := by omega
    simp only [e,e']
  simp only [chainMap,dite_eq_right h]
  exact hi

private def face (x : Cube (s+1)) (i : Fin (2*s+1)) : B :=
  if i.val = 0 ∨ i.val%2 = 1 then x ⟨(i.val+1)/2,by omega⟩ else 0

private theorem face_read (x : Cube (s+1)) (k : ℕ) (hk : k ≤ s) :
    (FeistelChain s).symm (face x) ⟨2*k,by omega⟩ =
      ∏ i : Fin (k+1), x (i.castLE (by omega)) := by
  let z := (FeistelChain s).symm (face x)
  have eq (i : Fin (2*s+1)) : chainMap s z i = face x i :=
    congrFun ((FeistelChain s).apply_symm_apply _) i
  induction k with
  | zero =>
    have h := eq ⟨0,by omega⟩
    simpa [chainMap,face,z] using h
  | succ k ih =>
    have h := eq ⟨2*(k+1),by omega⟩
    have g := eq ⟨2*k+1,by omega⟩
    simp only [chainMap,face] at h g
    simp only [show 2 ≤ 2*(k+1) by omega,show 2*(k+1)%2 = 0 by omega,
      true_and, ↓reduceDIte, show 2*(k+1) ≠ 0 by omega,Nat.one_ne_zero,
      show (2*k+1)%2 = 1 by omega, or_true, ↓reduceIte, and_false, false_or,
      Nat.zero_ne_one,show 2*(k+1)-2 = 2*k by omega,
      show 2*(k+1)-1 = 2*k+1 by omega,show (2*k+1+1)/2 = k+1 by omega] at h g
    rw [g] at h
    rw [Fin.prod_univ_castSucc]
    change z _ = _
    rw [show z ⟨2*(k+1),by omega⟩ = z ⟨2*k,by omega⟩ * x ⟨k+1,by omega⟩ from
      (show ∀ a b : B, a+b = 0 → a = b by decide) _ _ h]
    exact congrArg (· * x ⟨k+1,by omega⟩) (ih (by omega))

private theorem restrict_face {f : Word (Cube (2*s+1))} (hf : f ∈ inputs _ ^ s) :
    f ∘ face ∈ inputs (s+1) ^ s := by
  refine degree_induction (C := fun g => g ∘ face ∈ inputs (s+1)^s) hf
    (zero_mem _) (fun _ _ ha hb => add_mem ha hb) ?_
  intro t ht
  have h : aff (coords (@face s)) ≤ inputs (s+1) := by
    apply aff_le (aff_one _)
    intro i
    change (fun x => face x i) ∈ inputs (s+1)
    by_cases hi : i.val = 0 ∨ i.val%2 = 1
    · simp only [face,ite_eq_left hi]
      exact aff_mem (coords id) _
    simp only [face,ite_eq_right hi]
    exact zero_mem _
  have e : mon (coords id) t ∘ face = mon (coords (@face s)) t := by
    funext x; simp [coords]
  rw [e]
  exact pow_mono h _ (mon_mem _ ht)

theorem chain_sharp (s : ℕ) :
    MC (FeistelChain s) = s ∧ aff (coords (FeistelChain s).symm) ≤ inputs _ ^ (s+1) ∧
      coords (FeistelChain s).symm ⟨2*s,by omega⟩ ∉ inputs _ ^ s := by
  let i : Fin (2*s+1) := ⟨2*s,by omega⟩
  have hn : coords (FeistelChain s).symm i ∉ inputs _ ^ s := by
    intro hf
    have he := low_sum (restrict_face hf) (by rw [Fintype.card_fin]; omega)
    rw [Fintype.sum_eq_single (1 : Cube (s+1))] at he
    · simp [coords,i,face_read] at he
    intro x hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    change (FeistelChain s).symm (face x) ⟨2*s,by omega⟩ = 0
    rw [face_read x s le_rfl]
    exact prod_eq_zero (mem_univ j) ((bit _).resolve_right hj)
  refine ⟨le_antisymm (chain_cost s) ?_,inverse_degree _ (chain_cost s),hn⟩
  by_contra! h
  exact hn (pow_up (aff_one _) h (inverse_degree _ le_rfl (aff_mem _ i)))

end RhoFloor.Track87
