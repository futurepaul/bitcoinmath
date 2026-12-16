module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

def carry (a b c : Bit) : Bit := c+(a+c)*(b+c)

theorem compress_three : ∀ a b c : Bit,
    ((a+b+c).val + (1+carry a b c).val)%3 = (a.val+b.val+c.val+1)%3 := by
  unfold carry Bit
  decide +kernel

theorem final_pair : ∀ x y : Bit,
    (x.val+y.val = 0 ↔ (x+1)*(y+1) = 1) ∧
    (x.val+y.val = 1 ↔ x+y = 1) ∧ (x.val+y.val = 2 ↔ x*y = 1) := by
  unfold Bit
  decide

/-- Each reduction adds one AND, and updates the requested residue by one. -/
def squeeze (xs : List Bit) : List Bit :=
  let a := xs[0]?.getD 0
  let b := xs[1]?.getD 0
  let c := xs[2]?.getD 0
  (a+b+c)::(1+carry a b c)::xs.drop 3

def compress (n : ℕ) (xs : List Bit) : List Bit := squeeze^[n] xs

theorem compress_step (n : ℕ) (a b c : Bit) (xs : List Bit) :
    compress (n+1) (a::b::c::xs) = compress n ((a+b+c)::(1+carry a b c)::xs) := rfl

theorem modular_gadget (n : ℕ) (xs : List Bit) (len : xs.length = n+2) :
    (compress n xs).length = 2 ∧ n+1 = xs.length-1 ∧
    ((compress n xs).map ZMod.val).sum%3 = ((xs.map ZMod.val).sum+n)%3 := by
  induction n generalizing xs with
  | zero => simp [compress,len]
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] => simp at len
    | a::b::c::xs =>
      simp only [List.length_cons] at len
      have h := ih ((a+b+c)::(1+carry a b c)::xs) (by simp only [List.length_cons]; omega)
      rw [compress_step,h.2.2]
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have eq := compress_three a b c
      exact ⟨h.1,by omega,by omega⟩

def leafKey (p : Bit × Bit) : Fin 3 :=
  if p.1+p.2 = 1 then 1 else if p.1 = 0 then 0 else 2

theorem leaf_shape : (∀ p, (leafKey p).val = p.1.val+p.2.val) ∧
    (∀ i : Fin 3, #{p | leafKey p = i} = if i = 1 then 2 else 1) := by
  unfold leafKey Bit
  decide +kernel

theorem tree_size (m : ℕ) : Fintype.card (Fin m → Fin 3) = 3^m := by simp

theorem leaf_fiber (m : ℕ) (key : Fin m → Fin 3) :
    #{p : Fin m → Bit × Bit | ∀ i, leafKey (p i) = key i} = 2^#{i | key i = 1} := by
  let f (i : Fin m) (p : Bit × Bit) : ℕ := if leafKey p = key i then 1 else 0
  have e := (Fintype.prod_sum f).symm
  simp only [f,Fintype.prod_ite_zero,prod_const_one,sum_boole,leaf_shape.2] at e
  norm_cast at e
  rw [e,← prod_filter (fun i => key i = 1) (fun _ => (2:ℕ)),prod_const]

def label {m : ℕ} (S : Finset (Fin m)) (x : ↥(univ \ S) → Bool) (i : Fin m) : Fin 3 :=
  if h : i ∈ univ \ S then if x ⟨i,h⟩ then 2 else 0 else 1

theorem label_set {m : ℕ} (S : Finset (Fin m)) (x : ↥(univ \ S) → Bool) :
    univ.filter (fun i => label S x i = 1) = S := by
  ext i
  rw [mem_filter]
  unfold label
  split_ifs <;> simp_all <;> exact (mem_sdiff.mp ‹i ∈ univ \ S›).2

theorem leaf_distribution (m j : ℕ) :
    #{k : Fin m → Fin 3 | #{i | k i = 1} = j} = m.choose j*2^(m-j) := by
  let L := (univ : Finset (Fin m)).powersetCard j
  let fiber (S : Finset (Fin m)) := univ.filter
    (fun k : Fin m → Fin 3 => univ.filter (fun i => k i = 1) = S)
  have size (S : Finset (Fin m)) (hS : S ∈ L) : (fiber S).card = 2^(m-j) := by
    have h := (mem_powersetCard.mp hS).2
    have inj : Function.Injective (label S) := by
      intro x y e
      funext i
      have eq := congrFun e i.val
      cases hx : x i <;> cases hy : y i <;> simp_all [label,i.property]
    have eq : fiber S = univ.image (label S) := by
      ext k
      simp only [fiber,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hk
        refine ⟨fun i => decide (k i.val = 2),?_⟩
        funext i
        have e : i ∈ S ↔ k i = 1 := by rw [← hk]; simp
        unfold label
        split
        · rename_i h
          have ne := mt e.mpr (mem_sdiff.mp h).2
          simp only [decide_eq_true_eq]
          split <;> omega
        · rename_i h
          exact (e.mp (by simpa using h)).symm
      rintro ⟨x,rfl⟩
      exact label_set S x
    rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_coe,card_sdiff_of_subset (subset_univ S),h]
    simp
  have cover : univ.filter (fun k : Fin m → Fin 3 => #{i | k i = 1} = j) =
      L.biUnion fiber := by ext k; simp [L,fiber]
  have dis : Set.PairwiseDisjoint (↑L) fiber := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun k ha hb =>
      ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  rw [cover,card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul]
  simp [L]

end
end RhoFloor.Track108
