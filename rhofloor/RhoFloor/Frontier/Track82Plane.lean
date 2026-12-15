module

public import RhoFloor.Frontier.Track82Chart

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open LinearMap Function Track72
open scoped Classical
variable {n k : ℕ} {X : Type} {S : Space X}

private theorem ready (V : X → Cube n) (l : Cube n →ₗ[B] B) :
    (fun x => l (V x)) ∈ aff (coords V) := by
  have h : (inputs n).map (LinearMap.funLeft B B V) = aff (coords V) := map_aff _ _
  rw [← h]
  exact ⟨_,mem_sup_right (linear_coord l),rfl⟩

private theorem binary_table (z : X → Cube 2) (h : ∀ i, coords z i ∈ S)
    (h1 : 1 ≤ S) (hm : coords z 0 * coords z 1 ∈ S) (g : Cube 2 → B) :
    (fun x => g (z x)) ∈ S := by
  let a := g ![0,0]
  let b := g ![1,0]
  let c := g ![0,1]
  let d := g ![1,1]
  have q := add_mem (add_mem (add_mem (S.smul_mem a (one_le.mp h1))
    (S.smul_mem (a+b) (h 0))) (S.smul_mem (a+c) (h 1))) (S.smul_mem (a+b+c+d) hm)
  convert q using 1
  funext x
  have e : z x = ![z x 0,z x 1] := by ext i; fin_cases i <;> rfl
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,Pi.mul_apply,coords]
  conv_lhs => rw [e]
  rcases bit (z x 0) with u|u <;> rcases bit (z x 1) with v|v <;> rw [u,v]
  · simp [a]
  · simp [← add_assoc,c]
  · simp [← add_assoc,b]
  · change d = _
    exact (show ∀ a b c d : B, d = a*1+(a+b)*1+(a+c)*1+(a+b+c+d)*(1*1) by decide) a b c d

def planeTest (v : Cube 2 → Cube n) (V : X → Cube n) : Word X :=
  fun x => if V x ∈ Set.range v then 1 else 0

theorem plane_cost (v : Cube 2 → Cube n) (hv : Injective v) (V : X → Cube n)
    (hk : k = 0 → ∃ l : Cube 2 →ₗ[B] Cube n, v = ⇑l) :
    Cheap (aff (coords V)) (k+(n-3)) (planeTest v V) := by
  obtain ⟨P,hP⟩ := chart v hv
  obtain ⟨L,hL⟩ := complement P (fun i => ⟨_,hP i⟩)
  let z (x) := P (V x + v 0)
  let A := aff (coords V)
  have hz (i) : coords z i ∈ A := by
    have h : (fun _ : X => P (v 0) i) ∈ A := aff_one _ (mem_one.mpr ⟨_,rfl⟩)
    simp only [z,map_add]
    exact add_mem (ready V ((LinearMap.proj i).comp P)) h
  have pre : ∃ j ≤ k, ∃ S, Program A j S ∧
      ∀ i, (fun x => L (v (z x)) i) ∈ S := by
    by_cases he : k = 0
    · obtain ⟨l,rfl⟩ := hk he
      refine ⟨0,by omega,A,.start,fun i => ?_⟩
      have h : aff (coords z) ≤ A := aff_le (aff_one _) hz
      exact h (ready z ((LinearMap.proj i).comp (L.comp l)))
    · refine ⟨1,by omega,_,.gate .start (hz 0) (hz 1),fun i => ?_⟩
      exact binary_table z (fun i => mem_sup_left (hz i)) ((aff_one _).trans le_sup_left)
        (Track67.new_mem A _) (fun y => L (v y) i)
  obtain ⟨j,hj,S,p,h⟩ := pre
  let a (i : Fin (n-2)) (x : X) := 1 + L (V x) i + L (v (z x)) i
  have ha (i) : a i ∈ S := add_mem (p.le (add_mem (one_le.mp (aff_one _))
    (ready V ((LinearMap.proj i).comp L)))) (h i)
  obtain ⟨T,t,ht⟩ := chain a ha ((aff_one _).trans p.le)
  refine ⟨_,by show j+(n-2-1) ≤ _; omega,T,seqProg p t,?_⟩
  suffices planeTest v V = ∏ i, a i by rw [this]; exact ht
  funext x
  rw [Finset.prod_apply]
  by_cases hx : V x ∈ Set.range v
  · rw [planeTest,ite_eq_left hx]
    obtain ⟨i,hi⟩ := hx
    have he : z x = i := by unfold z; rw [← hi,hP]
    exact (prod_eq_one fun i _ => by simp [a,he,hi,add_assoc]).symm
  rw [planeTest,ite_eq_right hx]
  have ne : L (V x) ≠ L (v (z x)) := by
    intro he
    apply hx
    refine ⟨z x,(hL _ _ ?_ he).symm⟩
    apply add_right_cancel (b := P (v 0))
    rw [← map_add,← map_add,hP]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact (prod_eq_zero (mem_univ i)
    ((show ∀ a b : B, a ≠ b → 1+a+b = 0 by decide) _ _ hi : a i x = 0)).symm

theorem plane_witness (hn : 3 ≤ n) (F G : Equiv.Perm (Cube n))
    {j k : ℕ} (hj : n-3 ≤ j) (hk : n-2 ≤ k) :
    ∃ f, Cheap (aff (coords F)) j f ∧ Cheap (aff (coords G)) k f ∧
      f ∉ (1 : Space (Cube n)) := by
  let r : Fin n → Fin 2 := fun i => if h : i.val < 2 then ⟨i.val,h⟩ else 0
  let v := LinearMap.funLeft B B r
  have hv : Injective v := by
    intro x y he
    funext i
    have hr : r (i.castLE (show 2 ≤ n by omega)) = i := by fin_cases i <;> rfl
    simpa only [v,LinearMap.funLeft_apply,Function.comp_apply,hr] using
      congrFun he (i.castLE (show 2 ≤ n by omega))
  let w := G ∘ F.symm ∘ v
  obtain ⟨a,ha,A,p,h⟩ := plane_cost (k := 0) v hv F (fun _ => ⟨_,rfl⟩)
  obtain ⟨b,hb,D,q,g⟩ := plane_cost (k := 1) w
    (G.injective.comp (F.symm.injective.comp hv)) G (by simp)
  have he : planeTest w G = planeTest v F := by
    funext x
    have e : G x ∈ Set.range w ↔ F x ∈ Set.range v := by
      simp [Set.mem_range,w,Equiv.symm_apply_eq]
    simp only [planeTest,e]
  rw [he] at g
  refine ⟨_,⟨_,ha.trans (by omega),A,p,h⟩,⟨_,hb.trans (by omega),D,q,g⟩,fun hc => ?_⟩
  obtain ⟨c,hc⟩ := mem_one.mp hc
  have ht : c = 1 := by
    simpa [planeTest,show 0 ∈ Set.range v from ⟨0,map_zero _⟩] using
      congrFun hc (F.symm (v 0))
  have hu : Surjective v := by
    intro x
    by_contra hn'
    have hd : x ∉ Set.range v := hn'
    simpa [ht,planeTest,hd] using congrFun hc (F.symm x)
  have hf := Fintype.card_le_of_surjective _ hu
  rw [Track67.cube_card,Track67.cube_card] at hf
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2 < n by omega)).not_ge hf

theorem balanced_ceiling (hn : 3 ≤ n) (F : Equiv.Perm (Cube n)) {j k : ℕ}
    (h : Separated F j k) (hj : n-3 ≤ j) (hk : n-3 ≤ k) :
    n+j+k ≤ 3*n-6 := by
  by_cases h1 : n-2 ≤ k
  · obtain ⟨f,a,b,g⟩ := plane_witness hn (Equiv.refl _) F hj h1
    exact (g (h f a b)).elim
  by_cases h2 : n-2 ≤ j
  · obtain ⟨f,a,b,g⟩ := plane_witness hn F (Equiv.refl _) hk h2
    exact (g (h f b a)).elim
  omega

theorem capped_budgets (hn : 3 ≤ n) (F : Equiv.Perm (Cube n)) {j k : ℕ}
    (h : Separated F j k) (hj : j ≤ n-2) (hk : k ≤ n-2) :
    n+j+k ≤ 3*n-6 := by
  by_cases h1 : n-3 ≤ j
  · by_cases h2 : n-3 ≤ k
    · exact balanced_ceiling hn F h h1 h2
    omega
  omega

private theorem two_bits (F : Equiv.Perm (Cube 2)) :
    (fun x => F x 0) ∈ inputs 2 := by
  let g (x : Cube 2) := F x 0
  let a := g ![0,0]
  let b := g ![1,0]
  let c := g ![0,1]
  let d := g ![1,1]
  have all : (univ : Finset (Cube 2)) = {![0,0],![1,0],![0,1],![1,1]} := by
    ext i
    have e : i = ![i 0,i 1] := by ext j; fin_cases j <;> rfl
    rw [e]
    rcases bit (i 0) with h|h <;> rcases bit (i 1) with u|u <;> simp [h,u]
  have he : a+(b+(c+d)) = 0 := by
    have eq := Equiv.sum_comp F (fun x => x 0)
    rw [all] at eq
    simp only [sum_insert (by decide : (![0,0] : Cube 2) ∉ ({![1,0],![0,1],![1,1]} : Finset (Cube 2))),
      sum_insert (by decide : (![1,0] : Cube 2) ∉ ({![0,1],![1,1]} : Finset (Cube 2))),
      sum_insert (by decide : (![0,1] : Cube 2) ∉ ({![1,1]} : Finset (Cube 2))),sum_singleton] at eq
    exact eq.trans (by decide)
  have q := add_mem (add_mem ((inputs 2).smul_mem a (one_le.mp (aff_one _)))
    ((inputs 2).smul_mem (a+b) (aff_mem (coords _root_.id) 0)))
    ((inputs 2).smul_mem (a+c) (aff_mem (coords _root_.id) 1))
  convert q using 1
  funext x
  have hx : x = ![x 0,x 1] := by ext i; fin_cases i <;> rfl
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,coords,id_eq]
  conv_lhs => rw [hx]
  rcases bit (x 0) with u|u <;> rcases bit (x 1) with v|v <;> rw [u,v]
  · simp [a,g]
  · simp [← add_assoc,c,g]
  · simp [← add_assoc,b,g]
  · exact (show ∀ a b c d : B, a+(b+(c+d)) = 0 → d = a*1+(a+b)*1+(a+c)*1 by decide) a b c d he

theorem equal_budgets (hn : 2 ≤ n) (F : Equiv.Perm (Cube n)) :
    ¬Separated F (n-2) (n-2) := by
  intro h
  by_cases h3 : 3 ≤ n
  · have := balanced_ceiling h3 _ h (by omega) (by omega)
    omega
  have h2 : n = 2 := by omega
  subst n
  have hx := h (coords F 0) ⟨0,by decide,_,.start,two_bits F⟩
    ⟨0,by decide,_,.start,aff_mem _ _⟩
  obtain ⟨c,hc⟩ := mem_one.mp hx
  have e (x : Cube 2) : c = x 0 := by simpa [coords] using congrFun hc (F.symm x)
  exact zero_ne_one ((e 0).symm.trans (e 1))

end RhoFloor.Track82
