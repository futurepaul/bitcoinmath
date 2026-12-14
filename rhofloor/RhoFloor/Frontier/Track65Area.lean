module
public import RhoFloor.Frontier.Track65Schreier

@[expose] public section
namespace RhoFloor.Track65
open Track59 FreeGroup Finset
noncomputable section
variable {n m M : ℕ}

def crossWord := square false false * square true true *
  (square false false)⁻¹ * (square true true)⁻¹

def blockWord (g : F₂) := FreeGroup.map Sum.inl g * crossWord * (FreeGroup.map Sum.inl g)⁻¹

def target (u : Fin n → F₂) := (List.ofFn (fun i => blockWord (u i))).prod

def f2xF2CommTargetWord (n M : ℕ) := target (places n M)

def evalAbelian (x : F₄) := fun (γ : Cochain) (p : Base) => (path γ x).fee p

@[simp] lemma cross_dest : dest crossWord = 1 := by simp [crossWord]
@[simp] lemma block_dest (g : F₂) : dest (blockWord g) = 1 := by simp [blockWord]

lemma cross_abelian (γ : Cochain) (p : Base) : (path γ crossWord).fee p = 0 := by
  simp [crossWord,path_pos]

lemma target_abelian (u : Fin n → F₂) : evalAbelian (target u) = 0 := by
  funext γ p
  induction n with
  | zero => simp [evalAbelian,target]
  | succ n ih =>
    have h := ih (fun i => u i.succ)
    unfold evalAbelian target at *
    rw [List.ofFn_succ,List.prod_cons,_root_.map_mul,Travel.fee_mul,path_pos,block_dest,mul_one,h]
    rw [blockWord,_root_.map_mul,_root_.map_mul,_root_.map_inv,Travel.conj_fee _ _ (by simp [path_pos])]
    simp [cross_abelian]

def alpha (g : F₂) : Label := (g,of false,false)
def beta (g : F₂) : Label := (g,of true,true)

lemma cross_fee (p : Base) :
    (walk crossWord).fee p =
      (walk (square false false)).fee p * (walk (square true true)).fee p *
      ((walk (square false false)).fee p)⁻¹ * ((walk (square true true)).fee p)⁻¹ := by
  simp [crossWord]

lemma block_v (g : F₂) (i : Label) : ((walk (blockWord g)).fee 1).v i = 0 := by
  rw [blockWord,conj_fee _ _ cross_dest,cross_fee]
  simp

lemma block_w (g h : F₂) : ((walk (blockWord g)).fee 1).w (alpha h) (beta h) =
    if g = h then 1 else 0 := by
  rw [blockWord,conj_fee _ _ cross_dest,Heis.conj_w,cross_fee,Heis.comm_w]
  have hv (x y : Heis) (i : Label) : (x*y*x⁻¹*y⁻¹).v i = 0 := by simp
  rw [hv,hv]
  by_cases e : g = h
  · subst g; simp [square_fee,basisStep,alpha,beta,of_ne_one]
  · simp [square_fee,basisStep,alpha,beta,e,Ne.symm e]

lemma target_w (u : Fin n → F₂) (g : F₂) : ((walk (target u)).fee 1).w (alpha g) (beta g) =
    ∑ j, if u j = g then 1 else 0 := by
  induction n with
  | zero => simp [target]
  | succ n ih =>
    rw [Fin.sum_univ_succ,← ih (fun i => u i.succ)]
    unfold target
    rw [List.ofFn_succ,List.prod_cons,_root_.map_mul,Motion.fee_mul,walk_pos,block_dest,mul_one,
      Heis.w_mul,block_w,block_v,block_v]
    ring

lemma places_inj (hM : 0 < M) : Function.Injective (places n M) := by
  intro i j e
  by_contra h
  have a := congrArg (count i) e
  simp [count_places,h,hM.ne'] at a

lemma target_diag (hM : 0 < M) (i : Fin n) :
    places n M i ∈ diagonal (f2xF2CommTargetWord n M) := by
  refine ⟨alpha _,beta _,rfl,rfl,?_⟩
  rw [f2xF2CommTargetWord,target_w]
  rw [sum_eq_single i]
  · change (if places n M i = places n M i then (1:ℚ) else 0) ≠ 0
    rw [ite_eq_left rfl]; exact one_ne_zero
  · intro j _ hj
    exact ite_eq_right (fun e => hj (places_inj hM e))
  · simp

theorem f2xF2_commRelator_proofDag_lb_homSlp_zero
    {s : ℕ} (W : Definitions F2xF2Gen s) (n : ℕ) (hn : 2 ≤ n)
    (P : ProofDag _ (f2xF2ExtRelators W))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2CommTargetWord n (2*n-3))) :
    evalAbelian (f2xF2CommTargetWord n (2*n-3)) = 0 ∧ n+1 ≤ P.proofSize := by
  refine ⟨target_abelian _,?_⟩
  have h := diagSupport_union_subset_supportProduct W P
  rw [hP,retract_map] at h
  have e := brooks_sharp hn _ (fun j => h (Or.inr (target_diag (by omega) j)))
  rw [List.length_map] at e
  exact Nat.succ_le_of_lt (e.trans_lt P.shift_lt)

def twoCells (g : F₂) : List Cell :=
  [⟨FreeGroup.map Sum.inl g,false,false,true⟩,
   ⟨FreeGroup.map Sum.inl g * square true true,false,false,false⟩]

lemma target_fill (u : Fin n → F₂) :
    ∃ l : List Cell, l.length = 2*n ∧ (l.map Cell.loop).prod = target u := by
  induction n with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨l,hl,he⟩ := ih (fun i => u i.succ)
    refine ⟨twoCells (u 0) ++ l,by simp [twoCells,hl]; omega,?_⟩
    rw [List.map_append,List.prod_append,he]
    unfold target
    rw [List.ofFn_succ,List.prod_cons]
    congr 1
    simp [twoCells,Cell.loop,blockWord,crossWord,mul_assoc]

def site (c : Cell) := (dest c.atWord).1

lemma loop_quiet (c : Cell) {g : F₂} (h : site c ≠ g) :
    ((walk c.loop).fee 1).Quiet g := by
  have hq := square_absent c.i c.j (show (site c)⁻¹*g ≠ 1 by
    rwa [Ne,inv_mul_eq_one]) (dest c.atWord)
  have he : ((walk (square c.i c.j)).fee (dest c.atWord)).Quiet g := by
    simpa [site,← mul_assoc] using hq
  unfold Cell.loop
  split
  · rw [conj_fee _ _ (square_dest _ _),one_mul]; exact he.conj _
  · rw [conj_fee _ _ (by simp),one_mul]
    simpa using he.inv.conj ((walk c.atWord).fee 1)

lemma fill_quiet (c : Fin m → Cell) {g : F₂} (h : ∀ i, site (c i) ≠ g) :
    ((walk (fill c)).fee 1).Quiet g := by
  induction m with
  | zero => simp [fill,Heis.Quiet]
  | succ m ih =>
    have e : dest (c 0).loop = 1 := by unfold Cell.loop; split <;> simp
    unfold fill
    rw [List.ofFn_succ,List.prod_cons,_root_.map_mul,Motion.fee_mul,walk_pos,e,mul_one]
    exact (loop_quiet _ (h 0)).mul (ih (fun i => c i.succ) (fun i => h _))

def marked (g : F₂) : Cochain
  | .inl _, (a,b) => if a = g then -(height b).toAdd else 0
  | .inr _, _ => 0

lemma marked_loop (c : Cell) (g : F₂) : (path (marked g) c.loop).fee 1 =
    if site c = g then (if c.positive then 1 else -1) else 0 := by
  rw [cell_fee,one_mul]
  unfold site
  generalize dest c.atWord = p
  obtain ⟨a,b⟩ := p
  by_cases h : a = g <;> simp [path,square,edge,marked,height,h]

lemma fill_twice (c : Fin m → Cell) (hM : 0 < M) (he : fill c = f2xF2CommTargetWord n M)
    (i : Fin n) : 2 ≤ (univ.filter (fun j => site (c j) = places n M i)).card := by
  let g := places n M i
  let s := univ.filter (fun j => site (c j) = g)
  have h : s.Nonempty := by
    by_contra hh
    have ht : ∀ j, site (c j) ≠ g := fun j hj => hh ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have hq := fill_quiet c ht
    rw [he] at hq
    obtain ⟨a,b,ha,hb,hne⟩ := target_diag hM i
    exact hne (hq.2 a b ha hb)
  have hz : (path (marked g) (fill c)).fee 1 = 0 := by
    rw [he]
    exact congrFun (congrFun (target_abelian (places n M)) (marked g)) 1
  rw [fill_fee] at hz
  simp only [marked_loop,← sum_filter] at hz
  by_contra! hlt
  have hs : s.card = 1 := by have := card_pos.mpr h; change s.card < 2 at hlt; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hs
  change ∑ j ∈ s, (if (c j).positive then (1:ℤ) else -1) = 0 at hz
  rw [hj,sum_singleton] at hz
  split at hz <;> norm_num at hz

theorem f2xF2CommTargetWord_area_eq (n M : ℕ) (hM : 0 < M) :
    vanKampenArea (f2xF2CommTargetWord n M) = 2*n := by
  obtain ⟨l,hl,he⟩ := target_fill (places n M)
  have hm : 2*n ∈ {m | ∃ c : Fin m → Cell, fill c = f2xF2CommTargetWord n M} := by
    rw [← hl]
    exact ⟨l.get,by simpa [fill,← List.map_ofFn,f2xF2CommTargetWord] using he⟩
  refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨_,hm⟩ ?_)
  rintro m ⟨c,hc⟩
  have h := sum_le_sum (s := univ) (fun i _ => fill_twice c hM hc i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at h
  apply h.trans
  rw [← sum_image (f := fun g => (univ.filter fun j => site (c j) = g).card)
    (places_inj hM).injOn,sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans_eq (by simp)

end
end RhoFloor.Track65
