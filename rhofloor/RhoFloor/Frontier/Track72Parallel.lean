module

public import RhoFloor.Frontier.Track72Collapse

/-! Parallel composition without any change in the number of charged gates.
The idle bank is preserved wire by wire, including its clean scratch. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

variable {W : Type} {x y : Reg I X} {u v : Reg J X}

def embedReg (e : I ⊕ J ≃ W) (x : Reg I X) (z : Reg J X) : Reg W X :=
  Sum.elim x z ∘ e.symm

theorem enlarge_path (e : I ⊕ J ≃ W) (z : Reg J X) (p : Path x y k S) :
    Reach (embedReg e x z) (embedReg e y z) k := by
  have take (x : Reg I X) (i : I) : embedReg e x z (e (.inl i)) = x i := by
    simp [embedReg]
  have inj : Function.Injective (fun i : I => e (.inl i)) :=
    e.injective.comp Sum.inl_injective
  induction p with
  | skip => exact Reach.refl _
  | seq _ _ ih gh => exact ih.seq gh
  | @step x y i a t g h he =>
    have hg : Nonempty (Gate (embedReg e x z) (e (.inl i)) a t) := by
      cases g with
      | neg => exact ⟨.neg⟩
      | cx j hj =>
        rw [← take x j]
        exact ⟨.cx _ (inj.ne hj)⟩
      | ccx j l hj hl hn =>
        rw [← take x j,← take x l]
        exact ⟨.ccx _ _ (inj.ne hj) (inj.ne hl) (inj.ne hn)⟩
    obtain ⟨g⟩ := hg
    refine (Path.step g ?_ ?_).reach
    · intro j hj
      obtain ⟨l|l,rfl⟩ := e.surjective j
      · rw [take,take,h l (by rintro rfl; contradiction)]
      simp [embedReg]
    rw [take,take,he]

theorem parallel_paths {T : Space X} (e : I ⊕ J ≃ W) (p : Path x y j S) (q : Path u v k T) :
    Reach (embedReg e x u) (embedReg e y v) (j+k) := by
  let e' := (Equiv.sumComm J I).trans e
  have flip (w : Reg J X) : embedReg e' w y = embedReg e y w := by
    funext i
    obtain ⟨a|a,rfl⟩ := e.surjective i <;> simp [embedReg,e']
  have h := enlarge_path e' y q
  rw [flip,flip] at h
  exact (enlarge_path e u p).seq h

def bundle (n j k : ℕ) : Fin (j*n) ⊕ Fin (k*n) ≃ Fin ((j+k)*n) :=
  ((finProdFinEquiv.symm.sumCongr finProdFinEquiv.symm).trans
    (Equiv.sumProdDistrib _ _ _).symm).trans
    ((finSumFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

def part (e : Fin (j*n) → Fin (k*n)) (x : Cube (k*n)) : Cube (j*n) := x ∘ e

def leftPart (n j k : ℕ) := part (n := n) (j := j) (k := j+k) (bundle n j k ∘ Sum.inl)
def rightPart (n j k : ℕ) := part (n := n) (j := k) (k := j+k) (bundle n j k ∘ Sum.inr)

theorem block_eval (F : Cube n → Cube m) (x : Cube (k*n)) (i : Fin k) (a : Fin m) :
    copies k F x (finProdFinEquiv (i,a)) = F (splitBlocks k n x i) a :=
  congrFun (congrFun ((splitBlocks k m).apply_symm_apply
    (fun j => F (splitBlocks k n x j))) i) a

theorem left_eval (F : Cube n → Cube m) (x : Cube ((j+k)*n)) (a : Fin (j*m)) :
    copies (j+k) F x (bundle m j k (.inl a)) = copies j F (leftPart n j k x) a := by
  obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective a
  simp [bundle,block_eval]
  apply congrArg (fun z => F z b)
  funext l
  change x (finProdFinEquiv (_,l)) = x (bundle n j k (.inl (finProdFinEquiv (i,l))))
  simp [bundle]

theorem right_eval (F : Cube n → Cube m) (x : Cube ((j+k)*n)) (a : Fin (k*m)) :
    copies (j+k) F x (bundle m j k (.inr a)) = copies k F (rightPart n j k x) a := by
  obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective a
  simp [bundle,block_eval]
  apply congrArg (fun z => F z b)
  funext l
  change x (finProdFinEquiv (_,l)) = x (bundle n j k (.inr (finProdFinEquiv (i,l))))
  simp [bundle]

theorem mc_subadd (F : Cube n → Cube m) (j k : ℕ) :
    mc (copies (j+k) F) ≤ mc (copies j F) + mc (copies k F) := by
  have l : Seen id (leftPart n j k) (inputs ((j+k)*n)) :=
    fun i => aff_mem (coords id) (bundle n j k (.inl i))
  have r : Seen id (rightPart n j k) (inputs ((j+k)*n)) :=
    fun i => aff_mem (coords id) (bundle n j k (.inr i))
  obtain ⟨P,p,hp⟩ := replay (copies j F) _ l (aff_one _)
  obtain ⟨Q,q,hq⟩ := replay (copies k F) _ (r.up p.le) ((aff_one _).trans p.le)
  apply mc_le
  refine ⟨_,seqProg p q,aff_le ((aff_one _).trans (p.le.trans q.le)) (fun i => ?_)⟩
  obtain ⟨a|a,rfl⟩ := (bundle m j k).surjective i
  · convert q.le (hp a) using 1
    exact funext (fun x => left_eval F x a)
  convert hq a using 1
  exact funext (fun x => right_eval F x a)

def banks (n j k s t : ℕ) :
    Wires (j*n) s ⊕ Wires (k*n) t ≃ Wires ((j+k)*n) (s+t) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((bundle n j k).sumCongr finSumFinEquiv)

theorem clean_pair (F : Cube n → Cube n) (s t : ℕ) :
    embedReg (banks n j k s t) (restrictReg (leftPart n j k) (clean (copies j F)))
      (restrictReg (rightPart n j k) (clean (copies k F))) = clean (copies (j+k) F) := by
  funext i x
  obtain ⟨(a|a)|(a|a),rfl⟩ := (banks n j k s t).surjective i <;>
    simp only [embedReg,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  · exact (left_eval F x a).symm
  · rfl
  · exact (right_eval F x a).symm
  rfl

theorem copies_id (n k : ℕ) : copies k (id : Cube n → Cube n) = id :=
  funext (fun x => (splitBlocks k n).symm_apply_apply x)

theorem clean_subadd (F : Equiv.Perm (Cube n)) (j k : ℕ) :
    cleanAt F (j+k) ≤ cleanAt F j + cleanAt F k := by
  classical
  obtain ⟨C,hc,hj⟩ := Tclean_spec (permCopies j F)
  obtain ⟨D,hd,hk⟩ := Tclean_spec (permCopies k F)
  have p := C.trace
  have q := D.trace
  rw [show C.result = _ from hc,perm_forward] at p
  rw [show D.result = _ from hd,perm_forward] at q
  obtain ⟨_,⟨p'⟩⟩ := p.restrict (leftPart n j k)
  obtain ⟨_,⟨q'⟩⟩ := q.restrict (rightPart n j k)
  have g := parallel_paths (banks n j k C.scratch D.scratch) p' q'
  have start := clean_pair (j := j) (k := k) (id : Cube n → Cube n) C.scratch D.scratch
  rw [copies_id,copies_id,copies_id] at start
  rw [start,clean_pair,hj,hk] at g
  obtain ⟨A,ha,ht,_⟩ := from_clean g
  exact (Nat.find_min' (clean_exists (permCopies (j+k) F)) ⟨A,ha,rfl⟩).trans ht

end RhoFloor.Track72
