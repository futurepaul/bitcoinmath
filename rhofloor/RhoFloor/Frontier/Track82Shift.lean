module

public import RhoFloor.Frontier.Track82Direct

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72 Polynomial
variable {n k m : ℕ} {A : Type} {S : Space A}

theorem decode_cost (g : Cube k → Cube n) : mc g ≤ 2^k-k-1 := by
  obtain ⟨P,p,hp⟩ := mc_spec g
  obtain ⟨t,q,hq⟩ := p.compact
  have h := finrank_le P
  rw [finrank_pi,Track67.cube_card] at h
  rw [input_dim] at hq
  exact (mc_le ⟨P,q,hp⟩).trans (by unfold dim at *; omega)

theorem pack_ready (v : A → Cube n) (hv : ∀ i, coords v i ∈ S) :
    PolyWord S (fun x => asPoly (v x)) := by
  intro f
  simp only [asPoly,map_sum]
  exact sigSum _ (a := fun j : Fin n => fun x => f (C (v x j) * X^j.val))
    (fun j _ => PolyWord.term (bit_signal (hv j)) _ _)

theorem pack_small [NeZero n] (v : Cube n) : (asPoly v).natDegree < n := by
  refine lt_of_le_of_lt (b := n-1) ?_ (Nat.sub_lt (NeZero.pos _) (by decide))
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le ..).trans (Nat.le_sub_one_of_lt j.isLt)

theorem pack_coeff (v : Cube n) (i : Fin n) : (asPoly v).coeff i.val = v i := by
  simp [asPoly,Fin.val_inj]

theorem rotate_coeff [NeZero n] (v : Cube n) (i a : Fin n) :
    (asPoly v * X^a.val).coeff i.val + (asPoly v * X^a.val).coeff (i.val+n) = v (i-a) := by
  rw [coeff_mul_X_pow',coeff_mul_X_pow',ite_eq_left (by omega : a.val ≤ i.val+n),
    ← pack_coeff v (i-a)]
  have h := Fin.intCast_val_sub_eq_sub_add_ite i a
  by_cases he : a ≤ i
  · rw [ite_eq_left he] at h
    rw [ite_eq_left (show a.val ≤ i.val by omega),
      coeff_eq_zero_of_natDegree_lt (show (asPoly v).natDegree < i.val+n-a.val from
        (pack_small v).trans_le (by omega)),add_zero,show i.val-a.val = (i-a).val by omega]
  · rw [ite_eq_right he] at h
    rw [ite_eq_right (show ¬a.val ≤ i.val by omega),zero_add,
      show i.val+n-a.val = (i-a).val by omega]

def payload (x : Cube (n+k)) : Cube n := fun i => x (i.castAdd k)
def address (x : Cube (n+k)) : Cube k := fun i => x (i.natAdd n)

def shiftBy [NeZero n] (g : Cube k → Fin n) (x : Cube (n+k)) : Cube (n+k) :=
  Fin.append (fun i => payload x (i - g (address x))) (address x)

theorem undo_shift [NeZero n] (g : Cube k → Fin n) (x : Cube (n+k)) :
    shiftBy (-g) (shiftBy g x) = x := by
  funext i
  have hx : address (n := n) (k := k) (shiftBy g x) = address x := by ext j; simp [shiftBy,address]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [shiftBy,hx]; simp [shiftBy,payload,sub_neg_eq_add]
  · simp [shiftBy,address]

def cyclic [NeZero n] (g : Cube k → Fin n) : Equiv.Perm (Cube (n+k)) where
  toFun := shiftBy g
  invFun := shiftBy (-g)
  left_inv := undo_shift g
  right_inv := by intro x; simpa using undo_shift (-g) x

theorem rotate_cost [NeZero n] (g : Cube k → Fin n) (h : Raw n m) :
    MC (shiftBy g) ≤ 2^k-k-1+m := by
  let f (x : Cube k) : Cube n := Pi.single (g x) (1 : B)
  let v : Cube (n+k) → Cube n := f ∘ address
  obtain ⟨P,p,hp⟩ := replay f (address (n := n)) (S := inputs (n+k))
    (fun i => aff_mem (coords id) (i.natAdd n)) (aff_one _)
  have hv : PolyWord P (fun x => asPoly (v x)) := pack_ready v hp
  have hw : PolyWord P (fun x => asPoly (payload (n := n) (k := k) x)) :=
    pack_ready _ (fun i => p.le (aff_mem (coords id) (i.castAdd k)))
  obtain ⟨T,t,ht⟩ := h _ _ ((aff_one _).trans p.le) _ _ hw hv (fun _ => pack_small _)
    (fun _ => pack_small _)
  rw [← square_mc]
  refine le_trans (mc_le ⟨_,seqProg p t,aff_le ((aff_one _).trans (seqProg p t).le) ?_⟩)
    (Nat.add_le_add_right (decode_cost f) _)
  intro i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · convert add_mem (ht.get a.val) (ht.get (a.val+n)) using 1
    funext x
    simp only [coords,shiftBy,Fin.append_left,Pi.add_apply,v,Function.comp_apply,f,
      asPoly_single,rotate_coeff]
  · convert (seqProg p t).le (aff_mem (coords (id : Cube (n+k) → Cube (n+k))) (a.natAdd n)) using 1
    funext x
    simp [coords,shiftBy,address]

theorem cyclic_cost [NeZero n] (g : Cube k → Fin n) (h : Raw n m) :
    Tclean (cyclic g) ≤ 4*(2^k-k-1+m) := by
  apply (bennett (cyclic g)).2.trans
  change 2*(MC (shiftBy g)+MC (shiftBy (-g))) ≤ _
  have := rotate_cost g h
  have := rotate_cost (-g) h
  omega

theorem rotate_floor (g : Cube k → Fin (n+1)) (hg : Function.Surjective g) (j : ℕ) :
    j*n ≤ mc (copies j (shiftBy g)) ∧ j*n ≤ Tclean (permCopies j (cyclic g)) := by
  let r := (g 0).succAbove
  let u (x : Cube (n+1+k)) (i : Fin n) :=
    payload x (r i - g (address x)) + payload x (r i - g 0)
  have hp : j*n ≤ mc (copies j u) := by
    refine polar_direct _ (by ext i; simp [u,payload]) ?_
    intro i
    obtain ⟨a,ha⟩ := hg (r i)
    let p := Fin.append (Pi.single 0 1 : Cube (n+1)) (0 : Cube k)
    let q := Fin.append (0 : Cube (n+1)) a
    have he : address (n := n+1) (k := k) p = 0 := by ext l; simp [address,p]
    have hf : address (n := n+1) (k := k) (p+q) = a := by ext l; simp [address,p,q]
    refine ⟨p,q,?_,?_,?_⟩
    · ext l; simp [u,he]
    · ext l; simp [u,payload,q]
    ext l
    have hr : r l - g 0 ≠ 0 := sub_ne_zero.mpr (Fin.succAbove_ne _ _)
    simp [u,hf,ha,payload,p,q,hr,Pi.single_apply,sub_eq_zero,
      show r l = r i ↔ l = i from
        Fin.succAbove_right_injective.eq_iff]
  have ht : j*n ≤ mc (copies j (shiftBy g)) := by
    obtain ⟨T,t,h⟩ := mc_spec (copies j (shiftBy g))
    refine hp.trans (mc_le (copies_cost ⟨T,t,?_⟩))
    intro i hi l
    simp only [rows,dite_eq_left hi]
    have e := h (output_seen (shiftBy g) (⟨i,hi⟩ : Fin j) ((r l).castAdd k))
    simp only [shiftBy,Fin.append_left] at e
    exact add_mem e (t.le (aff_mem (coords id)
      (finProdFinEquiv ((⟨i,hi⟩ : Fin j),(r l-g 0).castAdd k))))
  refine ⟨ht,?_⟩
  rw [square_mc] at ht
  exact ht.trans ((le_max_left _ _).trans (bennett (permCopies j (cyclic g))).1)

end RhoFloor.Track82
