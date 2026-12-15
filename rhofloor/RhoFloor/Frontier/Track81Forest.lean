module

public import RhoFloor.Frontier.Track81Glue
public import RhoFloor.Frontier.Track81Transport

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

variable {I K : Type} {d d' : Law (Cube I)} {e e' : Law (Cube K)}

private theorem left_marginal (he : Balanced e) (i : Option I) (j : Option K)
    (u : Cube I → ℚ) :
    (glue d e he i j).e (fun x => u (x ∘ Sum.inl)) = d.e u := by
  have z : e.e (socket j) = 0 := by cases j with
    | none => exact e.const _
    | some k => exact he k
  simpa only [mul_one,e.const,one_mul,z,zero_mul,add_zero] using
    glue_tensor d e he i j u (fun _ => 1)

private theorem right_marginal (hd : Balanced d) (he : Balanced e)
    (i : Option I) (j : Option K) (v : Cube K → ℚ) :
    (glue d e he i j).e (fun x => v (x ∘ Sum.inr)) = e.e v := by
  have z : d.e (socket i) = 0 := by cases i with
    | none => exact d.const _
    | some k => exact hd k
  simpa only [one_mul,mul_one,d.const,z,mul_zero,add_zero] using
    glue_tensor d e he i j (fun _ => 1) v

private theorem centered_glue (hd : Balanced d) (he : Balanced e)
    (i : Option I) (j : Option K) : Balanced (glue d e he i j) := by
  rintro (a|b)
  · exact (left_marginal he i j (spins a)).trans (hd a)
  exact (right_marginal hd he i j (spins b)).trans (he b)

private theorem socket_match (h : Matches d d') (i : Option I) (a : I) :
    d.e (fun x => socket i x * spins a x) = d'.e (fun x => socket i x * spins a x) := by
  cases i with
  | none => simp [socket,d.const,d'.const]
  | some k => exact h.2.2 k a

theorem markov_glue (h : Matches d d') (k : Matches e e') (i : Option I) (j : Option K) :
    Matches (glue d e k.1 i j) (glue d' e' k.2.1 i j) := by
  have cross (a : I) (b : K) :
      (glue d e k.1 i j).e (prodSpin (some (Sum.inl a)) (some (Sum.inr b))) =
      (glue d' e' k.2.1 i j).e (prodSpin (some (Sum.inl a)) (some (Sum.inr b))) := by
    apply (glue_tensor d e k.1 i j (spins a) (spins b)).trans
    rw [k.1 b]
    exact (by rw [socket_match h,socket_match k,zero_mul,zero_add]
              simpa only [k.2.1 b,zero_mul,zero_add] using!
                (glue_tensor d' e' k.2.1 i j (spins a) (spins b)).symm)
  refine ⟨centered_glue h.1 k.1 i j,centered_glue h.2.1 k.2.1 i j,?_⟩
  rintro (a|a) (b|b)
  · exact (left_marginal k.1 i j (prodSpin (some a) (some b))).trans
      ((h.2.2 a b).trans (left_marginal k.2.1 i j _).symm)
  · exact cross a b
  · have eq : prodSpin (some (Sum.inr a)) (some (Sum.inl b)) =
        prodSpin (some (Sum.inl b)) (some (Sum.inr a)) := by funext x; exact mul_comm _ _
    rw [eq]; exact cross b a
  exact (right_marginal h.1 k.1 i j (prodSpin (some a) (some b))).trans
    ((k.2.2 a b).trans (right_marginal h.2.1 k.2.1 i j _).symm)

/-- A leaf attachment order. A missing socket is a disjoint union.
Two present sockets identify exactly one pair of vertex copies. -/
inductive Forest : {I : Type} → (Cube I → Prop) → (Cube I → Prop) → Prop
  | gate {f : Four → Bool} {d : Law Four} (h : Dual f d 0) (b c : Bool) :
    Forest (fun x => f x = b) (fun x => f x = c)
  | join {I K : Type} {F F' : Cube I → Prop} {G G' : Cube K → Prop}
      (l : Forest F F') (r : Forest G G') (i : Option I) (j : Option K) :
      Forest (joinEvent F G i j) (joinEvent F' G' i j)

theorem forest_laws {F G : Cube I → Prop} (h : Forest F G) :
    ∃ d e, Supported d F ∧ Supported e G ∧ Matches d e := by
  induction h with
  | @gate f d h b c =>
    obtain ⟨u,hu,eu⟩ := matching_fiber h b
    obtain ⟨v,hv,ev⟩ := matching_fiber h c
    have he (a : Law Four) (ha : ∀ i j, a.e (prodSpin i j) = d.e (prodSpin i j)) :
        Balanced a := by
      intro i
      have e : prodSpin none (some i) = spins i := by funext x; exact one_mul _
      rw [← e,ha,e]; exact abs_nonpos_iff.mp (h.2.2 i)
    exact ⟨u,v,hu,hv,he _ eu,he _ ev,fun i j => (eu _ _).trans (ev _ _).symm⟩
  | join _ _ i j l r =>
    obtain ⟨u,v,hu,hv,hm⟩ := l
    obtain ⟨s,t,hs,ht,hk⟩ := r
    exact ⟨_,_,glue_support hu hs hk.1 i j,glue_support hv ht hk.2.1 i j,markov_glue hm hk i j⟩

theorem tree_barrier {F G : Cube I → Prop} (h : Forest F G) (q : Poly I)
    (hf : ∀ x, F x → 1 ≤ evalQ q x) (hg : ∀ x, G x → evalQ q x ≤ -1) : False := by
  obtain ⟨u,v,hu,hv,m⟩ := forest_laws h
  have lo := hu _ _ hf
  have hi := hv _ _ hg
  have eq (i j) : u.e (prodSpin i j) = v.e (prodSpin i j) := by
    cases i <;> cases j
    · rw [show prodSpin (α := I) none none = fun _ => 1 by funext x; exact one_mul _,u.const,v.const]
    · next i => rw [show prodSpin none (some i) = spins i by funext x; exact one_mul _,m.1,m.2.1]
    · next i => rw [show prodSpin (some i) none = spins i by funext x; exact mul_one _,m.1,m.2.1]
    exact m.2.2 _ _
  have ev (p : Poly I) : u.e (evalQ p) = v.e (evalQ p) := by
    induction p with
    | nil => exact (u.const 0).trans (v.const _).symm
    | cons t p ih =>
      have e : evalQ (t::p) = fun x => t.1 * prodSpin t.2.1 t.2.2 x + evalQ p x := by
        funext x; simp [evalQ,value,prodSpin,mul_assoc]
      rw [e,u.add,v.add,u.mul,v.mul,eq,ih]
  rw [u.const,ev] at lo
  rw [v.const] at hi
  linarith
