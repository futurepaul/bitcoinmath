module

public import RhoFloor.Frontier.Track76Network

@[expose] public section
noncomputable section
namespace RhoFloor.Track76

variable {V I P F : Type} {g B T : ℕ} [Field F] {G : Geometry V I g}

theorem Geometry.near (G : Geometry V I g) (i : I) {u z : V}
    (h : G.dist i z < G.dist i u) : G.avoid u i z ≤ G.dist i z := by
  induction hn : G.dist i z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases h0 : G.dist i z = 0
    · have he := G.zero _ _ h0
      rw [← he, G.start _ _ (by rw [he]; exact fun e => by rw [e] at h; omega)]
      exact Nat.zero_le _
    obtain ⟨y,hy,hd⟩ := G.prev i z (by omega)
    have hyu : y ≠ u := fun e => by rw [e] at hd; omega
    have hzu : z ≠ u := fun e => by rw [e] at h; omega
    have := ih _ (by exact show G.dist i y < n by omega) (z := y) (by omega) rfl
    have := G.move u i hyu hzu hy
    omega

theorem Geometry.unique (G : Geometry V I g) (i : I) {u z w : V}
    (hz : G.adj z u) (hw : G.adj w u)
    (h : G.dist i z + 1 = G.dist i u) (h' : G.dist i w + 1 = G.dist i u)
    (hg : G.dist i u + G.dist i u < g) : z = w := by
  by_contra hn
  have := G.girth i hz hw hn h
  have := G.near i (u := u) (z := w) (by omega)
  omega

namespace Code
variable [Fintype V] (C : Code G P F B T)

theorem quiet_shell {x : I × Fin B → F} {j s : ℕ} (hj : 0 < j)
    (hg : j + j + s < g) (hs : C.Silent x j s) (u : V) (S : I → Prop) (keep : V → Prop)
    (shell : ∀ i, S i → G.dist i u = j)
    (mem : ∀ i z, G.adj z u → front G j z u i → (S i ↔ keep z)) :
    ¬ C.Seen (mask S x) u (j + s) := by
  classical
  let y := fun z => if G.adj z u ∧ keep z then mask (front G j z u) x else 0
  have eq : mask S x = ∑ z, y z := by
    ext a
    rw [Finset.sum_apply]
    by_cases he : G.dist a.1 u = j
    · obtain ⟨z,hz,hd⟩ := G.prev a.1 u (by omega)
      rw [Finset.sum_eq_single z]
      · have iff := mem a.1 z hz ⟨hd.trans he,he⟩
        by_cases hk : keep z
        · simp [y,hz,hk,mask,iff,front,hd,he]
        simp [y,hk,mask,iff]
      · intro w _ hn
        by_cases hw : G.adj w u
        · have ne : G.dist a.1 w + 1 ≠ j :=
            fun e => hn (G.unique _ hw hz (e.trans he.symm) hd (by omega))
          by_cases hk : keep w <;> simp [y,hw,hk,mask,front,ne]
        simp [y,hw]
      · simp
    have hn : ¬ S a.1 := fun h => he (shell _ h)
    rw [Finset.sum_eq_zero]
    · simp [mask,hn]
    intro w _
    by_cases hw : G.adj w u ∧ keep w
    · simp [y, hw, mask, front, he]
    simp [y,hw]
  rintro (⟨a,ha,hn⟩ | ⟨p,hp,ht,hn⟩)
  · have := shell _ (masked hn)
    rw [← ha,G.self] at this
    omega
  apply hn
  rw [eq,map_sum]
  apply Finset.sum_eq_zero
  intro z _
  dsimp [y]
  split
  · next h => exact by_contra fun hn => C.quiet_branch hj hg hs h.1 (.inr ⟨p,hp,ht,hn⟩)
  exact map_zero _

theorem advance {x : I × Fin B → F} {j s : ℕ} (hj : 0 < j)
    (hg : j + j + s < g) (hs : C.Silent x j s) : C.Silent x (j+1) s := by
  intro p ht
  let S := front G (j+1) (C.tail p) (C.head p)
  have no := C.quiet_shell hj hg hs (C.tail p) S (fun z => z ≠ C.head p)
    (fun i hi => Nat.succ.inj hi.1) (by
      rintro i z hz ⟨h1,h2⟩
      change front _ _ _ _ _ ↔ _
      constructor
      · rintro ⟨_,h3⟩ he
        rw [he] at h1
        omega
      intro hn
      refine ⟨by omega,?_⟩
      rcases G.step i (C.edge p) with h | h
      · omega
      exact (hn (G.unique i hz (G.symm (C.edge p)) (by omega) h (by omega))).elim)
  by_contra hn
  apply no
  rcases C.causal p _ hn with h | ⟨q,hq,hlt,hne⟩
  · exact .inl h
  exact .inr ⟨q,hq,by omega,hne⟩

theorem finish {x : I × Fin B → F} {d s : ℕ} (hd : 0 < d)
    (len : ∀ i, G.dist i (G.dst i) = d) (stop : T ≤ d + s)
    (hg : s ≤ 1 ∨ d + d + s < g) (hs : C.Silent x d s) : x = 0 := by
  classical
  ext a
  let u := G.dst a.1
  let S := fun i => G.dist i u = d
  by_contra hn
  have h : mask S x a ≠ 0 := by simpa [mask,S,u,len] using hn
  have seen : C.Seen (mask S x) u (d+s) := by
    rcases C.decode a _ h with h | ⟨p,hp,ht,hn⟩
    · exact .inl h
    exact .inr ⟨p,hp,ht.trans stop,hn⟩
  rcases hg with hg | hg
  · rcases seen with ⟨b,hb,hn⟩ | ⟨p,hp,ht,hn⟩
    · have hh : G.dist b.1 u = d := masked hn
      rw [← hb,G.self] at hh
      omega
    apply hn
    refine (C.mask_agree p x S (front G d (C.tail p) (C.head p)) ?_).trans (hs p ht)
    intro i hi
    unfold S front
    rw [← hp]
    rcases G.step i (C.edge p) with h | h <;> omega
  exact C.quiet_shell hd hg hs u S (fun _ => True) (fun _ h => h)
    (fun _ _ _ h => iff_true_intro h.2) seen

theorem direct_sum {x : I × Fin B → F} {j d s : ℕ} (hj : 0 < j) (hjd : j ≤ d)
    (len : ∀ i, G.dist i (G.dst i) = d) (stop : T ≤ d + s)
    (hg : (s ≤ 1 ∧ 2*d ≤ g) ∨ 2*d + s < g) (hs : C.Silent x j s) : x = 0 := by
  have grow : ∀ m, j ≤ m → m ≤ d → C.Silent x m s := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => hs
    | succ m _ ih => exact fun h => C.advance (by omega) (by omega) (ih (by omega))
  exact C.finish (by omega) len stop (by omega) (grow d hjd le_rfl)

end Code
end RhoFloor.Track76
