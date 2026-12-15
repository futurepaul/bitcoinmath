module

public import RhoFloor.Frontier.Track81Pins

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

variable {f g : Four → Bool}

private theorem rewire_back (p : Equiv.Perm (Fin 4)) (z x : Four) :
    rewire p z (rewire p.symm (z ∘ p.symm) x) = x := by
  funext i; simp [rewire]

private theorem sign_abs (b) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem npn_dual (h : NPN f g) {t : ℚ} (hd : ∃ d, Dual f d t) : ∃ d, Dual g d t := by
  obtain ⟨p,z,b,he⟩ := h
  obtain ⟨d,ht,hz,hb⟩ := hd
  let a := p.symm
  let u := z ∘ a
  let F := rewire a u
  have hf (x) : g (F x) = (f x ^^ b) := by rw [he,rewire_back]
  have hl (x : Four) (i : Slot) :
      liftSign (F x) i = liftSign x (i.map a) * sign (bit u i) := by
    cases i with
    | none => simp [liftSign,bit,sign]
    | some i => exact signed_xor _ _
  refine ⟨d.push F,ht,fun i j => ?_,fun i => ?_⟩
  · have e (x) : sign (g (F x)) * prodSpin i j (F x) =
        sign b * sign (bit u i) * sign (bit u j) *
        (sign (f x) * prodSpin (i.map a) (j.map a) x) := by
      rw [hf,signed_xor,prodSpin,hl,hl,prodSpin]; ring
    simp only [Law.push,e,d.mul,hz,mul_zero]
  have e (x) : spins i (F x) = sign (u i) * spins (a i) x :=
    (signed_xor _ _).trans (mul_comm _ _)
  simpa only [Law.push,e,d.mul,abs_mul,sign_abs,one_mul] using hb (a i)

theorem npn_primal (h : NPN f g) {B : ℚ} (hp : Primal f B) : Primal g B := by
  obtain ⟨p,z,b,he⟩ := h
  obtain ⟨q,a,ha,hm,hc⟩ := hp
  refine ⟨scaleQ (sign b) (pullQ p z q),pullQ p z a,?_,fun x => ?_,?_⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi⟩ := ha u hu
    exact ⟨p i,by simp [hi]⟩
  · rw [he,signed_xor,scale_eval,(pull_spec ..).2,(pull_spec ..).2,
      mul_assoc,← mul_assoc (sign b),← sq,sign_square,one_mul]
    exact hm _
  rw [(pull_spec _ _ _ z).1,hc]

theorem npn_optimum (h : NPN f g) {b t : ℚ} (ho : Optimum f b t) : Optimum g b t := by
  obtain ⟨hp,hd,hl,ht,he,hb⟩ := ho
  refine ⟨npn_primal h hp,npn_dual h hd,fun b' h' => hl _ (npn_primal h.symm h'),
    fun d t' hd' => ?_,he,hb⟩
  obtain ⟨v,hv⟩ := npn_dual h.symm ⟨d,hd'⟩
  exact ht v t' hv

theorem universal_beta (n : ℕ) (hn : n < 65536) (h : ¬DegreeTwo (table n)) :
    ((∃ d, Dual (table n) d 0) ∧ ∀ b, ¬Primal (table n) b) ∨
      ∃ b t, Optimum (table n) b t := by
  obtain ⟨r,hr,hp⟩ := all_tables n hn
  have hq : ¬r.quad = true := fun e => h ((tightness _).mp ((exact_class r hr hp).2.1.mp e))
  have he : r.rep ∈ records.map Record.t := by
    rw [certificates.1]
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [hq]⟩,rfl⟩
  obtain ⟨c,hc,hcr⟩ := List.mem_map.mp he
  rw [← hcr] at hp
  rcases exact_law c hc with ⟨_,hd,_⟩|ho
  · obtain ⟨d,hd⟩ := npn_dual hp hd
    exact Or.inl ⟨⟨d,hd⟩,zero_bias_barrier hd⟩
  exact Or.inr ⟨_,_,npn_optimum hp ho⟩

theorem universal_centered (r : Row) (hr : r ∈ rows) (hh : r.hard = true)
    (h : NPN (table r.rep) g) :
    ∃ q a, Centered a ∧ Offset g q a ∧ cost q ≤ 14 := by
  have he : r.rep ∈ core.map Record.t := by
    rw [certificates.2.2.1]
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,hh⟩,rfl⟩
  obtain ⟨c,hc,hcr⟩ := List.mem_map.mp he
  rw [← hcr] at h
  obtain ⟨p,z,b,he⟩ := h
  obtain ⟨hm,hq,ha⟩ := decode_offset c (List.all_eq_true.mp certificates.2.2.2 _ hc)
  refine ⟨scaleQ (sign b) (pullQ p z (decode c.den c.q)),pullQ p z (decode c.den c.a),
    ?_,fun x => ?_,?_⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    intro h
    exact ha u hu (Option.map_injective p.injective h)
  · rw [he,signed_xor,scale_eval,(pull_spec ..).2,(pull_spec ..).2,
      mul_assoc,← mul_assoc (sign b),← sq,sign_square,one_mul]
    exact hm _
  rw [scale_cost,(pull_spec _ _ _ z).1,sign_abs,one_mul]; exact hq
