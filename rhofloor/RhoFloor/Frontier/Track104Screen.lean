module
public import RhoFloor.Frontier.Track104Unroll
public import RhoFloor.Frontier.Track104Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {X Y : Type} {p : Ports X} {q : Ports Y} {s : ℕ}

theorem circuit_restrict (u : Y → X) (w : Wiring p q u) (f : X → Bit) (small : circuit s X p f) :
    circuit s Y q (f ∘ u) := by
  induction s generalizing X Y with
  | zero => exact w f small
  | succ s ih =>
    obtain ⟨a,b,op,g,ha,hb,hg,e⟩ := small
    refine ⟨a ∘ u,b ∘ u,op,g ∘ Prod.map u id,w _ ha,w _ hb,ih _ ?_ g hg,fun y => e (u y)⟩
    rintro _ (⟨c,hc,rfl⟩|⟨i,rfl⟩)
    · exact .inl ⟨_,w c hc,rfl⟩
    · exact .inr ⟨i,rfl⟩

theorem restrict_padded {d N : ℕ} (h : d ≤ N) (f : Bits d → Bit)
    (small : circuit s _ (inputs N) (padded h f)) : circuit s _ (inputs d) f := by
  let u (x : Bits d) (i : Fin N) := if a : i.val < d then x ⟨i.val,a⟩ else 0
  have w : Wiring (inputs N) (inputs d) u := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact .inl rfl
    by_cases a : i.val < d
    · exact .inr ⟨⟨i.val,a⟩,by ext; simp [u,a]⟩
    · exact .inl (by ext; simp [u,a])
  have eq : padded h f ∘ u = f := funext (pin_padding h f)
  exact eq ▸ circuit_restrict u w _ small

-- One uniform list algorithm and a row verifier supply the data and cost
-- functions below. Query formation and answer handling are charged to query.
theorem screening_transfer (d b make query : ℕ → ℕ) (fit : ∀ n, d n ≤ n)
    (U : ∀ n, Bits (b n) → Bits (d n) → Bit) (L : ∀ n, List (Bits (d n) → Bit))
    (c t a : ℕ) (lists : ∀ n, (L n).length ≤ 2^(c*n))
    (gen : ∀ n, make n ≤ 2^(t*n)) (ask : ∀ n, query n ≤ 2^(t*n))
    (np : ∀ n, b n + 2^(d n) * (budget n+1) ≤ (2^(d n)+1)^a)
    (complete : ∀ n f s, s ≤ budget n → circuit s _ (inputs (d n)) f → ∃ z, U n z = f)
    (hitsIO : ∀ m, ∃ n ≥ m, ∃ f ∈ L n, ¬∃ z, U n z = f) :
    ∃ language : ∀ n, Bits n → Bit,
      (∀ n, language n = padded (fit n) (screen (U n) (L n)) ∧
        (L n).length * (make n+query n) ≤ 2^((c+t)*n+1) ∧
        b n + 2^(d n) * (budget n+1) ≤ (2^(d n)+1)^a ∧
        ∀ f, (∃ z, U n z = f) ↔ ∃ z, ∀ x, U n z x = f x) ∧
      ∀ ε : ℝ, ε < 1/10 → ∀ C : ℝ, ∀ m : ℕ, ∃ n ≥ m,
        ∀ s, circuit s _ (inputs n) (language n) →
          budget n < s ∧ C*(n : ℝ)^((1:ℝ)+ε) < (s : ℝ) := by
  refine ⟨fun n => padded (fit n) (screen (U n) (L n)),
    fun n => ⟨rfl,oracle_clock c t n _ _ _ (lists n) (gen n) (ask n),np n,image_certificate _⟩,?_⟩
  intro ε small C m
  obtain ⟨k,hk⟩ := power_slack ε C small
  obtain ⟨n,hn,hit⟩ := hitsIO (max m k)
  refine ⟨n,(le_max_left ..).trans hn,?_⟩
  intro s prog
  have lower : budget n < s := by
    by_contra! bound
    exact (screened _ _ hit).2 (complete n _ _ bound (restrict_padded (fit n) _ prog))
  exact ⟨lower,(hk n ((le_max_right ..).trans hn)).trans_lt (by exact_mod_cast lower)⟩

abbrev OneGate := Fin 3 × Fin 3 × (Bit → Bit → Bit)

def gateTable (z : OneGate) (x : Bits 3) := z.2.2 (x z.1) (x z.2.1)
def conjunction (x : Bits 3) := ∏ i, x i

theorem screened_gate :
    let L := [gateTable (0,1,(·+·)),gateTable (1,1,(·*·)),conjunction]
    screen gateTable L = conjunction ∧
      ∀ z, padded (by decide : 3 ≤ 7) (gateTable z) ≠ padded (by decide : 3 ≤ 7) conjunction := by
  intro L
  have ne (z : OneGate) : gateTable z ≠ conjunction := by
    obtain ⟨i,hi,hj⟩ := (show ∀ a b : Fin 3, ∃ i, a ≠ i ∧ b ≠ i by decide) z.1 z.2.1
    intro h
    have h1 := congrFun h (fun _ => 1)
    have h2 := congrFun h (fun j => if j = i then 0 else 1)
    simp [gateTable,conjunction] at h1
    have zero : conjunction (fun j => if j = i then 0 else 1) = 0 :=
      prod_eq_zero (mem_univ i) (by simp)
    rw [zero] at h2
    simp [gateTable,hi,hj,h1] at h2
  have z := screened gateTable L ⟨conjunction,by simp [L],by simpa using ne⟩
  constructor
  · rcases List.mem_cons.mp z.1 with e|h
    · exact (z.2 ⟨_,e.symm⟩).elim
    rcases List.mem_cons.mp h with e|h
    · exact (z.2 ⟨_,e.symm⟩).elim
    exact List.mem_singleton.mp h
  · intro z h
    apply ne z
    ext x
    have u := pin_padding (by decide : 3 ≤ 7) (gateTable z) x
    rw [h,pin_padding] at u
    exact u.symm

end RhoFloor.Track104
