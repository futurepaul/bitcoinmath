module
public import RhoFloor.Frontier.Track107Extension

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {J I : Type} [Fintype J] [Fintype I] {p r : ℕ} {F : Type} [Field F] [Fintype F]

-- A multiquadratic correction is kept in factored form, with both factors
-- multilinear combinations of literal products.
def quad (w : Tape r → F) (v : Tape r → Tape r → F) (x : Fin r → F) :=
  ∑ i, w i * multi (v i) x * indicatorPoly i x

theorem algebraic_stage (partition : Fin (2^(r-p)) × Tape p ≃ Tape r)
    (points : I → Fin r → F) (old : Tape r → Bool) (bits : J → Tape p → Bool)
    (room : Fintype.card I + Fintype.card J < 2^(r-p)) :
    ∃ (key : J ↪ Fin (2^(r-p))) (new : Tape r → Bool)
      (w : Tape r → F) (v : Tape r → Tape r → F),
      (∀ i, quad w v (points i) = 0) ∧
      (∀ i, (if old i then (1:F) else 0) + quad w v (boolPoint i) = if new i then 1 else 0) ∧
      (∀ j x, new (partition (key j,x)) = bits j x) := by
  obtain ⟨S,le,toggle⟩ := simultaneous_toggle points
  let bad := S.map partition.symm.toEmbedding
  have count : #bad ≤ Fintype.card I := by simpa [bad] using le
  obtain ⟨key,A,ok,hA⟩ := storage_stage r p _ bad count room (fun i x => old (partition (i,x))) bits
  let new (i : Tape r) := A (partition.symm i).1 (partition.symm i).2
  let w (i : Tape r) := (if new i then (1:F) else 0) - if old i then 1 else 0
  have fixed (i) (hi : i ∈ S) : new i = old i := by
    have h := ok (partition.symm i).1 (partition.symm i).2 (mem_map_of_mem partition.symm.toEmbedding hi)
    simpa [new] using h
  obtain ⟨v,zero,val⟩ := toggle w (fun i hi => by simp [w,fixed i hi])
  refine ⟨key,new,w,v,zero,fun i => ?_,fun j x => by simp [new,hA]⟩
  have e : quad w v (boolPoint i) = w i := val i
  rw [e]; unfold w; abel

-- Direct Boolean storage is tagged separately from message witnesses.
theorem store_and_hide {b M s d : ℕ} (stretch : b < M)
    (old : Fin (2^(s-(d+1))) → Tape M)
    (U : (Fin (2^(s-(d+1))) → Tape M) → Tape b → Tape M)
    (oneGate : ∀ A i, ∃ c, U A c = A i)
    (printed : Finset (Tape M)) (bad : Finset (Fin (2^(s-(d+1))) × Fin M))
    (room : #bad + printed.card < 2^(s-(d+1)))
    (frozen : Finset (Tape (2*s))) (fresh : #frozen < 2^(2*s)) :
    ∃ A, ∃ msg : Fin M → Tape (2*s) → Bool, ∃ y : Tape M, (∀ i x, (i,x) ∈ bad → A i x = old i x) ∧
      (∀ z ∈ printed, ∃ c, U A c = z) ∧ y ∉ printed ∧ (¬∃ c, U A c = y) ∧
      (∀ i z, z ∈ frozen → msg i z = false) ∧
      ∀ i, (∃ z : Tape (2*s), msg i z = true) ↔ y i = true := by
  obtain ⟨key,A,stable,hit⟩ := storage_stage s (d+1) #bad bad le_rfl
    (J := ↥printed) (by simpa using room) old (fun z => z.val)
  have easy (z) (hz : z ∈ printed) : ∃ c, U A c = z := by
    obtain ⟨c,h⟩ := oneGate A (key ⟨z,hz⟩)
    exact ⟨c,h.trans (hit ⟨z,hz⟩)⟩
  obtain ⟨msg,zero,y,miss,hard,recover⟩ :=
    parallel_separation stretch (U A) printed easy frozen fresh
  exact ⟨A,msg,y,stable,easy,miss,hard,zero,recover⟩

theorem hidden_example :
    ∃ msg : Fin 2 → Tape 4 → Bool,
      (∀ i, msg i (fun _ => false) = false) ∧
      ∀ i, (∃ z, msg i z = true) ↔ i = 1 := by
  obtain ⟨msg,h,p⟩ := hidden_message ({fun _ => false} : Finset (Tape 4))
    (by rw [tape_count]; decide) (fun i : Fin 2 => decide (i = 1))
  exact ⟨msg,fun i => h _ _ (mem_singleton_self _),fun i => by simpa using p i⟩

theorem forcing_example :
    ∃ b T, agrees (fun a : Bool → Bool => a) ∅ (fun _ => false) b ∧ #T ≤ 1 ∧
      ∀ c, agrees (fun a : Bool → Bool => a) T b c →
        ((∃ i, c i = true) ↔ ∃ i, b i = true) := by
  obtain ⟨b,T,h,_,le,ok⟩ := force_one (fun a : Bool → Bool => a) ∅ (fun _ => false)
    (fun a => ∃ i, a i = true) 1 (by
      rintro a ⟨i,hi⟩
      exact ⟨{i},by simp,fun c hc => ⟨i,(hc i (mem_singleton_self _)).symm.trans hi⟩⟩)
  exact ⟨b,T,h,by simpa using le,ok⟩

end RhoFloor.Track107
