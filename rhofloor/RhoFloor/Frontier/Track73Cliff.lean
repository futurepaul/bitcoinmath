module

public import RhoFloor.Frontier.Track73Oracle
public import RhoFloor.Frontier.Track73Checker

@[expose] public section
namespace RhoFloor.Track73.Oracle

def hard : TT := 0x6ac0

theorem negative : ¬MCSP hard := by rw [← depth_exact]; decide

theorem hard_bent : Atlas.bent hard.toNat = true := by decide +kernel


def light : ℕ → ℕ → ℕ
  | 0, a => if a ≤ 8 then allBits else 0
  | n+1, a => (pin n &&& light n (a+1)) ||| (flip (pin n) &&& light n a)

theorem read_light (m : TT) (n a : ℕ) :
    read (light n a) m = decide (m.cpopNatRec n a ≤ 8) := by
  induction n generalizing a with
  | zero =>
    rw [light,BitVec.cpopNatRec_zero_self]
    split
    · next h => rw [read_full,decide_eq_true h]
    next h => rw [zero_check m rfl,decide_eq_false h]
  | succ n ih =>
    rw [light,read_or,read_and,read_and,read_flip,read_lsb,ih,ih,BitVec.cpopNatRec_succ]
    cases m.getLsbD n <;> simp

theorem small (m : TT) (hm : m.cpop ≤ 8) : read (light 16 0) m = true := by
  have hb (n : ℕ) : m.cpopNatRec n 0 ≤ n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [BitVec.cpopNatRec_succ,BitVec.cpopNatRec_eq]
      cases m.getLsbD n <;> simp <;> omega
  rw [read_light,decide_eq_true_eq]
  have e : m.cpop.toNat = m.cpopNatRec 16 0 :=
    Nat.mod_eq_of_lt ((hb 16).trans_lt (by decide : 16 < 2^16))
  rw [← e]
  exact hm

/-- Column of masks missing every coordinate where a correction is nonzero. -/
def misses (d : TT) (is : List ℕ) :=
  is.foldr (fun i a => if d.getLsbD i then flip (pin i) &&& a else a) allBits

theorem misses_sound (d m : TT) (is : List ℕ) (h : read (misses d is) m = true) :
    ∀ i ∈ is, (m.getLsbD i && d.getLsbD i) = false := by
  induction is with
  | nil => simp
  | cons j js ih =>
    change read (if d.getLsbD j then flip (pin j) &&& misses d js else misses d js) m = true at h
    cases he : d.getLsbD j
    · simp only [he,Bool.false_eq_true,↓reduceIte] at h
      exact List.forall_mem_cons.mpr ⟨by simp [he],ih h⟩
    simp only [he,↓reduceIte,read_and,read_flip,read_lsb,Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨by have h₀ := h.1; cases h₁ : m.getLsbD j <;> simp [h₁] at h₀ ⊢,ih h.2⟩

def covered (ds : List TT) : ℕ := ds.foldr (fun d a => misses d (List.range 16) ||| a) 0

theorem completion (m : TT) (ds : List TT) (hd : ds.all (fun d => depthTwo (hard ^^^ d)) = true)
    (h : read (covered ds) m = true) : partialTest hard m := by
  induction ds with
  | nil => simp [covered,read] at h
  | cons d ds ih =>
    change read (misses d (List.range 16) ||| covered ds) m = true at h
    rw [read_or,Bool.or_eq_true] at h
    rw [List.all_cons,Bool.and_eq_true] at hd
    rcases h with he|he
    · refine ⟨_,(depth_exact _).mp hd.1,BitVec.eq_of_getLsbD_eq ?_⟩
      intro i hi
      have e := misses_sound _ _ _ he i (List.mem_range.mpr hi)
      rw [BitVec.getLsbD_and,BitVec.getLsbD_and,BitVec.getLsbD_xor]
      cases hm : m.getLsbD i <;> cases hd' : d.getLsbD i <;> simp [hm,hd'] at e ⊢
    exact ih hd.2 he

def delta0 : List TT := [0x0055, 0x005a, 0x0066, 0x0069, 0x0096, 0x0099, 0x00a5, 0x00aa, 0x0303, 0x030c, 0x0330, 0x03c0, 0x0550, 0x05a0, 0x0606, 0x0609, 0x0906, 0x0909]

def delta1 : List TT := [0x0a50, 0x0aa0, 0x0c03, 0x0c0c, 0x0c30, 0x0cc0, 0x1144, 0x1188, 0x1212, 0x1221, 0x1441, 0x1482, 0x1818, 0x1824, 0x2112, 0x2121, 0x2244, 0x2288]

def delta2 : List TT := [0x2418, 0x2424, 0x2841, 0x2882, 0x3003, 0x300c, 0x3030, 0x30c0, 0x4114, 0x4128, 0x4242, 0x4281, 0x4411, 0x4422, 0x4848, 0x4884, 0x5005, 0x500a]

def delta3 : List TT := [0x5500, 0x5a00, 0x6060, 0x6090, 0x6600, 0x6900, 0x8142, 0x8181, 0x8214, 0x8228, 0x8448, 0x8484, 0x8811, 0x8822, 0x9060, 0x9090, 0x9600, 0x9900]

def delta4 : List TT := [0xa005, 0xa00a, 0xa500, 0xc003, 0xc00c, 0xc030, 0x0359, 0x0365, 0x036a, 0x0395, 0x039a, 0x03a6, 0x0536, 0x0539, 0x05c6, 0x05c9, 0x0653, 0x065c]

def delta5 : List TT := [0x06a3, 0x06ac, 0x0953, 0x095c, 0x09a3, 0x09ac, 0x0a36, 0x0a39, 0x0ac6, 0x0ac9, 0x0c56, 0x0c65, 0x0c6a, 0x0c95, 0x0c9a, 0x0ca9, 0x111e, 0x112d]

def delta6 : List TT := [0x11d2, 0x11e1, 0x1247, 0x1274, 0x128b, 0x12b8, 0x141b, 0x1427, 0x14d8, 0x14e4, 0x1742, 0x1781, 0x184d, 0x1871, 0x188e, 0x18b2, 0x1b14, 0x1b28]

def delta7 : List TT := [0x1d48, 0x1d84, 0x1e11, 0x1e22, 0x2147, 0x2174, 0x218b, 0x21b8, 0x221e, 0x222d, 0x22d2, 0x22e1, 0x244d, 0x2471, 0x248e, 0x24b2, 0x2714, 0x2728]

def delta8 : List TT := [0x281b, 0x2827, 0x28d8, 0x28e4, 0x2b42, 0x2b81, 0x2d11, 0x2d22, 0x2e48, 0x2e84, 0x3056, 0x3059, 0x306a, 0x3095, 0x30a6, 0x30a9, 0x3560, 0x3590]

def delta9 : List TT := [0x3605, 0x360a, 0x414e, 0x4172, 0x418d, 0x41b1, 0x4217, 0x422b, 0x42d4, 0x42e8, 0x444b, 0x4478, 0x4487, 0x44b4, 0x4712, 0x4721, 0x481d, 0x482e]

def delta10 : List TT := [0x48d1, 0x48e2, 0x4b44, 0x4b88, 0x4d18, 0x4d24, 0x4e41, 0x4e82, 0x5063, 0x506c, 0x5093, 0x509c, 0x5306, 0x5309, 0x560c, 0x5630, 0x5903, 0x5930]

def delta11 : List TT := [0x5c06, 0x5c09, 0x6035, 0x603a, 0x60c5, 0x60ca, 0x6350, 0x63a0, 0x6503, 0x650c, 0x6a03, 0x6a0c, 0x6c50, 0x6ca0, 0x7118, 0x7124, 0x7241, 0x7282]

def delta12 : List TT := [0x7412, 0x7421, 0x7844, 0x7888, 0x8117, 0x812b, 0x81d4, 0x81e8, 0x824e, 0x8272, 0x828d, 0x82b1, 0x841d, 0x842e, 0x84d1, 0x84e2, 0x8744, 0x8788]

def delta13 : List TT := [0x884b, 0x8878, 0x8887, 0x88b4, 0x8b12, 0x8b21, 0x8d41, 0x8d82, 0x8e18, 0x8e24, 0x9035, 0x903a, 0x90c5, 0x90ca, 0x9350, 0x93a0, 0x9503, 0x950c]

def delta14 : List TT := [0x9a03, 0x9a0c, 0x9c50, 0x9ca0, 0xa063, 0xa06c, 0xa093, 0xa09c, 0xa306, 0xa309, 0xa603, 0xa630, 0xa90c, 0xa930, 0xac06, 0xac09, 0xb141, 0xb182]

def delta15 : List TT := [0xb218, 0xb224, 0xb444, 0xb488, 0xb812, 0xb821, 0xc056, 0xc059, 0xc065, 0xc09a, 0xc0a6, 0xc0a9, 0xc560, 0xc590, 0xc605, 0xc60a, 0xd148, 0xd184]

def delta16 : List TT := [0xd211, 0xd222, 0xd442, 0xd481, 0xd814, 0xd828]

def corrections := [delta0, delta1, delta2, delta3, delta4, delta5, delta6, delta7, delta8, delta9, delta10, delta11, delta12, delta13, delta14, delta15, delta16].flatten

theorem lower (m : TT) (hm : m.cpop ≤ 8) : partialTest hard m := by
  have he : light 16 0 &&& covered corrections = light 16 0 := by decide +kernel
  have ok : corrections.all (fun d => depthTwo (hard ^^^ d)) = true := by decide +kernel
  apply completion m _ ok
  have eq := congrArg (fun v => read v m) he
  simpa [read_and,small m hm] using eq
