module

public import RhoFloor.Frontier.Track73Oracle

@[expose] public section
namespace RhoFloor.Track73.Oracle

/-- Five padded hyperplanes and seven polar tests, each observing nine places. -/
def masks : List TT := [0xd555, 0xb333, 0x8f0f, 0x80ff, 0xd669, 0x037f, 0x057f, 0x097f, 0x117f, 0x217f, 0x417f, 0x817f]

def cover (f : TT) := ∀ m ∈ masks, partialTest f m

theorem widths : masks.length = 12 ∧ masks.all (fun m => m.cpop == 9) = true := by
  decide +kernel

def gate0 (f : TT) := !par5555 f
def gate1 (f : TT) := !par3333 f
def gate2 (f : TT) := !par0f0f f
def gate3 (f : TT) := !par00ff f
def gate4 (f : TT) := !par9669 f
def gate5 (f : TT) := !(!par000f f && !par0033 f && par0055 f && par0303 f)
def gate6 (f : TT) := !(!par000f f && par0033 f && !par0055 f && par0505 f)
def gate7 (f : TT) := !(!par000f f && par0033 f && par0055 f && par0906 f)
def gate8 (f : TT) := !(par000f f && !par0033 f && !par0055 f && par1111 f)
def gate9 (f : TT) := !(par000f f && !par0033 f && par0055 f && par2112 f)
def gate10 (f : TT) := !(par000f f && par0033 f && !par0055 f && par4114 f)
def gate11 (f : TT) := !(par000f f && par0033 f && par0055 f && !par8117 f)

def gates (x : TT) := gate0 x &&
  gate1 x &&
  gate2 x &&
  gate3 x &&
  gate4 x &&
  gate5 x &&
  gate6 x &&
  gate7 x &&
  gate8 x &&
  gate9 x &&
  gate10 x &&
  gate11 x

theorem gate_check (x : TT) : gates x = depthTwo x := by
  unfold gates depthTwo cubes pf
  unfold gate0 gate1 gate2 gate3 gate4 gate5 gate6 gate7 gate8 gate9 gate10 gate11
  unfold par000f par0033 par0055 par00ff par0303 par0505 par0906 par0f0f par1111 par2112 par3333 par4114 par5555 par8117 par9669
  simp only [← read_pin,← read_xor,← read_and,← read_or,← read_flip]
  apply eq_check
  decide +kernel

theorem mask0 (x : TT) : gate0 (x &&& 0xd555) = gate0 x := by
  unfold gate0 par5555
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0xd555 : TT)[0] = true by decide,
    show (0xd555 : TT)[2] = true by decide,
    show (0xd555 : TT)[4] = true by decide,
    show (0xd555 : TT)[6] = true by decide,
    show (0xd555 : TT)[8] = true by decide,
    show (0xd555 : TT)[10] = true by decide,
    show (0xd555 : TT)[12] = true by decide,
    show (0xd555 : TT)[14] = true by decide]

theorem mask1 (x : TT) : gate1 (x &&& 0xb333) = gate1 x := by
  unfold gate1 par3333
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0xb333 : TT)[0] = true by decide,
    show (0xb333 : TT)[1] = true by decide,
    show (0xb333 : TT)[4] = true by decide,
    show (0xb333 : TT)[5] = true by decide,
    show (0xb333 : TT)[8] = true by decide,
    show (0xb333 : TT)[9] = true by decide,
    show (0xb333 : TT)[12] = true by decide,
    show (0xb333 : TT)[13] = true by decide]

theorem mask2 (x : TT) : gate2 (x &&& 0x8f0f) = gate2 x := by
  unfold gate2 par0f0f
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x8f0f : TT)[0] = true by decide,
    show (0x8f0f : TT)[1] = true by decide,
    show (0x8f0f : TT)[2] = true by decide,
    show (0x8f0f : TT)[3] = true by decide,
    show (0x8f0f : TT)[8] = true by decide,
    show (0x8f0f : TT)[9] = true by decide,
    show (0x8f0f : TT)[10] = true by decide,
    show (0x8f0f : TT)[11] = true by decide]

theorem mask3 (x : TT) : gate3 (x &&& 0x80ff) = gate3 x := by
  unfold gate3 par00ff
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x80ff : TT)[0] = true by decide,
    show (0x80ff : TT)[1] = true by decide,
    show (0x80ff : TT)[2] = true by decide,
    show (0x80ff : TT)[3] = true by decide,
    show (0x80ff : TT)[4] = true by decide,
    show (0x80ff : TT)[5] = true by decide,
    show (0x80ff : TT)[6] = true by decide,
    show (0x80ff : TT)[7] = true by decide]

theorem mask4 (x : TT) : gate4 (x &&& 0xd669) = gate4 x := by
  unfold gate4 par9669
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0xd669 : TT)[0] = true by decide,
    show (0xd669 : TT)[3] = true by decide,
    show (0xd669 : TT)[5] = true by decide,
    show (0xd669 : TT)[6] = true by decide,
    show (0xd669 : TT)[9] = true by decide,
    show (0xd669 : TT)[10] = true by decide,
    show (0xd669 : TT)[12] = true by decide,
    show (0xd669 : TT)[15] = true by decide]

theorem mask5 (x : TT) : gate5 (x &&& 0x037f) = gate5 x := by
  unfold gate5 par000f par0033 par0055 par0303
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x037f : TT)[0] = true by decide,
    show (0x037f : TT)[1] = true by decide,
    show (0x037f : TT)[2] = true by decide,
    show (0x037f : TT)[3] = true by decide,
    show (0x037f : TT)[4] = true by decide,
    show (0x037f : TT)[5] = true by decide,
    show (0x037f : TT)[6] = true by decide,
    show (0x037f : TT)[8] = true by decide,
    show (0x037f : TT)[9] = true by decide]

theorem mask6 (x : TT) : gate6 (x &&& 0x057f) = gate6 x := by
  unfold gate6 par000f par0033 par0055 par0505
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x057f : TT)[0] = true by decide,
    show (0x057f : TT)[1] = true by decide,
    show (0x057f : TT)[2] = true by decide,
    show (0x057f : TT)[3] = true by decide,
    show (0x057f : TT)[4] = true by decide,
    show (0x057f : TT)[5] = true by decide,
    show (0x057f : TT)[6] = true by decide,
    show (0x057f : TT)[8] = true by decide,
    show (0x057f : TT)[10] = true by decide]

theorem mask7 (x : TT) : gate7 (x &&& 0x097f) = gate7 x := by
  unfold gate7 par000f par0033 par0055 par0906
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x097f : TT)[0] = true by decide,
    show (0x097f : TT)[1] = true by decide,
    show (0x097f : TT)[2] = true by decide,
    show (0x097f : TT)[3] = true by decide,
    show (0x097f : TT)[4] = true by decide,
    show (0x097f : TT)[5] = true by decide,
    show (0x097f : TT)[6] = true by decide,
    show (0x097f : TT)[8] = true by decide,
    show (0x097f : TT)[11] = true by decide]

theorem mask8 (x : TT) : gate8 (x &&& 0x117f) = gate8 x := by
  unfold gate8 par000f par0033 par0055 par1111
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x117f : TT)[0] = true by decide,
    show (0x117f : TT)[1] = true by decide,
    show (0x117f : TT)[2] = true by decide,
    show (0x117f : TT)[3] = true by decide,
    show (0x117f : TT)[4] = true by decide,
    show (0x117f : TT)[5] = true by decide,
    show (0x117f : TT)[6] = true by decide,
    show (0x117f : TT)[8] = true by decide,
    show (0x117f : TT)[12] = true by decide]

theorem mask9 (x : TT) : gate9 (x &&& 0x217f) = gate9 x := by
  unfold gate9 par000f par0033 par0055 par2112
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x217f : TT)[0] = true by decide,
    show (0x217f : TT)[1] = true by decide,
    show (0x217f : TT)[2] = true by decide,
    show (0x217f : TT)[3] = true by decide,
    show (0x217f : TT)[4] = true by decide,
    show (0x217f : TT)[5] = true by decide,
    show (0x217f : TT)[6] = true by decide,
    show (0x217f : TT)[8] = true by decide,
    show (0x217f : TT)[13] = true by decide]

theorem mask10 (x : TT) : gate10 (x &&& 0x417f) = gate10 x := by
  unfold gate10 par000f par0033 par0055 par4114
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x417f : TT)[0] = true by decide,
    show (0x417f : TT)[1] = true by decide,
    show (0x417f : TT)[2] = true by decide,
    show (0x417f : TT)[3] = true by decide,
    show (0x417f : TT)[4] = true by decide,
    show (0x417f : TT)[5] = true by decide,
    show (0x417f : TT)[6] = true by decide,
    show (0x417f : TT)[8] = true by decide,
    show (0x417f : TT)[14] = true by decide]

theorem mask11 (x : TT) : gate11 (x &&& 0x817f) = gate11 x := by
  unfold gate11 par000f par0033 par0055 par8117
  simp only [BitVec.getElem_and,Bool.and_true,
    show (0x817f : TT)[0] = true by decide,
    show (0x817f : TT)[1] = true by decide,
    show (0x817f : TT)[2] = true by decide,
    show (0x817f : TT)[3] = true by decide,
    show (0x817f : TT)[4] = true by decide,
    show (0x817f : TT)[5] = true by decide,
    show (0x817f : TT)[6] = true by decide,
    show (0x817f : TT)[8] = true by decide,
    show (0x817f : TT)[15] = true by decide]


theorem cover_exact (f : TT) : cover f ↔ MCSP f := by
  refine ⟨fun h => (depth_exact f).mp ?_, fun h m _ => ⟨f,h,rfl⟩⟩
  have pass (m : TT) (hm : m ∈ masks) (p : TT → Bool)
      (hp : ∀ x, p (x &&& m) = p x) (hg : ∀ x, gates x = true → p x = true) : p f = true := by
    obtain ⟨g,hmc,he⟩ := h m hm
    rw [← hp f,he,hp]
    exact hg _ ((gate_check g).trans ((depth_exact g).mpr hmc))
  rw [← gate_check]
  simp only [gates,Bool.and_eq_true]
  repeat' apply And.intro
  · apply pass 0xd555 (by decide) gate0 mask0
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.1.1.1.1.1.1.1
  · apply pass 0xb333 (by decide) gate1 mask1
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.1.1.1.1.1.1.2
  · apply pass 0x8f0f (by decide) gate2 mask2
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.1.1.1.1.1.2
  · apply pass 0x80ff (by decide) gate3 mask3
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.1.1.1.1.2
  · apply pass 0xd669 (by decide) gate4 mask4
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.1.1.1.2
  · apply pass 0x037f (by decide) gate5 mask5
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.1.1.2
  · apply pass 0x057f (by decide) gate6 mask6
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.1.2
  · apply pass 0x097f (by decide) gate7 mask7
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.1.2
  · apply pass 0x117f (by decide) gate8 mask8
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.1.2
  · apply pass 0x217f (by decide) gate9 mask9
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.1.2
  · apply pass 0x417f (by decide) gate10 mask10
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.1.2
  · apply pass 0x817f (by decide) gate11 mask11
    intro x hx
    simp only [gates,Bool.and_eq_true] at hx
    exact hx.2
