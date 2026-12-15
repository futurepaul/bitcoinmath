module

public import RhoFloor.Frontier.Track73Packed

@[expose] public section
namespace RhoFloor.Track73.Oracle

def affine (a : BitVec 5) : TT :=
  (if a[0] then 0xaaaa#16 else 0#16) ^^^
  (if a[1] then 0xcccc#16 else 0#16) ^^^
  (if a[2] then 0xf0f0#16 else 0#16) ^^^
  (if a[3] then 0xff00#16 else 0#16) ^^^
  (if a[4] then 0xffff#16 else 0#16)

def MCSP (f : TT) := ∃ a b c, f = affine a ^^^ (affine b &&& affine c)

def partialTest (f mask : TT) := ∃ g, MCSP g ∧ f &&& mask = g &&& mask

def par000f (f : TT) := (f[0] ^^ f[1] ^^ f[2] ^^ f[3])
def par0033 (f : TT) := (f[0] ^^ f[1] ^^ f[4] ^^ f[5])
def par0055 (f : TT) := (f[0] ^^ f[2] ^^ f[4] ^^ f[6])
def par00ff (f : TT) := (f[0] ^^ f[1] ^^ f[2] ^^ f[3]) ^^ (f[4] ^^ f[5] ^^ f[6] ^^ f[7])
def par0303 (f : TT) := (f[0] ^^ f[1] ^^ f[8] ^^ f[9])
def par0505 (f : TT) := (f[0] ^^ f[2] ^^ f[8] ^^ f[10])
def par0906 (f : TT) := (f[1] ^^ f[2] ^^ f[8] ^^ f[11])
def par0f0f (f : TT) := (f[0] ^^ f[1] ^^ f[2] ^^ f[3]) ^^ (f[8] ^^ f[9] ^^ f[10] ^^ f[11])
def par1111 (f : TT) := (f[0] ^^ f[4] ^^ f[8] ^^ f[12])
def par2112 (f : TT) := (f[1] ^^ f[4] ^^ f[8] ^^ f[13])
def par3333 (f : TT) := (f[0] ^^ f[1] ^^ f[4] ^^ f[5]) ^^ (f[8] ^^ f[9] ^^ f[12] ^^ f[13])
def par4114 (f : TT) := (f[2] ^^ f[4] ^^ f[8] ^^ f[14])
def par5555 (f : TT) := (f[0] ^^ f[2] ^^ f[4] ^^ f[6]) ^^ (f[8] ^^ f[10] ^^ f[12] ^^ f[14])
def par8117 (f : TT) := (f[0] ^^ f[1] ^^ f[2] ^^ f[4]) ^^ (f[8] ^^ f[15])
def par9669 (f : TT) := (f[0] ^^ f[3] ^^ f[5] ^^ f[6]) ^^ (f[9] ^^ f[10] ^^ f[12] ^^ f[15])

def cubes (f : TT) := par5555 f || par3333 f || par0f0f f || par00ff f || par9669 f

def pf (f : TT) := (par000f f && par1111 f) ^^ (par0033 f && par0505 f) ^^
  (par0303 f && par0055 f)

def depthTwo (f : TT) := !(cubes f || pf f)

def linPart (f : TT) : TT :=
  (if f[1] ^^ f[0] then 0xaaaa#16 else 0#16) ^^^
  (if f[2] ^^ f[0] then 0xcccc#16 else 0#16) ^^^
  (if f[4] ^^ f[0] then 0xf0f0#16 else 0#16) ^^^
  (if f[8] ^^ f[0] then 0xff00#16 else 0#16) ^^^
  (if f[0] then 65535#16 else 0#16)

def quadPart (f : TT) : TT :=
  (if par000f f then 0x8888#16 else 0#16) ^^^
  (if par0033 f then 0xa0a0#16 else 0#16) ^^^
  (if par0303 f then 0xaa00#16 else 0#16) ^^^
  (if par0055 f then 0xc0c0#16 else 0#16) ^^^
  (if par0505 f then 0xcc00#16 else 0#16) ^^^
  (if par1111 f then 0xf000#16 else 0#16)

theorem depth_sound (a b c : BitVec 5) :
    depthTwo (affine a ^^^ (affine b &&& affine c)) = true := by
  have add (f g : TT) :
      (par5555 (f ^^^ g),par3333 (f ^^^ g),par0f0f (f ^^^ g),par00ff (f ^^^ g),
       par9669 (f ^^^ g),par000f (f ^^^ g),par0033 (f ^^^ g),par0303 (f ^^^ g),
       par0055 (f ^^^ g),par0505 (f ^^^ g),par1111 (f ^^^ g)) =
      (par5555 f ^^ par5555 g,par3333 f ^^ par3333 g,par0f0f f ^^ par0f0f g,
       par00ff f ^^ par00ff g,par9669 f ^^ par9669 g,par000f f ^^ par000f g,
       par0033 f ^^ par0033 g,par0303 f ^^ par0303 g,par0055 f ^^ par0055 g,
       par0505 f ^^ par0505 g,par1111 f ^^ par1111 g) := by
    have swap (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
      revert a b c d; decide
    have four (a b c d e f g h : Bool) :
        ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f) ^^ (g ^^ h)) =
        ((a ^^ c ^^ e ^^ g) ^^ (b ^^ d ^^ f ^^ h)) := by
      revert a b c d e f g h; decide
    simp only [par5555,par3333,par0f0f,par00ff,par9669,par000f,par0033,par0303,par0055,par0505,par1111,BitVec.getElem_xor]
    simp only [four]
    simp only [Prod.mk.injEq,and_true]
    exact ⟨swap ..,swap ..,swap ..,swap ..,swap ..⟩
  have hz : ∀ a : BitVec 5, (par5555 (affine a), par3333 (affine a), par0f0f (affine a), par00ff (affine a), par9669 (affine a), par000f (affine a), par0033 (affine a), par0303 (affine a), par0055 (affine a), par0505 (affine a), par1111 (affine a)) =
      (false,false,false,false,false,false,false,false,false,false,false) := by simp only [Prod.mk.injEq]; decide +kernel
  have ht : ∀ b c : BitVec 5, depthTwo (affine b &&& affine c) = true := by decide +kernel
  have zero := hz a
  have plus := add (affine a) (affine b &&& affine c)
  simp only [Prod.mk.injEq] at zero plus
  rcases zero with ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10⟩
  rcases plus with ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩
  unfold depthTwo cubes pf
  simp only [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,
    z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,Bool.false_xor]
  exact ht b c

theorem rebuild (f : TT) (h : cubes f = false) :
    f = linPart f ^^^ quadPart f := by
  have check (x y z : Bool) (he : ((x ^^ y) && !z) = false) (hh : z = false) :
      x = y := by rw [hh] at he; cases x <;> cases y <;> simp_all
  have step (v : TT) (s : ℕ) (i : ℕ) :
      (if read s f then v else 0#16).getLsbD i = read (if v.getLsbD i then s else 0) f := by
    cases h₁ : read s f <;> cases h₂ : v.getLsbD i <;> simp [h₂,h₁,show read 0 f = false by simp [read]]
  suffices s : ∀ j : Fin 16, f.getLsbD j.val = (linPart f ^^^ quadPart f).getLsbD j.val from
    BitVec.eq_of_getLsbD_eq (fun i hi => s ⟨i,hi⟩)
  intro j
  apply check _ _ _ _ h
  unfold linPart quadPart cubes par5555 par3333 par0f0f par00ff par9669 par000f par0033 par0303 par0055 par0505 par1111
  rw [← read_lsb f]
  simp only [BitVec.getLsbD_xor,step,← read_pin,← read_xor,← read_or,← read_flip,← read_and]
  apply zero_check
  revert j
  decide +kernel

theorem lin_realize (f : TT) (d : BitVec 5) : ∃ a, affine a = linPart f ^^^ affine d := by
  refine ⟨d ^^^ ((BitVec.ofBool f[0]) ++ (BitVec.ofBool (f[8] ^^ f[0])) ++
    (BitVec.ofBool (f[4] ^^ f[0])) ++ (BitVec.ofBool (f[2] ^^ f[0])) ++
    (BitVec.ofBool (f[1] ^^ f[0]))),?_⟩
  unfold linPart
  generalize f[0] = z, f[1] = a, f[2] = b, f[4] = c, f[8] = e
  revert z a b c e d
  decide +kernel

theorem quad_cases (f : TT) (h : pf f = false) :
    quadPart f = 0x0000 ∨
    quadPart f = 0x0660 ∨
    quadPart f = 0x0aa0 ∨
    quadPart f = 0x0cc0 ∨
    quadPart f = 0x1248 ∨
    quadPart f = 0x1428 ∨
    quadPart f = 0x2288 ∨
    quadPart f = 0x2828 ∨
    quadPart f = 0x30c0 ∨
    quadPart f = 0x3c00 ∨
    quadPart f = 0x4488 ∨
    quadPart f = 0x4848 ∨
    quadPart f = 0x50a0 ∨
    quadPart f = 0x5a00 ∨
    quadPart f = 0x6060 ∨
    quadPart f = 0x6600 ∨
    quadPart f = 0x8228 ∨
    quadPart f = 0x8448 ∨
    quadPart f = 0x8888 ∨
    quadPart f = 0x8ee8 ∨
    quadPart f = 0x9060 ∨
    quadPart f = 0x9600 ∨
    quadPart f = 0xa0a0 ∨
    quadPart f = 0xaa00 ∨
    quadPart f = 0xb2e8 ∨
    quadPart f = 0xbe28 ∨
    quadPart f = 0xc0c0 ∨
    quadPart f = 0xcc00 ∨
    quadPart f = 0xd4e8 ∨
    quadPart f = 0xde48 ∨
    quadPart f = 0xe8e8 ∨
    quadPart f = 0xee88 ∨
    quadPart f = 0xf000 ∨
    quadPart f = 0xf660 ∨
    quadPart f = 0xfaa0 ∨
    quadPart f = 0xfcc0 := by
  unfold quadPart
  unfold pf at h
  generalize par000f f = a, par0033 f = b, par0303 f = c, par0055 f = d, par0505 f = e, par1111 f = g at h ⊢
  revert a b c d e g
  decide +kernel

theorem quad_realize (f : TT) (h : pf f = false) : MCSP (quadPart f) := by
  rcases quad_cases f h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact ⟨15,15,15,by decide⟩
  · exact ⟨12,15,12,by decide⟩
  · exact ⟨12,13,12,by decide⟩
  · exact ⟨12,14,12,by decide⟩
  · exact ⟨10,15,10,by decide⟩
  · exact ⟨9,15,9,by decide⟩
  · exact ⟨10,11,10,by decide⟩
  · exact ⟨6,7,6,by decide⟩
  · exact ⟨10,14,10,by decide⟩
  · exact ⟨8,14,8,by decide⟩
  · exact ⟨9,11,9,by decide⟩
  · exact ⟨5,7,5,by decide⟩
  · exact ⟨9,13,9,by decide⟩
  · exact ⟨8,13,8,by decide⟩
  · exact ⟨4,7,4,by decide⟩
  · exact ⟨8,11,8,by decide⟩
  · exact ⟨14,15,14,by decide⟩
  · exact ⟨13,15,13,by decide⟩
  · exact ⟨2,3,2,by decide⟩
  · exact ⟨12,14,13,by decide⟩
  · exact ⟨11,15,11,by decide⟩
  · exact ⟨8,15,8,by decide⟩
  · exact ⟨4,5,4,by decide⟩
  · exact ⟨8,9,8,by decide⟩
  · exact ⟨10,14,11,by decide⟩
  · exact ⟨8,14,9,by decide⟩
  · exact ⟨4,6,4,by decide⟩
  · exact ⟨8,10,8,by decide⟩
  · exact ⟨9,13,11,by decide⟩
  · exact ⟨8,13,10,by decide⟩
  · exact ⟨4,6,5,by decide⟩
  · exact ⟨8,10,9,by decide⟩
  · exact ⟨8,12,8,by decide⟩
  · exact ⟨8,12,11,by decide⟩
  · exact ⟨8,12,9,by decide⟩
  · exact ⟨8,12,10,by decide⟩

theorem depth_exact (f : TT) : depthTwo f = true ↔ MCSP f := by
  constructor
  · intro h
    have hh : cubes f = false ∧ pf f = false := by simpa [depthTwo] using h
    obtain ⟨a,b,c,ha⟩ := quad_realize f hh.2
    obtain ⟨d,hd⟩ := lin_realize f a
    refine ⟨d,b,c,?_⟩
    exact (rebuild f hh.1).trans (by rw [ha,hd,BitVec.xor_assoc])
  rintro ⟨a,b,c,rfl⟩
  exact depth_sound a b c
