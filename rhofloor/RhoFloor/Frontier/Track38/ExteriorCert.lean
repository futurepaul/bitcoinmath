module

/-!
# Track 38 Kernel Certificate: Exterior Cross-Rank Obstruction (`p = 253` & `p = 509`)

100% pure Core Lean 4 (`0` imports; pure-kernel `rfl` certificates with default recursion
and heartbeat budgets, zero `Array.getD` linear traversals). Certifies the full packed
cross-matrices `S(i, j)` for `p = 253` (`n = 8, D = 14`, rank `8`, all `255` nonzero `c` have
a `3 × 3` minor of det `1` => `MC ≥ 21`) and `p = 509` (`n = 9, D = 16`, rank `9`, all `511`
nonzero `c` have a `3 × 3` minor of det `1` => `MC ≥ 24`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace RhoFloor.Frontier.Track38.ExteriorCert

def xorTree (f : Nat → Nat) : Nat → Nat → Nat
  | 0, lo => f lo
  | d + 1, lo => Nat.xor (xorTree f d lo) (xorTree f d (Nat.add lo (Nat.shiftLeft 1 d)))

def par9 (x : Nat) : Nat :=
  let x := Nat.xor x (Nat.shiftRight x 8)
  let x := Nat.xor x (Nat.shiftRight x 4)
  Nat.land (Nat.shiftRight 0x6996 (Nat.land x 15)) 1

def det3Mod2 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Nat) : Nat :=
  let t1 := Nat.land a00 (Nat.land a11 a22)
  let t2 := Nat.land a00 (Nat.land a12 a21)
  let t3 := Nat.land a01 (Nat.land a10 a22)
  let t4 := Nat.land a01 (Nat.land a12 a20)
  let t5 := Nat.land a02 (Nat.land a10 a21)
  let t6 := Nat.land a02 (Nat.land a11 a20)
  Nat.xor (Nat.xor (Nat.xor t1 t2) (Nat.xor t3 t4)) (Nat.xor t5 t6)

def xMaskLoop (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | a + 1, x, acc =>
      let bitPos := Nat.add a 2
      let acc' := cond (Nat.beq (Nat.land (Nat.shiftRight x bitPos) 1) 0)
        (Nat.lor acc (Nat.shiftLeft 1 (Nat.mul n a))) acc
      xMaskLoop n a x acc'

def yDistLoop (n m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | b + 1, y, rowY, acc =>
      let bitPos := Nat.add b 2
      let acc' := cond (Nat.beq (Nat.land (Nat.shiftRight y bitPos) 1) 0)
        (Nat.xor acc (Nat.shiftLeft rowY (Nat.mul (Nat.mul n m) b))) acc
      yDistLoop n m b y rowY acc'

def rowYVal (p n m y : Nat) : Nat :=
  cond (Nat.blt y p)
    (let r := xorTree (fun x => cond (Nat.blt x p) (Nat.mul (Nat.mod (Nat.mul x y) p) (xMaskLoop n m x 0)) 0) n 0
     yDistLoop n m m y r 0)
    0

theorem xorTree_step (f : Nat → Nat) (d lo : Nat) :
    xorTree f (d + 1) lo = Nat.xor (xorTree f d lo) (xorTree f d (Nat.add lo (Nat.shiftLeft 1 d))) := rfl

theorem xorTree_comb2 (f : Nat → Nat) (d i0 i1 a0 a1 res : Nat)
    (h1 : Nat.add i0 (Nat.shiftLeft 1 d) = i1)
    (ha0 : xorTree f d i0 = a0) (ha1 : xorTree f d i1 = a1)
    (hres : Nat.xor a0 a1 = res) : xorTree f (d + 1) i0 = res := by
  rw [xorTree_step, h1, ha0, ha1, hres]

theorem xorTree_comb4 (f : Nat → Nat) (d i0 i1 i2 i3 a0 a1 a2 a3 res : Nat)
    (h1 : Nat.add i0 (Nat.shiftLeft 1 d) = i1)
    (h2 : Nat.add i0 (Nat.shiftLeft 1 (d + 1)) = i2)
    (h3 : Nat.add i2 (Nat.shiftLeft 1 d) = i3)
    (ha0 : xorTree f d i0 = a0) (ha1 : xorTree f d i1 = a1)
    (ha2 : xorTree f d i2 = a2) (ha3 : xorTree f d i3 = a3)
    (hres : Nat.xor (Nat.xor a0 a1) (Nat.xor a2 a3) = res) : xorTree f (d + 2) i0 = res := by
  rw [xorTree_step, h2, xorTree_step, h1, xorTree_step, h3, ha0, ha1, ha2, ha3, hres]

/-! ### Packed Kernel Certificate for `p = 253` (`n = 8, m = 6, D = 14, r = 8`) -/
def packedS253 : Nat := 0xfdc1a4f36aa0c162b3e2ef5da4b365b5c86ff3e2b56010846aefc8102abea05d6f84beec
def getS253 (a b : Nat) : Nat := Nat.land (Nat.shiftRight packedS253 (Nat.mul 8 (Nat.add (Nat.mul b 6) a))) 255
def rowY253 (y : Nat) : Nat := rowYVal 253 8 6 y
theorem cert253_c5_0 : xorTree rowY253 5 0 = 0x4b3a1c26d79e4b3a1c26d79e4b3a1c26d79ea004defe1cb27d75ad43ea2e39018aaa74fa := rfl
theorem cert253_c5_1 : xorTree rowY253 5 32 = 0xdf371e5134b9df371e5134b9000000000000f5b1a728b1011dbac8ff39593bc72e4b4370 := rfl
theorem cert253_c5_2 : xorTree rowY253 5 64 = 0xaa2b2d2e2330000000000000aa2b2d2e23307dcde20c1cd12e535ec082e4d4fc90ae4a2d := rfl
theorem cert253_c5_3 : xorTree rowY253 5 96 = 0xc3e78baaaab7000000000000000000000000017c2d755ba41e7216a16e5a4c657ecf1eea := rfl
theorem cert253_c5_4 : xorTree rowY253 5 128 = 0x8bbc5b42466c8bbc5b42466cdd2d868a1a1d67460117202c7b2f731f83f6 := rfl
theorem cert253_c5_5 : xorTree rowY253 5 160 = 0xded3ead74a160000000000004bd64bcfc914410d3bafa1601c48d6451855 := rfl
theorem cert253_c5_6 : xorTree rowY253 5 192 = 0xce1e0fff7aad678b3c3a1e3f55d7c193f1205e37e3d7afac := rfl
theorem cert253_c5_7 : xorTree rowY253 5 224 = 0x2b96f2b03774499d1ee6651b03526389e9ae := rfl
theorem cert253_c7_0 : xorTree rowY253 7 0 = 0xfdc1a4f36aa0940d0277e327e1113108f4ae2904b6afeac650ee2ddd3fc99a5f4a80634d := xorTree_comb4 rowY253 5 0 32 64 96 _ _ _ _ _ rfl rfl rfl cert253_c5_0 cert253_c5_1 cert253_c5_2 cert253_c5_3 rfl
theorem cert253_c7_1 : xorTree rowY253 7 128 = 0x556fb1950c7a45a254bd3cc1dae603cffa423a01e5cd15773a022504dda1 := xorTree_comb4 rowY253 5 128 160 192 224 _ _ _ _ _ rfl rfl rfl cert253_c5_4 cert253_c5_5 cert253_c5_6 cert253_c5_7 rfl
theorem packedS253_cert : xorTree rowY253 8 0 = packedS253 := xorTree_comb2 rowY253 7 0 128 _ _ _ rfl cert253_c7_0 cert253_c7_1 rfl
def selAPacked253 : Nat := 0x11000000
def selBPacked253 : Nat := 0x41543210
def invPacked253 : Nat := 0x8800b300a80046001e008c00f60077
def selA253 (k : Nat) : Nat := Nat.land (Nat.shiftRight selAPacked253 (Nat.mul k 4)) 15
def selB253 (k : Nat) : Nat := Nat.land (Nat.shiftRight selBPacked253 (Nat.mul k 4)) 15
def invRow253 (k : Nat) : Nat := Nat.land (Nat.shiftRight invPacked253 (Nat.mul k 16)) 65535
def combineSel253 (mask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let v := getS253 (selA253 k) (selB253 k)
      let acc' := cond (Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1) (Nat.xor acc v) acc
      combineSel253 mask k acc'
def checkInv253 : Nat → Bool
  | 0 => true
  | k + 1 => Bool.and (Nat.beq (combineSel253 (invRow253 k) 8 0) (Nat.shiftLeft 1 k)) (checkInv253 k)
def checkSelBounds253 : Nat → Bool
  | 0 => true
  | k + 1 => Bool.and (Bool.and (Nat.blt (selA253 k) 6) (Nat.blt (selB253 k) 6)) (checkSelBounds253 k)
theorem inv253_cert : checkInv253 8 = true := rfl
theorem selBounds253_cert : checkSelBounds253 8 = true := rfl
def witPacked253 : Nat := 0x44221108844221108844221108868222208884322108868b45a288442211088682222088ac22230888c22190c8442211088a42219088ac32234d18422190886422290884422110884422110888ca22b288442211088ac3223088a422190886422190886422190c8a8541a088683423488442211088442211088642219088a8221a088a822220884422110884422110888ca22c288442211088b03223088442211088842221088a4221908868341a0886422210c84422110888d341a0d064221908844221108868221a088a8221a08844221108844221108844221108844221108868222208844221108868a22a288a432210886822220884422110888c222c11864322c088a422190884422110886422190c8acb2230c844221108864222908844221108868221a0d044221108844221108844221108868222a08864221908868a22a2884422110886422290888c222b088ac3223088a42219088442211088b1a223118a422190884422110888c22190c8442211088aca22328864321908888221a088642229088642219088442211088842229088b1222348844221108844221108844221108888221a08868221a0888c22190c8442211088b0a22328844221108888221a0888432190888422210886422290888422290884422110884422110888d222348844221108844221108888222a0d088221a08868221a0d044221108844221108844221108868222a08844221108868b45a28864221908864222908844221108864322308864322b0c8442211088a42219088642221088b1a200000
def witOf253 (c : Nat) : Nat := Nat.land (Nat.shiftRight witPacked253 (Nat.mul c 18)) 262143
def checkWitOne253 (c : Nat) : Bool :=
  let w := witOf253 c
  let r0 := Nat.land w 7
  let r1 := Nat.land (Nat.shiftRight w 3) 7
  let r2 := Nat.land (Nat.shiftRight w 6) 7
  let c0 := Nat.land (Nat.shiftRight w 9) 7
  let c1 := Nat.land (Nat.shiftRight w 12) 7
  let c2 := Nat.land (Nat.shiftRight w 15) 7
  let b00 := par9 (Nat.land c (getS253 r0 c0))
  let b01 := par9 (Nat.land c (getS253 r0 c1))
  let b02 := par9 (Nat.land c (getS253 r0 c2))
  let b10 := par9 (Nat.land c (getS253 r1 c0))
  let b11 := par9 (Nat.land c (getS253 r1 c1))
  let b12 := par9 (Nat.land c (getS253 r1 c2))
  let b20 := par9 (Nat.land c (getS253 r2 c0))
  let b21 := par9 (Nat.land c (getS253 r2 c1))
  let b22 := par9 (Nat.land c (getS253 r2 c2))
  Bool.and (Nat.blt r0 6) (Bool.and (Nat.blt r1 6) (Bool.and (Nat.blt r2 6)
    (Bool.and (Nat.blt c0 6) (Bool.and (Nat.blt c1 6) (Bool.and (Nat.blt c2 6)
      (Nat.beq (det3Mod2 b00 b01 b02 b10 b11 b12 b20 b21 b22) 1))))))
def checkWitTree253 : Nat → Nat → Bool
  | 0, c => cond (Nat.beq c 0) true (checkWitOne253 c)
  | d + 1, lo => Bool.and (checkWitTree253 d lo) (checkWitTree253 d (Nat.add lo (Nat.shiftLeft 1 d)))
theorem wit253_all_cert : checkWitTree253 8 0 = true := rfl

/-! ### Packed Kernel Certificate for `p = 509` (`n = 9, m = 7, D = 16, r = 9`) -/
def packedS509 : Nat := 0x9bffaec1fba2108fffa41257f54d5142ec49ab7e0a59de307d7df9a8d2d3afdbad50a74a300595484d56753816687608c51e3bf155d9f2
def getS509 (a b : Nat) : Nat := Nat.land (Nat.shiftRight packedS509 (Nat.mul 9 (Nat.add (Nat.mul b 7) a))) 511
def rowY509 (y : Nat) : Nat := rowYVal 509 9 7 y
theorem cert509_c5_0 : xorTree rowY509 5 0 = 0x1ebd707c3719cd1b3d7ae0f86e339a367af5c1f0dc67346cf5eb83e1b8ce68d87b990274befa8c5ace22a5df1ac84091da461a0f64fae06 := rfl
theorem cert509_c5_1 : xorTree rowY509 5 32 = 0x8d54b82cce3032291aa970599c6064523552e0b338c0c8a0000000000000000c94e9b219535d8a69bf1544ea9c44463e37899c8b919f09 := rfl
theorem cert509_c5_2 : xorTree rowY509 5 64 = 0x3c0a434a9be2cd947814869537c59b280000000000000001e0521a54df166cacdbcdd3564b0ef1659fcbb28f4439e22d120b518fd88b22 := rfl
theorem cert509_c5_3 : xorTree rowY509 5 96 = 0xa943d4ca61d5f2295287a994c3abe450000000000000000000000000000000018c347f5d88614f64ae7b641a54bb35115d8389f6123f8e := rfl
theorem cert509_c5_4 : xorTree rowY509 5 128 = 0x35e4bdf9d7859bf00000000000000000d792f7e75e166fc1af25efcebc2cdf8f1fae541f6e156f5d8580ade823dc727b0a8d8964cb2813 := rfl
theorem cert509_c5_5 : xorTree rowY509 5 160 = 0x12958f8562a2be0a40000000000000004a563e158a8af82900000000000000005546995bbb3a7bc9e2b11ac547224aa29259a431250f19c := rfl
theorem cert509_c5_6 : xorTree rowY509 5 192 = 0x1411f5306e0ac1c080000000000000000000000000000000a08fa98370560e04b4b7a86f71c36cdeabbb6f71a60a80c8f2b1d239b705d39 := rfl
theorem cert509_c5_7 : xorTree rowY509 5 224 = 0x135969007a33babf40000000000000000000000000000000000000000000000089c8ef30afc8e527284ceebfda3e6b6913a93cfcf88c471 := rfl
theorem cert509_c5_8 : xorTree rowY509 5 256 = 0x16b29cff148c0975ad6539fe291812eb5aca73fc523025d73c8c4e38ab9e38392335a244fc8710f3d44bbd85225fd13 := rfl
theorem cert509_c5_9 : xorTree rowY509 5 288 = 0x258589d4bb2b2ccc4b0b13a97656599800000000000000015468680fd8f89cd0e3475a7cba6270587218faa51b13d49 := rfl
theorem cert509_c5_10 : xorTree rowY509 5 320 = 0x330ec3808efe86718000000000000000cc3b0e023bfa19c6045c4622a2a2daa70190c837d975fc041563e17da10f92d := rfl
theorem cert509_c5_11 : xorTree rowY509 5 352 = 0x1bad283b6be0d5880000000000000000000000000000000dc1853649ecf2b4c783c3cce0f39e05946abf18f4206b09 := rfl
theorem cert509_c5_12 : xorTree rowY509 5 384 = 0x3255b6455461cbb064ab6c8aa8c3977e1f8eb286f45b30c4ad1cb139d234b4f840cf590bd3f355 := rfl
theorem cert509_c5_13 : xorTree rowY509 5 416 = 0x55001514fa2d6c1800000000000000004c341f31336512e83a051f174f6b34c19340f59f0969723 := rfl
theorem cert509_c5_14 : xorTree rowY509 5 448 = 0xc6ff419720c0f2746dbcba787c22ba818b893080751efa96d72a05e1637c020 := rfl
theorem cert509_c5_15 : xorTree rowY509 5 480 = 0x346e4fb4c8201cea3980e23bedb6312b87832da17f4eabe := rfl
theorem cert509_c7_0 : xorTree rowY509 7 0 = 0x1f3ca286f459bdc27e79450de8b37b84d9a0effbefeb38e6ebeea244f53f0e1267a8039597f9af1c46c8fcf8e2042981fdc60e4041485a3 := xorTree_comb4 rowY509 5 0 32 64 96 _ _ _ _ _ rfl rfl rfl cert509_c5_0 cert509_c5_1 cert509_c5_2 cert509_c5_3 rfl
theorem cert509_c7_1 : xorTree rowY509 7 128 = 0x1683586aebe39cca8000000000000000472f116bff6b9ed5ba7df77f9b94c3fc99c33b4593d0a4c5b91e91d5b92b6624c3e9926226340c7 := xorTree_comb4 rowY509 5 128 160 192 224 _ _ _ _ _ rfl rfl rfl cert509_c5_4 cert509_c5_5 cert509_c5_6 cert509_c5_7 rfl
theorem cert509_c7_2 : xorTree rowY509 7 256 = 0x183042897e7ae90e66e2a575f4e4b7396f17dfe69ca3c10b0a033714f0b5502b9de0cc190a97cf6f59b57d2da4527e := xorTree_comb4 rowY509 5 256 288 320 352 _ _ _ _ _ rfl rfl rfl cert509_c5_8 cert509_c5_9 cert509_c5_10 cert509_c5_11 rfl
theorem cert509_c7_3 : xorTree rowY509 7 384 = 0x56254e70af6b70a3c0b5f75f8a4ccb03f41e01d5e822078fc2dd06bf4ae0b43347e5284fa864ee8 := xorTree_comb4 rowY509 5 384 416 448 480 _ _ _ _ _ rfl rfl rfl cert509_c5_12 cert509_c5_13 cert509_c5_14 cert509_c5_15 rfl
theorem packedS509_cert : xorTree rowY509 9 0 = packedS509 := xorTree_comb4 rowY509 7 0 128 256 384 _ _ _ _ _ rfl rfl rfl cert509_c7_0 cert509_c7_1 cert509_c7_2 cert509_c7_3 rfl
def selAPacked509 : Nat := 0x110000000
def selBPacked509 : Nat := 0x316543210
def invPacked509 : Nat := 0xc7003700a000ab01a3008b00b5015901b2
def selA509 (k : Nat) : Nat := Nat.land (Nat.shiftRight selAPacked509 (Nat.mul k 4)) 15
def selB509 (k : Nat) : Nat := Nat.land (Nat.shiftRight selBPacked509 (Nat.mul k 4)) 15
def invRow509 (k : Nat) : Nat := Nat.land (Nat.shiftRight invPacked509 (Nat.mul k 16)) 65535
def combineSel509 (mask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let v := getS509 (selA509 k) (selB509 k)
      let acc' := cond (Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1) (Nat.xor acc v) acc
      combineSel509 mask k acc'
def checkInv509 : Nat → Bool
  | 0 => true
  | k + 1 => Bool.and (Nat.beq (combineSel509 (invRow509 k) 9 0) (Nat.shiftLeft 1 k)) (checkInv509 k)
def checkSelBounds509 : Nat → Bool
  | 0 => true
  | k + 1 => Bool.and (Bool.and (Nat.blt (selA509 k) 7) (Nat.blt (selB509 k) 7)) (checkSelBounds509 k)
theorem inv509_cert : checkInv509 9 = true := rfl
theorem selBounds509_cert : checkSelBounds509 9 = true := rfl
def witPacked509 : Nat := 0x8422110888c222a0d0442223288442211088d5a22208844221a088642229088442219088ac221a088c4221108884222108888a211088b0441108868222b48844221908844221108844222b088ad221a08884221108844221108868222b0884422210c864221908844221a288a8222c688c8221108864222108864221108844221908888222b088aca21108844221108844223508868221a288442221088842219088442211088442221088c4221908868a21108868a232088682211088442211088442221088442219088442211088442223288442211088a43211088442211088b0a21108844221108868222228844222a088442211088842211088442211088a4221108864222108844222a2888c221108888a2320d06422110886422311084422110888cb451088a82234088442219088a422110886422210886822110888822358c844221a2d1642219088442219088682223088442211088a422110888d221a0884422230884422110884422190886822234888c221108868a211088842229088642211088cc221a0884422210886422210884422220888c323208844221108844222b288884422088a42211088a4221908864221108868a21a0888c221108844221a288c4221908864221108844221108864221108844221108844221a08888221a2884422110888ca211088442211088a42211088442211088442223288442211088442219088442219088442211088882211088c8a21a08888a2110886422210c844221908844221108864222908844222108888223228844222b088442211088842211088642231088442222288ac2211088a8a222088642211088642221088843211088442211088b0a21108844221108868222a288442222088442211088c4221108868a2220886822110884422110884422210c844221908844221108844222b28844221108844223408868221a28844222108884321908844221108844222908884221908868a21108868342c688882211088642221088642211088442219088882233088cca2110884422110884422230888d221a08884221108844221108868223308844222108864221908844221a288ac221a088842211088842221088a8a211088d022110886822234884422190884422110888422110888c222a08844222b288442211088b1a22208844221a088642231088442219088c8a211088642221088442219088442211088642221088442221088a8222228844222b088442211088442233288442211088442219088442219088442211088c8341108888a21a08864221108844221108844221a088a8221a2884422110888ca211088442211088a4221108884221908864221108868a21a088cc221108844221a28884221908864221108844221108844222908864222108844222a088d1a22a088442211088442223288d422220886432110884422110884422190886822334888c221108868a2110888422210c8642211088cc221a08844222228864221908844221908868222308844221108864321108868b45a08844222b088442211088b0a211088c8222c088442219088842211088642221088682211088882200000
def witOf509 (c : Nat) : Nat := Nat.land (Nat.shiftRight witPacked509 (Nat.mul c 18)) 262143
def checkWitOne509 (c : Nat) : Bool :=
  let w := witOf509 c
  let r0 := Nat.land w 7
  let r1 := Nat.land (Nat.shiftRight w 3) 7
  let r2 := Nat.land (Nat.shiftRight w 6) 7
  let c0 := Nat.land (Nat.shiftRight w 9) 7
  let c1 := Nat.land (Nat.shiftRight w 12) 7
  let c2 := Nat.land (Nat.shiftRight w 15) 7
  let b00 := par9 (Nat.land c (getS509 r0 c0))
  let b01 := par9 (Nat.land c (getS509 r0 c1))
  let b02 := par9 (Nat.land c (getS509 r0 c2))
  let b10 := par9 (Nat.land c (getS509 r1 c0))
  let b11 := par9 (Nat.land c (getS509 r1 c1))
  let b12 := par9 (Nat.land c (getS509 r1 c2))
  let b20 := par9 (Nat.land c (getS509 r2 c0))
  let b21 := par9 (Nat.land c (getS509 r2 c1))
  let b22 := par9 (Nat.land c (getS509 r2 c2))
  Bool.and (Nat.blt r0 7) (Bool.and (Nat.blt r1 7) (Bool.and (Nat.blt r2 7)
    (Bool.and (Nat.blt c0 7) (Bool.and (Nat.blt c1 7) (Bool.and (Nat.blt c2 7)
      (Nat.beq (det3Mod2 b00 b01 b02 b10 b11 b12 b20 b21 b22) 1))))))
def checkWitTree509 : Nat → Nat → Bool
  | 0, c => cond (Nat.beq c 0) true (checkWitOne509 c)
  | d + 1, lo => Bool.and (checkWitTree509 d lo) (checkWitTree509 d (Nat.add lo (Nat.shiftLeft 1 d)))
theorem wit509_all_cert : checkWitTree509 9 0 = true := rfl

end RhoFloor.Frontier.Track38.ExteriorCert
