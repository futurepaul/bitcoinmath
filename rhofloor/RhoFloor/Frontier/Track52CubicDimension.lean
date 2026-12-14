module

public import RhoFloor.Frontier.Track52Deficit

/-! An upper bound of fourteen by fourth differences. The initial bit mask consists of the invertible
matrices and fourteen evaluation points. Every successful step proves one more value is zero. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open Module RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track48

local notation "F" => ZMod 2
local notation "M3" => Mat48 3 3

private def unpack (x : ℕ) : M3 :=
  Matrix.of fun i j => if x.testBit (3*i.val+j.val) then 1 else 0

private lemma unpack_xor (x y : ℕ) : unpack (x ^^^ y) = unpack x + unpack y := by
  ext i j
  simp only [unpack, Matrix.of_apply, Matrix.add_apply, Nat.testBit_xor]
  cases x.testBit (3*i.val+j.val) <;> cases y.testBit (3*i.val+j.val) <;> decide

private lemma unpack_surj : Function.Surjective (fun i : Fin 512 => unpack i.val) := by
  suffices Function.Bijective (fun i : Fin 512 => unpack i.val) from this.2
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_fin,Module.card_eq_pow_finrank (K := F) (V := M3),
    ZMod.card,finrank_matrix_fin]; decide⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · let a : Fin 3 := ⟨i/3, by omega⟩
    let b : Fin 3 := ⟨i%3, by omega⟩
    have he := congrArg (fun A : M3 => A a b) h
    simp only [unpack, Matrix.of_apply, show 3*a.val+b.val = i by unfold a b; simp; omega] at he
    cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt hh),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt hh)]

private def seed : ℕ :=
  0x3c5a66665a3c003c0096aa96aa3d005a9600cc975bcc0066aacc0467ffcd046696966600f0f0005aaa5aabf000f1003c3cccccf0f000000000000400000000

private def probes : Fin 14 → ℕ :=
  ![34,136,160,258,264,272,274,276,278,280,290,336,344,392]

private lemma seed_check : ∀ a b c : Fin 8,
    let x := a.val + 8*b.val + 64*c.val
    seed.testBit x → (unpack x).det ≠ 0 ∨ ∃ i, probes i = x := by
  simp only [Matrix.det_fin_three]
  decide +kernel

private def Known (f : M3 → F) (s : ℕ) := ∀ x, s.testBit x → f (unpack x) = 0

private lemma mask_bound {s k i : ℕ} (hs : s < 2^k) (hi : s.testBit i) : i < k := by
  by_contra! he
  have h := Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) he))
  simp [hi] at h

private lemma seed_known {f : M3 → F} (hf : f ∈ singularCubics)
    (hp : ∀ i, f (unpack (probes i)) = 0) : Known f seed := by
  intro x hx
  have hx' : x < 512 := mask_bound (s := seed) (by decide +kernel) hx
  have hh := seed_check ⟨x%8,by omega⟩ ⟨x/8%8,by omega⟩ ⟨x/64,by omega⟩
  change seed.testBit (x%8+8*(x/8%8)+64*(x/64)) → _ at hh
  simp only [show x%8+8*(x/8%8)+64*(x/64)=x by omega] at hh
  rcases hh hx with hd|⟨i,rfl⟩
  · by_contra hn
    have hr := hf.2 _ hn
    rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin] at hr
    omega
  · exact hp i

/-- Every vertex must be known, except optionally the base vertex. -/
private def covered (s : ℕ) : Bool → ℕ → List ℕ → Bool
  | skip, x, [] => skip || s.testBit x
  | skip, x, a::l => covered s false (x ^^^ a) l && covered s skip x l

private def diff (f : M3 → F) : List ℕ → M3 → F
  | [] => f
  | a::l => f2Deriv (unpack a) (diff f l)

private lemma covered_sound {f : M3 → F} {s : ℕ} (hs : Known f s)
    (skip : Bool) (x : ℕ) (l : List ℕ) (h : covered s skip x l) :
    diff f l (unpack x) = if skip then f (unpack x) else 0 := by
  induction l generalizing x skip with
  | nil =>
    cases skip
    · exact hs _ h
    · rfl
  | cons a l ih =>
    rw [covered,Bool.and_eq_true] at h
    rw [diff,f2Deriv,← unpack_xor,ih _ _ h.1,ih _ _ h.2]
    simp

private abbrev Flat := ℕ × ℕ × ℕ × ℕ × ℕ

private def extend (s : ℕ) (p : Flat) : ℕ :=
  let (x,a,b,c,d) := p
  if covered s true x [a,b,c,d] then s ||| 2^x else s

private lemma extend_known {f : M3 → F} (hf : IsDegLe 3 f) {s : ℕ}
    (hs : Known f s) (p : Flat) : Known f (extend s p) := by
  rcases p with ⟨x,a,b,c,d⟩
  change Known f (if covered s true x [a,b,c,d] then s ||| 2^x else s)
  split
  · rename_i h
    have he : diff f [a,b,c,d] (unpack x) = 0 :=
      hf ![unpack a,unpack b,unpack c,unpack d] (unpack x)
    rw [covered_sound hs _ _ _ h,ite_eq_left rfl] at he
    intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hi
    rcases hi with hh|rfl
    · exact hs _ hh
    · exact he
  · exact hs

private lemma propagate {f : M3 → F} (hf : IsDegLe 3 f) {s : ℕ}
    (hs : Known f s) (l : List Flat) : Known f (l.foldl extend s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons p l ih => exact ih (extend_known hf hs p)

/-- Each record gives a base point and four directions, all in row-major binary. -/
private def block0 : List Flat := [
    (388,483,357,142,149), (88,445,361,338,208), (194,148,154,183,326), (108,155,505,131,356),
    (400,378,60,268,271), (52,465,22,320,206), (352,54,130,49,89), (43,9,133,65,371),
    (386,502,128,484,365), (218,45,469,53,448), (101,131,137,501,373), (240,364,196,511,378),
    (61,9,487,64,131), (166,240,309,454,201), (104,270,207,201,219), (222,59,256,319,441),
    (67,392,119,382,151), (364,397,304,390,52), (221,178,177,49,56), (178,1,321,62,216),
    (422,221,273,448,212), (389,288,135,142,502), (81,220,339,206,227), (44,24,195,441,487),
    (304,391,386,217,440), (453,487,361,504,199), (134,164,170,437,341), (495,216,323,330,242),
    (176,291,423,430,195), (297,186,453,325,131)]

private def block1 : List Flat := [
    (22,250,64,216,295), (381,72,212,71,183), (416,332,438,58,261), (20,146,431,331,400),
    (53,488,511,65,315), (308,265,475,79,466), (238,30,197,258,73), (323,248,23,256,353),
    (12,173,433,24,362), (262,480,447,438,132), (135,80,322,439,126), (119,292,66,91,486),
    (296,266,137,437,195), (30,284,504,496,65), (471,213,199,206,357), (452,204,14,355,16),
    (357,99,361,315,187), (332,41,401,489,3), (59,447,45,64,139), (198,267,410,153,467),
    (418,113,511,430,138), (150,499,313,448,304), (371,191,78,7,209), (237,357,464,177,330),
    (245,51,279,284,115), (193,455,457,227,435), (414,463,63,500,320), (243,10,36,39,388),
    (289,228,368,439,42), (257,127,412,100,435)]

private def block2 : List Flat := [
    (293,443,315,455,370), (51,187,242,150,419), (180,487,120,24,295), (57,433,459,142,350),
    (16,220,210,433,451), (29,472,329,177,209), (42,147,478,118,261), (17,438,504,98,157),
    (413,203,478,490,256), (25,42,132,380,405), (464,366,332,57,73), (424,117,49,74,341),
    (131,460,146,312,40), (353,463,466,290,192), (232,369,131,132,376), (493,243,177,178,252),
    (294,163,465,472,497), (224,44,143,454,157), (399,401,105,466,376), (223,80,81,274,380),
    (488,26,142,282,257), (350,363,170,35,106), (2,401,283,127,440), (33,188,127,159,260),
    (68,130,153,448,186), (105,179,216,491,447), (368,300,145,508,63), (360,154,128,98,262),
    (295,1,468,310,108), (10,170,78,82,449)]

private def block3 : List Flat := [
    (487,438,98,474,405), (90,478,424,111,140), (376,486,338,292,119), (8,465,99,380,430),
    (184,331,165,111,381), (367,3,265,457,184), (6,501,123,191,99), (97,105,475,22,374),
    (153,172,78,221,338), (216,257,311,177,128), (287,384,134,510,369), (322,81,481,453,477),
    (429,507,390,454,154), (139,376,92,118,283), (333,439,144,448,292), (168,37,439,271,14),
    (268,485,462,227,210), (192,53,243,24,381), (38,418,78,44,292), (112,405,376,128,470),
    (21,146,25,126,292), (77,83,128,313,107), (385,252,347,46,142), (89,388,172,123,236),
    (324,289,248,217,52), (9,28,472,453,228), (35,130,364,380,430), (316,447,386,407,393),
    (329,168,335,428,37), (14,228,264,336,187)]

private def block4 : List Flat := [
    (56,411,158,408,209), (127,125,97,157,365), (349,96,118,315,4), (327,234,112,224,4),
    (210,55,131,48,139), (170,112,447,168,259), (326,10,41,18,82), (456,452,419,98,219),
    (373,475,289,320,184), (427,22,88,283,455), (5,404,48,60,211), (120,64,244,41,328),
    (48,288,489,149,465), (480,20,242,19,72), (200,75,56,441,471), (211,213,62,217,320),
    (328,398,167,7,337), (433,48,34,68,221), (362,267,309,426,281), (195,202,484,254,326),
    (265,15,16,504,452), (39,327,285,339,135), (387,56,183,468,462), (175,77,402,146,260),
    (325,415,82,359,220), (62,56,342,425,415), (439,164,469,52,443), (138,310,386,340,54),
    (457,367,354,1,482), (510,498,45,344,86)]

private def block5 : List Flat := [
    (79,163,187,67,266), (432,321,129,380,146), (4,97,398,277,38), (228,190,458,178,142),
    (406,510,264,226,449), (189,426,510,154,283), (227,311,214,231,477), (363,509,219,16,450),
    (502,309,16,263,142), (186,167,489,498,73), (447,385,73,233,309), (248,309,481,403,241),
    (46,287,282,194,73), (408,475,438,303,312), (252,376,158,308,447), (66,370,490,344,487),
    (118,16,85,222,211), (47,80,158,199,165), (144,373,122,377,227), (199,24,389,63,384),
    (13,241,448,320,38), (437,146,151,281,80), (301,321,48,160,129), (269,411,283,120,230),
    (448,34,38,262,457), (146,458,269,364,490), (128,157,31,106,446), (24,303,265,338,289),
    (462,249,472,258,433), (40,376,101,190,106)]

private def block6 : List Flat := [
    (430,393,183,35,70), (130,27,387,425,455), (155,478,417,392,116), (129,451,383,479,502),
    (451,509,411,135,429), (246,169,62,174,139), (45,472,29,247,493), (310,120,306,108,159),
    (64,286,460,103,241), (209,445,441,376,451), (0,227,229,417,233), (41,471,476,442,366),
    (497,318,271,76,303), (75,90,482,497,339), (55,401,484,174,22), (109,331,162,271,83),
    (306,444,3,189,109), (191,338,167,69,104), (404,346,73,98,451), (398,1,486,428,164),
    (37,150,440,338,237), (365,365,294,442,165), (132,85,307,312,402), (384,10,28,189,414),
    (182,357,486,262,78), (292,262,276,187,190), (261,12,63,105,373), (366,410,170,335,157),
    (151,246,500,340,349), (343,310,460,166,306)]

private def block7 : List Flat := [
    (251,235,321,68,503), (196,51,390,473,328), (483,209,95,304,161), (411,138,263,101,145),
    (60,346,248,162,335), (69,428,132,215,399), (507,332,83,237,74), (508,10,506,63,415),
    (463,5,394,492,425), (259,224,175,398,415), (3,110,430,160,335), (147,312,291,484,348),
    (26,23,70,77,350), (347,321,102,76,405), (203,386,309,451,199), (32,236,457,426,429),
    (82,117,454,90,220), (78,473,134,190,161), (100,441,277,465,22), (466,98,11,224,455),
    (31,403,447,347,241), (284,445,157,351,464), (7,322,279,97,86), (490,56,389,199,468),
    (63,314,257,446,367), (511,205,434,40,319), (220,168,239,310,373), (197,376,288,223,242),
    (455,186,275,241,150), (434,63,226,129,346)]

private def block8 : List Flat := [
    (436,284,6,267,129), (23,29,267,151,82), (148,245,33,254,391), (76,469,318,106,234),
    (133,235,21,120,206), (235,489,47,412,167), (91,79,335,165,431), (58,407,315,335,154),
    (383,381,132,439,194), (154,278,6,153,429), (391,32,172,369,77), (320,107,140,383,440),
    (356,27,495,381,256), (504,127,143,111,60), (149,162,7,179,456), (475,378,95,146,396),
    (71,450,251,109,235), (469,182,157,124,475), (173,439,31,381,184), (137,493,219,364,388),
    (50,5,130,9,2), (315,430,74,445,384), (19,456,166,481,398), (263,481,35,385,483),
    (506,373,469,348,188), (11,371,79,195,322), (505,132,346,95,209), (145,465,137,238,450),
    (374,508,193,505,321), (438,196,78,330,200)]

private def block9 : List Flat := [
    (440,125,16,254,61), (260,235,138,380,175), (312,59,456,277,441), (321,468,237,377,292),
    (393,229,204,29,441), (435,69,313,259,70), (255,433,111,176,266), (126,6,345,274,185),
    (162,260,108,394,59), (72,5,448,281,299), (27,150,1,251,298), (28,337,357,495,33),
    (283,320,88,72,279), (476,289,488,432,118), (54,50,161,231,68), (361,278,70,319,253),
    (402,166,312,387,214), (164,153,57,479,102), (509,142,412,477,48), (288,168,508,180,251),
    (219,320,480,492,289), (454,149,141,334,230), (208,186,226,207,73), (202,329,409,155,38),
    (83,334,407,360,442), (446,292,156,16,435), (300,47,150,481,266), (1,171,361,406,4),
    (18,139,240,242,311), (341,4,73,277,333)]

private def block10 : List Flat := [
    (319,156,483,191,411), (73,148,40,262,125), (338,150,347,373,290), (15,297,498,1,484),
    (441,375,497,244,327), (70,356,218,62,51), (231,11,285,169,224), (121,282,311,345,223),
    (503,418,200,180,332), (449,127,367,137,495), (479,251,369,264,360), (256,11,166,324,202),
    (291,203,253,196,239), (472,44,497,454,509), (450,373,232,381,247), (49,445,344,388,457),
    (96,356,327,326,46), (217,382,301,53,390), (74,47,480,185,19), (65,226,26,261,472),
    (378,177,321,194,39), (420,454,509,363,246), (496,439,259,255,196), (152,204,410,372,497),
    (484,161,441,142,147), (201,77,111,255,315), (113,390,77,407,46), (36,7,400,325,327),
    (390,125,302,139,108), (80,312,484,444,379)]

private def certificate : List Flat :=
  [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10].flatten

private lemma complete_mask : certificate.foldl extend seed = 2^512-1 := by
  decide +kernel

private def restrict14 : singularCubics →ₗ[F] (Fin 14 → F) where
  toFun f i := f.val (unpack (probes i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma restrict14_inj : Function.Injective restrict14 := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f h
  have hs := seed_known f.property (fun i => congrFun h i)
  have he := propagate f.property.1 hs certificate
  rw [complete_mask] at he
  apply Subtype.ext
  funext A
  obtain ⟨x,rfl⟩ := unpack_surj A
  exact he x.val (by rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact x.isLt)

theorem indicator_gap_332_exact :
    finrank F (rowColSpan 3 2) = 13 ∧ finrank F singularCubics = 14 ∧
    rowColSpan 3 2 < singularCubics := by
  have h := LinearMap.finrank_le_finrank_of_injective restrict14_inj
  rw [Module.finrank_pi,Fintype.card_fin] at h
  exact ⟨indicator_gap_332.1,le_antisymm h indicator_gap_332.2.1,indicator_gap_332.2.2⟩
