module
public import RhoFloor.Frontier.Track92Boards
public import RhoFloor.Frontier.Track92Masks

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype

structure Chart where
  side : ℕ
  y : ℕ
  f : ℕ
  deriving DecidableEq, Inhabited

def charts : List Chart := [
  ⟨155185187,68854031506,17052740740357449283921419307729048475553981530112⟩,
  ⟨317180997,550867829538,33499364412438821082584232926432342525723178696704⟩,
  ⟨659270281,4417644400916,39268531468782881416065316529401187527180437946368⟩,
  ⟨1016305425,10041650348196,11140783057027287977436805888425490340439895572480⟩,
  ⟨620544902,4406712615937,42741331767186596454609346528528591259588620189696⟩,
  ⟨396174666,588695873544,22503334304824743306879178625222227988405867773952⟩,
  ⟨979245266,19929724176448,37918595908700196340651399489389624865959268319232⟩,
  ⟨267524396,105835954240,31812772622898335151858598979244279198406492028928⟩,
  ⟨971580596,18966752792584,43942791059234589239932345316687780043940054433792⟩,
  ⟨1059373688,11292006154753,728069026082460041168844290465767337635019227136⟩]

def getCut (i : ℕ) := charts[i]?.getD default

structure Quartet where
  a : Chart
  b : Chart
  c : Chart
  d : Chart
  u : ℕ
  v : ℕ
  left : ℕ
  right : ℕ
  ab : ℕ
  ac : ℕ
  ad : ℕ
  bc : ℕ
  bd : ℕ
  cd : ℕ

def quartets : List Quartet := [
  ⟨getCut 0,getCut 1,getCut 2,getCut 3,30,480,5026338869760,10052677739520,2605057,17539073,135499777,37980161,277054465,604209665⟩,
  ⟨getCut 0,getCut 1,getCut 4,getCut 9,5256,10512,11279863521552,5038575534240,2605057,3981314,153403424,14991364,304398400,606388736⟩,
  ⟨getCut 0,getCut 1,getCut 5,getCut 7,36765696,25559040,7518257208,1056968640,603980696,541067924,805308112,671093424,537404050,536920721⟩,
  ⟨getCut 0,getCut 1,getCut 6,getCut 8,138739712,271187968,481051020856,3848292561344,603980696,75499276,100666184,83895080,68162314,67158793⟩,
  ⟨getCut 0,getCut 2,getCut 4,getCut 7,22052864,69861376,954433543,60131406272,276825428,301993048,805308112,402658416,268715090,268510289⟩,
  ⟨getCut 0,getCut 2,getCut 5,getCut 8,4676,18704,19003102070018,5038039697540,17539073,18685954,153690144,118038536,558440576,294200320⟩,
  ⟨getCut 0,getCut 2,getCut 6,getCut 9,168329216,554041344,488552558599,30787265105856,276825428,75499276,12586372,10503460,9442566,8463621⟩,
  ⟨getCut 0,getCut 3,getCut 4,getCut 8,143163392,540082176,481153806343,30786327642168,37750988,301993048,100666184,50341992,33835082,33691721⟩,
  ⟨getCut 0,getCut 3,getCut 5,getCut 9,286294016,201654272,3849230450695,541165882936,37750988,541067924,12586372,6310052,4728966,4331653⟩,
  ⟨getCut 0,getCut 3,getCut 6,getCut 7,8772,17544,18728760919074,11004986533908,135499777,136187906,154275872,940707856,210899200,173152256⟩,
  ⟨getCut 0,getCut 4,getCut 5,getCut 6,29,3616,5026338832457,19967647416466,3981314,18685954,136187906,77332738,542900354,303824962⟩,
  ⟨getCut 0,getCut 7,getCut 8,getCut 9,449,3586,9914969826377,19829939540626,154275872,153690144,153403424,165675044,253755432,958398512⟩,
  ⟨getCut 1,getCut 2,getCut 4,getCut 5,42500096,71630848,7633661959,60144225848,135270706,151007288,671093424,402658416,136335412,134354993⟩,
  ⟨getCut 1,getCut 2,getCut 6,getCut 7,1570,24848,19963344097810,5034273228836,37980161,306579520,48367620,575277184,121767944,173152256⟩,
  ⟨getCut 1,getCut 2,getCut 8,getCut 9,289439744,572588032,3849244901383,30793843605560,135270706,68162314,1585538,1331522,9442566,1186051⟩,
  ⟨getCut 1,getCut 3,getCut 4,getCut 6,273711104,545652736,3848305606663,30786443022272,17309866,151007288,83895080,50341992,18898988,16852009⟩,
  ⟨getCut 1,getCut 3,getCut 5,getCut 8,2594,20616,17768557089410,9080774207748,277054465,310707264,283182084,345048320,947979280,294200320⟩,
  ⟨getCut 1,getCut 3,getCut 7,getCut 9,176193536,337772544,488669970439,3908422074816,17309866,537404050,1585538,811202,4728966,599171⟩,
  ⟨getCut 1,getCut 4,getCut 7,getCut 8,27,12864,5026319733321,19003619820834,14991364,48367620,283182084,82837764,552075396,165675044⟩,
  ⟨getCut 1,getCut 5,getCut 6,getCut 9,417,12804,8951018627145,17901979844898,310707264,306579520,304398400,303824962,386138184,973340752⟩,
  ⟨getCut 2,getCut 3,getCut 4,getCut 9,3106,12356,2341101671056,1377093174560,604209665,608731776,654344712,613450496,1006666256,606388736⟩,
  ⟨getCut 2,getCut 3,getCut 5,getCut 6,571539456,336199680,30793841999928,3908420268480,2375782,136335412,10503460,6310052,18898988,2146853⟩,
  ⟨getCut 2,getCut 3,getCut 7,getCut 8,205586432,562167808,541180559416,30787382542784,2375782,268715090,1331522,811202,33835082,311875⟩,
  ⟨getCut 2,getCut 4,getCut 6,getCut 8,353,21512,1256580514889,2483767347476,608731776,575277184,558440576,542900354,552075396,944242832⟩,
  ⟨getCut 2,getCut 5,getCut 7,getCut 9,23,21632,5016540975689,11270066678036,118038536,121767944,654344712,126877960,386138184,253755432⟩,
  ⟨getCut 3,getCut 4,getCut 5,getCut 7,225,26640,10035464250441,5021363095716,613450496,345048320,210899200,77332738,82837764,126877960⟩,
  ⟨getCut 3,getCut 6,getCut 8,getCut 9,15,26880,9817068105,22054783140,940707856,947979280,1006666256,944242832,973340752,958398512⟩,
  ⟨getCut 4,getCut 5,getCut 8,getCut 9,562298880,338165760,30787382545920,3908422103040,134354993,33691721,211969,186881,4331653,1186051⟩,
  ⟨getCut 4,getCut 6,getCut 7,getCut 9,205783040,573571072,541180562944,30793843834880,16852009,268510289,211969,124417,8463621,599171⟩,
  ⟨getCut 5,getCut 6,getCut 7,getCut 8,176685056,290455552,488669999104,3849245130752,2146853,536920721,186881,124417,67158793,311875⟩]

def shared (i j : Chart) := i.y &&& j.y

def tri (a b c d : Chart) := shared a b ||| shared a c ||| shared a d

def Quartet.core (q : Quartet) := tri q.a q.b q.c q.d |||
  tri q.b q.a q.c q.d ||| shared q.c q.d

def Quartet.z (q : Quartet) := q.a.f ||| q.b.f ||| q.c.f ||| q.d.f

def Quartet.allY (q : Quartet) := q.a.y ||| q.b.y ||| q.c.y ||| q.d.y

def Quartet.members (q : Quartet) := [q.a,q.b,q.c,q.d]

def triples (q : Quartet) (w : ℕ) := q.members.map fun i => (i.f,i.y &&& w)

def inner (q : Quartet) := triples q q.core
def outer (q : Quartet) := triples q q.left ++ triples q q.right

def sortedTriples (l : List (ℕ × ℕ)) :=
  l.insertionSort (fun i j => i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 ≤ j.2)


def PairCheck (z k : ℕ) (a b : Chart) (s : ℕ) : Prop :=
  Island tutte s (z ||| a.y ||| b.y) k ∧
  sub (a.f ||| shared a b) (z ||| b.y) ∧ sub (shared a b) a.y ∧
  sub (b.f ||| shared b a) (z ||| a.y) ∧ sub (shared b a) b.y ∧
  sub a.f z ∧ sub b.f z

def MemberCheck (z k : ℕ) (a b c d : Chart) : Prop :=
  Cut tutte a.side a.y a.f 9 ∧ Pure tutte a.f 72 ∧
  sub (a.f ||| (a.y &&& k)) (z ||| k) ∧ sub (a.y &&& k) a.y ∧
  a.y &&& k = tri a b c d ∧ sub a.f z

instance decPairCheck (z k : ℕ) (a b : Chart) (s : ℕ) : Decidable (PairCheck z k a b s) := by
  unfold PairCheck; infer_instance

instance decMemberCheck (z k : ℕ) (a b c d : Chart) : Decidable (MemberCheck z k a b c d) := by
  unfold MemberCheck; infer_instance

def Good (q : Quartet) : Prop :=
  Pure tutte q.z 116 ∧
  MemberCheck q.z q.core q.a q.b q.c q.d ∧ MemberCheck q.z q.core q.b q.a q.c q.d ∧
  MemberCheck q.z q.core q.c q.a q.b q.d ∧ MemberCheck q.z q.core q.d q.a q.b q.c ∧
  PairCheck q.z q.core q.a q.b q.ab ∧ PairCheck q.z q.core q.a q.c q.ac ∧
  PairCheck q.z q.core q.a q.d q.ad ∧ PairCheck q.z q.core q.b q.c q.bc ∧
  PairCheck q.z q.core q.b q.d q.bd ∧ PairCheck q.z q.core q.c q.d q.cd ∧
  Stars tutte q.u (q.z ||| q.allY) ∧
  Stars tutte q.u (q.z ||| (q.a.y &&& q.left ||| q.b.y &&& q.left |||
    q.c.y &&& q.left ||| q.d.y &&& q.left)) ∧
  Stars tutte q.v (q.z ||| (q.a.y &&& q.right ||| q.b.y &&& q.right |||
    q.c.y &&& q.right ||| q.d.y &&& q.right))

instance decGood (q : Quartet) : Decidable (Good q) := by
  unfold Good; infer_instance

private theorem batch0 : (((quartets.drop 0).take 5).all fun q => decide (Good q)) = true := by decide +kernel
private theorem batch1 : (((quartets.drop 5).take 5).all fun q => decide (Good q)) = true := by decide +kernel
private theorem batch2 : (((quartets.drop 10).take 5).all fun q => decide (Good q)) = true := by decide +kernel
private theorem batch3 : (((quartets.drop 15).take 5).all fun q => decide (Good q)) = true := by decide +kernel
private theorem batch4 : (((quartets.drop 20).take 5).all fun q => decide (Good q)) = true := by decide +kernel
private theorem batch5 : (((quartets.drop 25).take 5).all fun q => decide (Good q)) = true := by decide +kernel

theorem board_replay : (quartets.all fun q => decide (Good q)) = true := by
  have e : quartets = ((quartets.drop 0).take 5) ++ ((quartets.drop 5).take 5) ++ ((quartets.drop 10).take 5) ++ ((quartets.drop 15).take 5) ++ ((quartets.drop 20).take 5) ++ ((quartets.drop 25).take 5) := by rfl
  rw [e]
  simp only [List.all_append, batch0, batch1, batch2, batch3, batch4, batch5, Bool.and_self]

end RhoFloor.Track92
