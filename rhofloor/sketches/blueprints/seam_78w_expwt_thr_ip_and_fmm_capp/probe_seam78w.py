"""Seam 78W v2 exact rational probe."""
from collections import Counter as Ct
from fractions import Fraction as F
from itertools import combinations as cb, combinations_with_replacement as cwr, product as pr
from math import factorial as fc

R,Z=range,F(0)
def sgn(x): return 1 if x>=0 else -1
def chk(t,g,e):
 if g!=e: raise RuntimeError(f"{t}:{g!r}!={e!r}")
def same(a,b):
 if (type(a),a)!=(type(b),b): raise RuntimeError(f"same:{a!r}!={b!r}")
 return True
def rec(log,t,g,e): same(g,e); chk("dup "+t,t in log,False); log[t]=g
def le(t,a,b): d=b-a; chk(t,abs(d),d)
def lt(t,a,b): d=b-a; chk((t,0),d==0,False); chk(t,abs(d),d)
def pb(k): return tuple(pr((0,1),repeat=k))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def th(c,b,i,j): return sum(c[d][i]==b[d][j]!=0 for d in R(len(c)))
P4,R4,R8,R16=pb(4),R(4),R(8),R(16)

def best_mse(its,deg):
 n=deg+1; m=[[sum(p*(x**(i+j)) for x,p in its) for j in R(n)]+[sum(p*sgn(x)*(x**i) for x,p in its)] for i in R(n)]
 for c in R(n):
  pv=next(r for r in R(c,n) if m[r][c]!=0); m[c],m[pv]=m[pv],m[c]; iv=F(1,m[c][c]); m[c]=[v*iv for v in m[c]]
  for r in R(n):
   if r!=c and m[r][c]!=0: f=m[r][c]; m[r]=[m[r][j]-f*m[c][j] for j in R(n+1)]
 co=[m[i][n] for i in R(n)]
 return sum(p*(sum(co[i]*(x**i) for i in R(n))-sgn(x))**2 for x,p in its)

def pdm(mat):
 n,a,ps=len(mat),[list(r) for r in mat],[]
 for k in R(n):
  p=a[k][k]; lt(("pd",k),Z,p); ps.append(p)
  for i in R(k+1,n):
   f=a[i][k]/p
   for j in R(k,n): a[i][j]-=f*a[k][j]
 return tuple(ps)

def pkr(k,r):
 t0,t1=[1],[0,1]
 for _ in R(2,k+1):
  t2=[0]*(len(t1)+1)
  for i,c in enumerate(t1): t2[i+1]+=2*c
  for i,c in enumerate(t0): t2[i]-=c
  t0,t1=t1,t2
 chk("tk0",t1[0],0); bs,kn=t1[1:],[1]
 for _ in R(2*r):
  o=[0]*(len(kn)+len(bs)-1)
  for i,x in enumerate(kn):
   for j,y in enumerate(bs): o[i+j]+=x*y
  kn=o
 ikr=sum(F(c,j+1) for j,c in enumerate(kn))
 return ikr,tuple([Z]+[F(c,j+1)/ikr for j,c in enumerate(kn)])

def pe(cs,z):
 a=Z
 for c in reversed(cs): a=a*z+c
 return a

def mtr_t(al,be,D):
 c,b,nd=[[0]*len(al) for _ in R(D)],[[0]*len(be) for _ in R(D)],[(list(R(len(al))),list(R(len(be))))]
 for d in R(D):
  nx,nid=[],1
  for xs,ys in nd:
   mv=sorted(al[x] for x in xs)[(len(xs)-1)//2]; yl=[y for y in ys if -be[y]<=mv]
   if yl:
    for x in xs:
     if al[x]>=mv: c[d][x]=nid
    for y in yl: b[d][y]=nid
    nid+=1
   xl,xg=[x for x in xs if al[x]<mv],[x for x in xs if al[x]>mv]
   if xl: nx.append((xl,[y for y in ys if -be[y]<mv]))
   if xg: nx.append((xg,[y for y in ys if -be[y]>mv]))
  nd=nx
 return tuple(map(tuple,c)),tuple(map(tuple,b)),sum(len(xs)*len(ys) for xs,ys in nd)

def ftr(al,be,D):
 fs,nd=[],[(list(R(len(al))),list(R(len(be))))]
 for _ in R(D):
  nx,r1,r0=[],[],[]
  for xs,ys in nd:
   if not ys: continue
   mv=sorted(al[x] for x in xs)[(len(xs)-1)//2]; yl,yg=[y for y in ys if -be[y]<=mv],[y for y in ys if -be[y]>mv]
   if yl: r1.append(([x for x in xs if al[x]>=mv],yl))
   if yg: r0.append(([x for x in xs if al[x]<=mv],yg))
   xl,xg=[x for x in xs if al[x]<mv],[x for x in xs if al[x]>mv]
   if xl: nx.append((xl,yl))
   if xg: nx.append((xg,yg))
  fs.append((1,r1)); fs.append((0,r0)); nd=nx
 return tuple(fs),tuple(nd)

def sdm(v,u): q=-((u-2*v)//(2*u)); return q,v-q*u

def mst(A,B,p,cnt):
 cnt[0]+=1; n=len(A)
 if n<=16: return [[sum(A[i][k]*B[k][j] for k in R(n))%p for j in R(n)] for i in R(n)]
 m=n//2; sp=lambda X:([r[:m] for r in X[:m]],[r[m:] for r in X[:m]],[r[:m] for r in X[m:]],[r[m:] for r in X[m:]])
 ad=lambda X,Y,s=1:[[(X[i][j]+s*Y[i][j])%p for j in R(m)] for i in R(m)]
 a1,a2,a3,a4=sp(A); b1,b2,b3,b4=sp(B)
 m1,m2,m3,m4=mst(ad(a1,a4),ad(b1,b4),p,cnt),mst(ad(a3,a4),b1,p,cnt),mst(a1,ad(b2,b4,-1),p,cnt),mst(a4,ad(b3,b1,-1),p,cnt)
 m5,m6,m7=mst(ad(a1,a2),b4,p,cnt),mst(ad(a3,a1,-1),ad(b1,b2),p,cnt),mst(ad(a2,a4,-1),ad(b3,b4),p,cnt)
 c1,c2,c3,c4=ad(ad(m1,m4),ad(m7,m5,-1)),ad(m3,m5),ad(m2,m4),ad(ad(m1,m2,-1),ad(m3,m6))
 return [c1[i]+c2[i] for i in R(m)]+[c3[i]+c4[i] for i in R(m)]

def mtg(gs,D,P=P4): return [mtr_t([dot(a,x)-t for x in P],[dot(b,y) for y in P],D) for a,b,t in gs]
def mtr(gs,ws,w0,P=P4): return F(sum(sgn(w0+sum(ws[g]*(dot(gs[g][0],x)+dot(gs[g][1],y)>=gs[g][2]) for g in R(len(gs)))) for x in P for y in P),len(P)**2)
def evz(ts,ws,w0,n): return [w0+sum(ws[g]*th(ts[g][0],ts[g][1],i,j) for g in R(len(ts))) for i in R(n) for j in R(n)]
def evp(cs,zs): return sum(pe(cs,z) for z in zs)/len(zs),sum(1-pe(cs,z)**2 for z in zs)/len(zs)

def loop1(log):
 bsl=4*(175**2)-2*(216**2); lt("bsl",0,bsl); errs,ikrs,l1s,wl2s={},{},{},{}
 for k,r in ((3,1),(3,2),(5,2),(5,3)):
  ikr,cs=pkr(k,r); K=2*r*(k-1)+1; chk(("dg",k,r),len(cs)-1,K)
  chk(("p1",k,r),(pe(cs,Z),pe(cs,F(1)),pe(cs,F(-1))),(Z,F(1),F(-1)))
  lt(("ik",k,r),F(k**(4*r-2)),4*r*ikr*ikr); l1=sum(abs(c) for c in cs); lt(("l1",k,r),l1,F(6**(r*k)))
  wl2=sum(abs(c)*(2**j) for j,c in enumerate(cs)); le(("w2",k,r),wl2,F(5**K,2))
  eh=F(1)-pe(cs,F(1,2)); le(("eh",k,r),eh,F(2)/((F(k,2))**(2*r-1)))
  ps=pe(cs,F(1,16)); le(("ln",k,r),ps*ps,F(4*r*k*k,256))
  errs[(k,r)],ikrs[(k,r)],l1s[(k,r)],wl2s[(k,r)]=eh,ikr,l1,wl2
 rat=errs[(3,1)]/errs[(5,3)]; lt("r8",F(800),rat)
 rec(log,"thm11_pkr_exact_and_bounds",
  (bsl,ikrs[(3,1)],ikrs[(3,2)],errs[(3,1)],errs[(3,2)],errs[(5,2)],l1s[(3,2)],wl2s[(3,1)],int(rat)),
  (29188,F(21,5),F(8987,315),F(1,7),F(41,817),F(116041,40256066),F(168827,8987),F(922,21),810))

 bal=sum(x+2*y>=5 for x in R4 for y in R4); chk("bal",bal,8)
 gmse=tuple(best_mse([(2*t+1,F(1,2*m)) for t in R(-m,m)],p) for p,m in ((1,2),(2,4),(3,4)))
 pmse,pvars=[],[]
 for J in (3,4):
  dist={x:F(1,4) for x in (-3,-1,1,3)}
  for j in R(1,J+1):
   pj,nd=F(1,8**j),{}
   for s,prb in dist.items():
    chk(("od",J,j),s&1,1); nd[s]=nd.get(s,Z)+prb*(1-pj); nd[s+(1<<j)]=nd.get(s+(1<<j),Z)+prb*pj
   dist=nd
  its=list(dist.items()); mu=sum(p*s for s,p in its); vr=sum(p*s*s for s,p in its)-mu*mu
  lt(("vr",J),vr,F(6)); pvars.append(vr); m3=best_mse(its,3); lt(("m3",J),F(6,35),m3); pmse.append(m3)
 lt("m4",F(1,5),pmse[1]); lt("vi",pvars[0],pvars[1]); lt("mi",pmse[0],pmse[1])
 L4,p4s=1024,F(1,1<<20); e4s=(1-p4s)+p4s*((1+L4)**4); lt("e4s",F(L4*L4),e4s); l1t=L4*p4s; lt("l1t",l1t,F(1,512))
 rec(log,"thm11_pareto_wall_and_l1_pruning",(bal,gmse,tuple(pvars),tuple(pmse),l1t,e4s),
  (8,(F(1,5),F(5,21),F(9,77)),(F(23791,4096),F(384751,65536)),
  (F(39545240805963818872065,205090685571652057563136),
   F(30600254952942758589089880828770258475,144180138990559226910779160094004215808)),
  F(1,1024),F(269485825,256)))
 return (int(rat),gmse[1],l1t)

def loop2(log):
 wh=tuple(1<<(5-i) for i in R(6)); v2h=tuple(sum(w*w for w in wh[i:]) for i in R(6))
 for i in R(6): lt(("hh",i),v2h[i],4*wh[i]*wh[i])
 for a in R(3): lt(("ge",a),2*(sum(wh[2*b] for b in R(a+1,3))+F(1,4)),F(wh[2*a]))
 w0h=F(-43,2); hhe=tuple(F(sum(sgn(w0h+sum(wh[i]*b[i] for i in R(6)))!=sgn(w0h+sum(wh[i]*b[i] for i in R(K0))+F(sum(wh[K0:]),2)) for b in pb(6)),64) for K0 in (1,2,3,5))
 wr=(1000,500,2,2,2,2); v2r=tuple(sum(w*w for w in wr[i:]) for i in R(6)); kcr=next(i+1 for i in R(6) if 4*wr[i]*wr[i]<=v2r[i])
 wt,s2t=sum(wr[kcr-1:]),F(sum(w*w for w in wr[kcr-1:]),4); rt2=F(wt*wt)/s2t
 rec(log,"thm12_servedio_crit_index",(v2h[0],v2r[0],hhe,kcr,wt,s2t,rt2),(1365,1250016,(F(5,32),F(3,32),F(1,32),Z),3,8,F(4),F(16)))

 chk("sdm",(sdm(3,6),sdm(F(1,2),1),sdm(F(-1,2),1)),((0,3),(0,F(1,2)),(-1,F(1,2)))); U,Wg=(36,6,1),(7,1,0)
 fr=(F(1,2),Z,F(-1,4),F(1,2))
 Ax,By=[dot((23,-17,11,-5),x)-9+fr[i&3] for i,x in enumerate(P4)],[dot((-19,13,-7,29),y)+4+fr[j&3] for j,y in enumerate(P4)]
 g3=(((2,1,-1,1),(1,-1,2,1),3),((1,-2,2,1),(-1,2,1,-1),2),((-1,2,1,2),(2,1,-1,1),3))
 dm=[[[1 if dot(a,x)+dot(b,y)>=t else -1 for y in P4] for x in P4] for a,b,t in g3]; me,tc,trm=0,[0,0],[0,0,0]
 for ix in R16:
  for iy in R16:
   ft,v,fcv,rAp,rBp=sgn(Ax[ix]+By[iy]+36*dm[0][ix][iy]+6*dm[1][ix][iy]+dm[2][ix][iy]),{0:1,-1:0,1:0},0,Ax[ix],By[iy]
   for t in R(3):
    Ut,Wt=U[t],Wg[t]; qAt,rAt=sdm(rAp,Ut); qBt,rBt=sdm(rBp,Ut)
    chk(("rm",t),(rAt,rBt),(sdm(Ax[ix],Ut)[1],sdm(By[iy],Ut)[1])); nv,rt={-1:0,0:0,1:0},rAt+rBt
    for kp,act in v.items():
     if not act: continue
     Qt=qAt+qBt+(kp*(U[t-1]//Ut) if t>0 else 0)+dm[t][ix][iy]
     if t==2: rq=1 if rt<0 else (0 if rt<1 else -1); fcv+=1 if Qt>=rq else -1; trm[rq+1]+=1
     elif Qt==1 and rt<=-Ut+Wt: nv[1]+=1; tc[t]+=1
     elif Qt==0 and -Wt<=rt<=Wt: nv[0]+=1; tc[t]+=1
     elif Qt==-1 and rt>=Ut-Wt: nv[-1]+=1; tc[t]+=1
     else: bsg=(1 if Qt>=2 else -1) if rt<=-Ut+Wt else ((1 if Qt>=1 else -1) if rt<=Wt else (1 if Qt>=0 else -1)); chk("5b",bsg,sgn(Qt*Ut+rt)); fcv+=bsg
    v,rAp,rBp=nv,rAt,rBt
   me+=(fcv!=ft)
 _,cs32=pkr(3,2); ssum=Z
 for i in R(-8,9):
  for j in R(-8,i+1):
   a,b=pe(cs32,F(i,8)),pe(cs32,F(j,8)); lhs=abs((a+b)/2)+(a-b)/2; chk(("ss",i,j),lhs,max(a,-b)); le(("s1",i,j),lhs,F(1)); ssum+=lhs
 ls=[0]*4
 for u0 in (0,1):
  for x in P4:
   for y in P4:
    pf=0
    for t in R4:
     pf+=(4**(3-t))*((x[t]+y[t]>=1)+(x[t]+y[t]+u0>=2)-x[t]-y[t])
     if not u0: chk("u0",pf,0)
     if abs(pf)<=sum(2*(4**(3-u)) for u in R(t+1,4)): ls[t]+=1
 for t in R4: le(("lk",t),256,ls[t])
 b10=[sgn(-111+100*(g1+(1-g1))+10*(g2+(1-g2))+(u3+v3)) for g1,g2,u3,v3 in P4]
 npe=min(F(sum(s!=c for s in b10),16) for c in (-1,1)); chk("b10",(100>88,10>8,npe),(True,True,F(1,4)))
 rec(log,"thm12_multitier_markov_and_lock",(me,tuple(tc),tuple(trm),ssum,tuple(ls),npe),(0,(21,5),(1,3,1),F(20948777277,147243008),(384,320,288,272),F(1,4)))
 return (kcr,me,tuple(ls))

def loop3(log):
 _,cs31=pkr(3,1); _,cs32=pkr(3,2); _,cs52=pkr(5,2); t32,t52,l1c,e32s=F(1,24),F(1,40),0,Z
 for ui in R(-16,17):
  u=F(ui,16); pu=pe(cs32,u)
  for zi in R(-16,17): z=F(zi,16); le(("l1",ui,zi),abs(pu-sgn(z)),F(8,3)*(1-pu*pu)+F(2)*abs(u-z)/t32); l1c+=1
 for u in (Z,F(1,4),F(1,2),F(3,4),F(1),F(3,2),F(2),F(-1,2),F(-2)):
  pu=pe(cs32,u); p2=pu*pu; ev=(1-p2)+2*(u**12)*(2+p2); le(("e3",u),abs(pu-sgn(u)),ev); e32s+=ev
 gs3=(((3,2,-1,1),(2,-1,3,1),4),((1,-2,3,2),(-1,3,2,-1),3),((-2,3,1,2),(3,1,-2,2),4))
 ws3,w03,ts3=(F(1,3),)*3,F(-1,2),mtg(gs3,3); zt3,mt3,bt3=evz(ts3,ws3,w03,16),mtr(gs3,ws3,w03),sum(t[2] for t in ts3)
 mu31,q31=evp(cs31,[z/2 for z in zt3]); mu32,q32=evp(cs32,[z/2 for z in zt3]); et31,et32=q31+F(2*bt3,256),q32+F(2*bt3,256)
 le("s31",abs(mu31-mt3),et31); le("s32",abs(mu32-mt3),et32); lt("ie",et32,et31); lt("ir",abs(mu32-mt3),abs(mu31-mt3))
 P5,gs5=pb(5),(((3,2,-1,1,2),(2,-1,3,1,-1),5),((1,-2,3,2,-1),(-1,3,2,-1,2),4),((-2,3,1,2,1),(3,1,-2,2,-1),5))
 ts5=mtg(gs5,4,P5); bw5=sum(F(2,3)*F(ts5[g][2],1024) for g in R(3))
 zt5,mt5=evz(ts5,(F(2,3),)*3,F(-1),32),mtr(gs5,(F(2,3),)*3,F(-1),P5)
 mu52,q52=evp(cs52,zt5); et52=F(8,3)*q52+F(2)*bw5/t52; le("s52",abs(mu52-mt5),et52); lt("lt5",et52,F(1,2))
 rec(log,"thm21_l1_soundness_and_pkr_capp",(l1c,e32s,bw5,mt5,mu32,et31,et32,et52),
  (1089,F(183036419366335286540703295269,355213367785686040576),F(1,384),F(1,8),
  F(3819882217859,23185473011712),F(118931228179,126414618624),
  F(34409348823746623065271,38886440883740271968256),F(1395438385840014962299058795899,4003884588978206684368407588528)))

 gs8=gs3+(((2,1,2,-1),(1,2,-1,2),4),((1,3,-1,2),(2,1,1,-1),4),((-1,2,3,1),(1,-1,2,3),3),((2,-1,2,1),(2,2,-1,1),3),((1,1,1,2),(1,1,2,1),4))
 rw=tuple(F(a,b) for a,b in ((1,3),(-1,5),(2,7),(-1,9),(3,5),(-2,7),(1,5),(1,3)))
 ws8,w08=tuple(w/sum(abs(v) for v in rw) for w in rw),F(-1,5); sg8,q8,ts8=tuple(sgn(w) for w in ws8),tuple(abs(w) for w in ws8),mtg(gs8,3)
 def pj(t1,t2):
  c1,b1,_=t1; c2,b2,_=t2; tot=0
  for d1 in R(3):
   for d2 in R(3):
    kx,ky=Ct((c1[d1][i],c2[d2][i]) for i in R16 if c1[d1][i]*c2[d2][i]),Ct((b1[d1][j],b2[d2][j]) for j in R16)
    tot+=sum(vx*ky[k] for k,vx in kx.items())
  return F(tot,256)
 G=[[sg8[a]*sg8[b]*pj(ts8[a],ts8[b]) for b in R8] for a in R8]
 hv8=[[[th(ts8[g][0],ts8[g][1],i,j) for j in R16] for i in R16] for g in R8]
 for a in R8:
  for b in R8: chk(("gr",a,b),G[a][b],F(sum(sg8[a]*hv8[a][i][j]*sg8[b]*hv8[b][i][j] for i in R16 for j in R16),256))
 Gq,mt8,bw8,fe,fs,fm=[sum(G[a][b]*q8[b] for b in R8) for a in R8],mtr(gs8,ws8,w08),sum(q8[g]*F(ts8[g][2],256) for g in R8)/2,[],[],[]
 for sm in (2,3):
  mf,ch,sG=sm*sm,[],[Z]*8
  for t in R(1,mf+1):
   ba=min(R8,key=lambda a:(G[a][a]+2*sG[a]-2*t*Gq[a],a)); ch.append(ba)
   for a in R8: sG[a]+=G[a][ba]
  hq=[F(ch.count(a),mf) for a in R8]; dq=[hq[a]-q8[a] for a in R8]; eta=F(1,4)*sum(dq[a]*G[a][b]*dq[b] for a in R8 for b in R8)
  bf=F(sum(((sum(ws8[g]*hv8[g][i][j] for g in R8)-sum(sg8[g]*hq[g]*hv8[g][i][j] for g in R8))/2)**2 for i in R16 for j in R16),256)
  chk(("fe",mf),eta,bf); lt(("f0",mf),Z,eta); le(("fb",mf),eta,F(1,4*mf))
  zm=[(w08+sum(sg8[g]*hq[g]*hv8[g][i][j] for g in R8))/2 for i in R16 for j in R16]
  mufw,qfw=evp(cs32,zm); le(("fs",mf),abs(mufw-mt8),F(8,3)*qfw+F(2)*(bw8+F(1,2*sm))/t32)
  fe.append(eta); fs.append(len(set(ch))); fm.append(mufw)
 lt("fwm",fe[1],fe[0])
 rec(log,"thm21_fw_sparsification_capp",(tuple(fs),fe[0],fe[1],mt8,fm[0],fm[1]),
  ((4,7),F(1216857,280371200),F(76048889,45420134400),F(39,128),
  F(70232186088859067,471177625600000000),F(4034256369772235039,18324989129700000000)))

 wi,w0i,uc,vc=(2,-3,5),-3,[[-3]*16],[[1]*16]
 for g in R(3):
  c,b,_=ts3[g]
  for d in R(2):
   for vid in sorted({v for v in c[d] if v}):
    uc.append([wi[g] if c[d][i]==vid else 0 for i in R16]); vc.append([1 if b[d][j]==vid else 0 for j in R16])
 def kpow(r):
  ou,ov=[],[]
  for tup in cwr(R(len(uc)),r):
   ml=fc(r)
   for v in Ct(tup).values(): ml//=fc(v)
   ru,rv=[ml]*16,[1]*16
   for idx in tup: ru,rv=[a*b for a,b in zip(ru,uc[idx])],[a*b for a,b in zip(rv,vc[idx])]
   ou.append(ru); ov.append(rv)
  return ou,ov
 L1,R1=kpow(1); L2,R2=kpow(2); M1,M2=len(L1),len(L2); P2=1<<(max(M2,16)-1).bit_length(); chk("p2",P2,64)
 p1,p2=1000003,1000033; P12,h12,inv1,scnt=p1*p2,(p1*p2)//2,pow(p1,p2-2,p2),[0]
 pad=lambda M,p,tr=False:[[(M[j][i] if tr else M[i][j])%p if (j if tr else i)<len(M) and (i if tr else j)<16 else 0 for j in R(P2)] for i in R(P2)]
 def crt_tr(LA,LB,RA,RB):
  ma,mb,rems=len(LA),len(LB),[]
  for p in (p1,p2):
   gl,gr=mst(pad(LA,p),pad(LB,p,True),p,scnt),mst(pad(RA,p),pad(RB,p,True),p,scnt)
   rems.append(sum(gl[a][b]*gr[a][b] for a in R(ma) for b in R(mb))%p)
  return (rems[0]+p1*(((rems[1]-rems[0])*inv1)%p2)+h12)%P12-h12
 m3c,m4c=crt_tr(L1,L2,R1,R2),crt_tr(L2,L2,R2,R2)
 sd2=[[w0i+sum(wi[g]*sum(ts3[g][0][d][i]==ts3[g][1][d][j]!=0 for d in R(2)) for g in R(3)) for j in R16] for i in R16]
 chk("m3c",m3c,sum(sd2[i][j]**3 for i in R16 for j in R16)); chk("m4c",m4c,sum(sd2[i][j]**4 for i in R16 for j in R16))
 rec(log,"thm21_bilinear_trace_strassen_crt",(len(uc),M1,M2,scnt[0],m3c,m4c),(10,10,55,456,-8229,67251))
 return (et52,fe[1],m4c)

def loop4(log):
 A4,B4,wloc=[dot((3,-2,5,1),x) for x in P4],[dot((2,4,-3,1),y) for y in P4],(1000,-300,70,-9)
 floc=[[sgn(A4[i]+B4[j]+sum(wloc[b]*int((i//4==b) and (j//4==b) and ((i%4)+(j%4)>=3)) for b in R4)) for j in R16] for i in R16]
 fap,unres,ms=[[0]*16 for _ in R16],[256],lambda f,g:F(sum((f[i][j]-g[i][j])**2 for i in R16 for j in R16),256)
 def fill(al,be,xs,ys,dst,cnt=None):
  for sg,rll in ftr(al,be,2)[0]:
   for lxs,lys in rll:
    for a,b in pr(lxs,lys):
     dst[xs[a]][ys[b]]=2*sg-1
     if cnt is not None: cnt[0]-=1
 fams=[[(bx,(bx+sh)%4) for bx in R4] for sh in R4]
 chk("fm",(len(fams),len({p for fm in fams for p in fm}),all(len({a for a,_ in fm})==4==len({b for _,b in fm}) for fm in fams)),(4,16,True))
 for bx,by in (p for fm in fams for p in fm):
  xs,ys=list(R(4*bx,4*bx+4)),list(R(4*by,4*by+4))
  if bx==by:
   for zg,rl in ftr([i%4-3 for i in xs],[j%4 for j in ys],2)[0]:
    for gx,gy in rl: fill([A4[xs[a]]+wloc[bx]*zg for a in gx],[B4[ys[b]] for b in gy],[xs[a] for a in gx],[ys[b] for b in gy],fap,unres)
  else: fill([A4[i] for i in xs],[B4[j] for j in ys],xs,ys,fap,unres)
 mloc=ms(floc,fap); chk("ul",mloc,F(unres[0],256))
 al0,be0,ths,wsh=[dot((1,2,1,2),x) for x in P4],[dot((2,1,2,1),y) for y in P4],(1,3,5,7),(7,-11,13,-5)
 fsh=[[sgn(A4[i]+B4[j]+sum(wsh[l]*(al0[i]+be0[j]>=ths[l]) for l in R4)) for j in R16] for i in R16]
 ft_sh,seen,ov,faps=[ftr([a-t for a in al0],be0,2)[0] for t in ths],set(),0,[[0]*16 for _ in R16]
 for j in R(5):
  cj=sum(wsh[:j]); flo=[rl for sg,rl in ft_sh[j-1] if sg==1] if j>0 else [[(list(R16),list(R16))]]
  fhi=[rl for sg,rl in ft_sh[j] if sg==0] if j<4 else [[(list(R16),list(R16))]]
  for rl1 in flo:
   for xs1,ys1 in rl1:
    for rl2 in fhi:
     for xs2,ys2 in rl2:
      xs,ys=[x for x in xs2 if x in xs1],[y for y in ys2 if y in ys1]
      if not xs or not ys: continue
      for x,y in pr(xs,ys):
       v0=al0[x]+be0[y]; chk(("fp",j),sum(v0>=t for t in ths),j)
       if (x,y) in seen: ov+=1
       seen.add((x,y))
      fill([A4[x]+cj for x in xs],[B4[y] for y in ys],xs,ys,faps)
 chk("ov",ov,0); msh=ms(fsh,faps); lt("msh",msh,F(1,2))
 rec(log,"thm31_port_zeroflush_selective_refresh",
  (unres[0],mloc,sum(sum(r) for r in floc),ov,len(seen),msh,sum(sum(r) for r in fsh),sum(wloc),sum(wsh),1024//(len(fams)*16),80),
  (4,F(1,64),196,0,177,F(85,256),214,761,4,16,80))
 gm=lambda M:[[1 if i>=j else -1 for j in R(M)] for i in R(M)]
 mm=lambda A,B:[[sum(A[i][k]*B[k][j] for k in R(len(A))) for j in R(len(A))] for i in R(len(A))]
 tr=lambda A:[[A[j][i] for j in R(len(A))] for i in R(len(A))]
 def cmp(A,cs):
  n=len(A); acc,pw=[[0]*n for _ in R(n)],[[int(i==j) for j in R(n)] for i in R(n)]
  for c in cs:
   for i in R(n):
    for j in R(n): acc[i][j]+=c*pw[i][j]
   pw=mm(pw,A)
  chk(("mp",n),acc,[[0]*n for _ in R(n)])
 G2,G4,G8=gm(2),gm(4),gm(8); A2,A4g,A8=mm(tr(G2),G2),mm(tr(G4),G4),mm(tr(G8),G8)
 chk("nm",(A2==mm(G2,tr(G2)),A4g==mm(G4,tr(G4)),A8==mm(G8,tr(G8))),(True,True,True))
 cmp(A2,(-2,1)); cmp(A4g,(8,-8,1)); cmp(A8,(128,-256,160,-32,1))
 p4,p8=pdm([[F(7*(i==j)-A4g[i][j]) for j in R4] for i in R4]),pdm([[F(27*(i==j)-A8[i][j]) for j in R8] for i in R8])
 P3=pb(3); H3=[[1-2*(sum(x[t]<y[t] for t in R(3))&1) for y in P3] for x in P3]
 chk("h3",mm(tr(H3),H3),[[8*(i==j) for j in R8] for i in R8])
 gt3=[[int(all(x[t]>=y[t] for t in R(3))) for y in P3] for x in P3]
 fok=(all(gt3[i][i]==1 for i in R8),all((gt3[i][j]==0 or gt3[j][i]==0) for i,j in cb(R8,2)))
 hsum=tuple(sum(F(1,2*j-1) for j in R(1,M//2+1)) for M in (2,4,8,16))
 rec(log,"thm31_stop_skewcirc_gt_and_fooling",(len(p4),len(p8),A4g[0][1],A8[0][1],hsum,fok),(4,8,2,6,(F(1),F(4,3),F(176,105),F(91072,45045)),(True,True)))
 return (mloc,msh,hsum[-1])

def audit(): log={}; return log,(loop1(log),loop2(log),loop3(log),loop4(log))
def mutations(good):
 def sw(k,i,v): t=list(good[k]); t[i]=v; return tuple(t)
 bad={k:sw(k,i,v) for k,i,v in (("thm11_pkr_exact_and_bounds",8,809),("thm11_pareto_wall_and_l1_pruning",0,7),
  ("thm12_servedio_crit_index",3,2),("thm12_multitier_markov_and_lock",1,(21,4)),("thm21_l1_soundness_and_pkr_capp",0,1088),
  ("thm21_fw_sparsification_capp",0,(4,6)),("thm21_bilinear_trace_strassen_crt",4,-8228),
  ("thm31_port_zeroflush_selective_refresh",4,176),("thm31_stop_skewcirc_gt_and_fooling",3,5))}
 same(tuple(bad),tuple(good)); return {k:(k,{**good,k:bv}) for k,bv in bad.items()}
def data_checks():
 log,_=audit()
 return log,{k:(lambda x,key=k,ref=v:isinstance(x,dict) and (key in x) and (type(x[key]) is type(ref)) and (x[key]==ref)) for k,v in log.items()},mutations(log)
def negative_controls():
 g,obs,eds=data_checks(); same([k for k,p in obs.items() if not p(g)],[]); ct=[]
 for _,(w,d) in eds.items(): fl=[k for k,p in obs.items() if not p(d)]; same(fl,[w]); ct.extend(fl)
 same(ct,list(g)); return len(ct)
if __name__=="__main__":
 _,st=audit()
 for nm,vs in zip(("loop1_pkr_and_pareto_wall","loop2_servedio_markov_and_lock","loop3_fw_pkr_and_fmm_capp","loop4_split_port_77n_to_78w"),st,strict=True): print(nm,*vs)
 print("targeted_obligations_verified",negative_controls())
