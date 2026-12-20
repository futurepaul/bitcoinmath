#!/usr/bin/env python3
"""Seam 78N v2 probe: exact PSD evasion, banked/budget-shared R_k(CP), & 77S.glynnperm."""
from fractions import Fraction as Q
from itertools import combinations as C, permutations as P, product as PR
from math import comb, factorial as fac

R = range
def check(c,n):
  if c is not True: raise RuntimeError(n)
def same(o,e,n):
  if o != e: raise ValueError((n,o,e))
def is_pos(q): return q > 0
def pos(q,n): check(is_pos(q),n)
def ceil_q(q): return -(-q.numerator // q.denominator)
def popc(x): return x.bit_count()
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def nn(v,n): check(all(z >= 0 for z in v),n)

def q_rank(rows):
  n,bs = len(rows[0]),{}
  for vec in rows:
    cur = [Q(v) for v in vec]
    for pr in sorted(bs):
      f = cur[pr]
      if f:
        bc = bs[pr]
        for r in R(pr,n): cur[r] -= f*bc[r]
    nz = next((r for r,v in enumerate(cur) if v),-1)
    if nz >= 0:
      inv = Q(1)/cur[nz]
      bs[nz] = tuple(v*inv for v in cur)
  return len(bs)

def mat_psd(mat):
  n,a = len(mat),[[Q(v) for v in r] for r in mat]
  for i in R(n):
    if a[i][i] < 0: return False
    if a[i][i] == 0:
      if any(a[i][j] != 0 for j in R(i,n)): return False
      continue
    pv = a[i][i]
    for r in R(i+1,n):
      f = a[r][i]/pv
      for c in R(i+1,n): a[r][c] -= f*a[i][c]
  return True

def perm_mat(mat):
  n,tot = len(mat),0
  for p in P(R(n)):
    pr = 1
    for i in R(n): pr *= mat[i][p[i]]
    tot += pr
  return tot

def bk_mat(rm,sb,cp=False):
  d = len(rm)
  cs = [tuple(r for r in R(d) if r not in kk) for kk in sb] if cp else sb
  return [[perm_mat([[rm[r][c] for c in ii]+[rm[r][c] for c in jj] for r in R(d)]) for jj in cs] for ii in sb]

def make_soc(w,iv):
  wh = [Q(1-2*((w>>i)&1)) for i in R(9)]
  mu = (-sum(wh) if iv else sum(wh))/3
  wp = [v+(mu if iv else -mu)/3 for v in wh]
  z = [[wp[3*r+c] for c in R(3)] for r in R(3)]
  c0 = (8-dot(wp,wp))/24
  b = [[sum((z[r][k]*z[c][k] if iv else z[k][r]*z[k][c]) for k in R(3))/8+(c0 if r==c else 0) for c in R(3)] for r in R(3)]
  i8 = [[Q(8 if r==c else 0) for c in R(3)] for r in R(3)]
  sg,sc,a0,a1 = (-1,Q(1,2),b,i8) if iv else (1,Q(1),i8,b)
  return [[sc*(a0[r][c] if r<3 and c<3 else (sg*z[r][c-3] if r<3 else (sg*z[c][r-3] if c<3 else a1[r-3][c-3]))) for c in R(6)] for r in R(6)],mu

def gamma_eta(k,rho,eta,n):
  rk = rho*k
  return (1+Q(1)/rk)**n*(1+eta+Q(2)/rho+rk)-(rk+eta)

def a1_trans(L,rho,eta):
  return 1+(1+eta)*sum(rho**(-j) for j in R(1,L))+2*rho**(-L)

def hyb_mat(mm,s0,a,eh):
  nr,nc = len(a),len(a[0])
  return [[(Q(s0[ir][jc]) if br==bc else Q(0))+eh*a[xr][yc] for bc,jc,yc in PR(R(mm),R(4),R(nc))] for br,ir,xr in PR(R(mm),R(3),R(nr))]

def probe_loop1():
  # Thm 1.1(1): rk-3/4 collapse & S0 PSD-rank-3 cert (A2,A5)
  eps,ts = Q(2,fac(13)),[Q(i,6) for i in R(7)]
  qs = [sum(t**k/fac(k) for k in R(13)) for t in ts]
  my = ts[3]; fjm = [qs[j]*(ts[j]-1-my) for j in R(7)]
  js = min(R(7),key=lambda j:fjm[j]); same(js,3,"r3j")
  ah,bf = [i for i in R(7) if ts[i]>=my],[j for j in R(7) if qs[j]<=qs[js]]
  d3 = Q(len(ah)*len(bf),49); same((len(ah),len(bf),d3-Q(1,8)),(4,4,Q(79,392)),"r3s")
  for i,j in PR(ah,bf):
    xi,yi = -(qs[i]+4*eps),ts[i]
    lam,mu = (Q(1),qs[js]*(ts[js]-1-yi)-xi,yi-my),(fjm[j]-fjm[js],Q(1),qs[js]-qs[j])
    nn(lam,"r3l"); nn(mu,"r3m"); same(dot(lam,mu),qs[i]-qs[j]*(1+ts[i]-ts[j])+4*eps,"r3i")
  m16 = [[1,1,33,97],[33,1,1,33],[97,33,1,1]]; same(q_rank(m16),3,"m16r")
  os0 = [m16[0][j]+m16[2][j] for j in R(4)]; same(os0,[98,34,34,98],"s0o")
  g0 = Q(m16[0][2],os0[2])-Q(m16[0][1],os0[1]); same((g0,1-2*(g0/2)**2,463*463-33**3),(Q(16,17),Q(161,289),178432),"s0p")
  for i,j in PR((1,2),(0,1)):
    li,mj = (Q(1),Q(16*(i-1)*i+1),Q(i-1)),(Q(16*(1-j)*(2-j)),Q(1),Q(32*(1-j)))
    nn(li,"m16l"); nn(mj,"m16m"); same(dot(li,mj),Q(m16[i][j]),"m16i")
  pts = [(Q(a),Q(b)) for a,b in PR((-2,-1,1,2),(-2,2))]
  m4 = [[(t-s)**2+(u-v)**2+Q(1,16) for s,v in pts] for t,u in pts]; same(q_rank(m4),4,"r4r")
  ac,bc = [i for i,(t,u) in enumerate(pts) if t>=0 and u>=0],[j for j,(s,v) in enumerate(pts) if s<=1 and v<=2]
  d4 = Q(len(ac)*len(bc),64); same((len(ac),len(bc),d4-Q(1,32)),(2,6,Q(5,32)),"r4s")
  for i,j in PR(ac,bc):
    t,u = pts[i]; s,v = pts[j]
    l4,mu4 = (Q(1),Q(5)-2*t-4*u+t*t+u*u+Q(1,16),t,u),(s*s+v*v-Q(5),Q(1),Q(2)-2*s,Q(4)-2*v)
    nn(l4,"r4l"); nn(mu4,"r4m"); same(dot(l4,mu4),m4[i][j],"r4i")
  # Thm 1.1(2a-b): Lorentz-Schur (A6) & Hamming-cut [9,3]
  xs,ys = [x for x in R(512) if popc(x)<=3],[y for y in R(512) if popc(y)>=6]
  same((len(xs),len(ys),Q(len(xs)*len(ys),512*512)),(130,130,Q(4225,65536)),"socs")
  ifc = [x for x in R(512) if popc(x)<=4]; same((len(ifc),Q(len(xs),len(ifc))),(256,Q(65,128)),"socf")
  us,vs = [make_soc(x,False) for x in xs[:10]],[make_soc(y,True) for y in ys[:10]]
  for u,mx in us: same((mat_psd(u),mx>=1),(True,True),"socu")
  for v,mv in vs: same((mat_psd(v),mv>=1),(True,True),"socv")
  for (ix,(u,mx)),(iy,(v,mv)) in PR(enumerate(us),enumerate(vs)):
    ip = sum(u[r][c]*v[r][c] for r,c in PR(R(6),R(6)))
    rm = (mx-1)*mv+(mv-1); check(rm>=0,"socr"); same(ip+rm,Q(2*(popc(xs[ix]^ys[iy])-1)),"soci")
  srk = 2*3+2; same(10-srk,2,"socl")
  g9 = (0b000011111,0b001111000,0b111001100)
  c9 = [((a&1)*g9[0])^(((a>>1)&1)*g9[1])^(((a>>2)&1)*g9[2]) for a in R(8)]; same((len(set(c9)),c9[0]),(8,0),"c9s")
  i9 = [x for x in R(512) if min(popc(x^y) for y in c9)>=2]; same(len(i9),432,"i9s")
  sbz,bsz,zst = 0,0,0
  for z in R(512):
    bn,an = sum(1 for y in c9 if popc(y^z)<=4),sum(1 for x in i9 if popc(x^z)>=5); sbz += bn
    if an*bn > bsz: bsz,zst = an*bn,z
  same(Q(sbz,4096),Q(1,2),"hama")
  az,bz = [x for x in i9 if popc(x^zst)>=5],[y for y in c9 if popc(y^zst)<=4]
  hd = Q(len(az)*len(bz),len(i9)*8); same((zst,len(az),len(bz),hd),(44,221,6,Q(221,576)),"hamb")
  for x,y in PR(az,bz):
    xp,yp = x^zst,y^zst; same(popc(x^y)-1,(popc(xp)-5)+(4-popc(yp))+2*popc((~xp&yp)&511),"hami")
  same((Q(1,2)/Q(1,8),Q(1)/Q(1,8)),(Q(4),Q(8)),"mrat")
  # Thm 1.1(2c): C-inv CQ + non-inv witness (A3) & hybrid A1/A2
  g8 = (0b000111,0b001011,0b010101,0b100110,0b011010,0b101100,0b110001,0b111000); same(len(set(g8)),8,"g8s")
  for r in g8: same(popc(r),3,"g8r")
  for c in R(6): same(sum((r>>c)&1 for r in g8),4,"g8c")
  c8 = [sum((popc(r&u)&1)<<i for i,r in enumerate(g8)) for u in R(64)]; same((len(set(c8)),c8[0]),(64,0),"c8f")
  i18 = [x for x in R(256) if min(popc(x^y) for y in c8)>=2]; same(len(i18),64,"i18s"); si18 = set(i18)
  for c in c8: check(all((x^c) in si18 for x in i18),"i18t")
  for u in R(64): same(Q(sum(popc(x^c8[u])-1 for x in i18),64),Q(3),"cqm")
  i18d = [x for x in i18 if x!=3]
  same((len(i18d),Q(sum(popc(x^c8[0])-1 for x in i18d),63),Q(sum(popc(x^c8[3])-1 for x in i18d),63)),(63,Q(191,63),Q(187,63)),"cqni")
  for i in R(8): same(Q(sum((x>>i)&1 for x in i18),64),Q(1,2),"cqe")
  sl1 = Q(0)
  for i in R(8):
    dh = [Q(0)]*16
    for u in R(64):
      chi = 1 if ((c8[u]>>i)&1)==0 else -1
      for j in R(8):
        cj = (c8[u]>>j)&1; dh[2*j] += Q(chi*(1-cj),512); dh[2*j+1] += Q(chi*cj,512)
    l1 = sum(abs(v) for v in dh); same(l1,Q(1,8),"cql"); sl1 += l1*l1
  same(sl1,Q(1,8),"cqs")
  same(([w for w in R(21) if min(abs(w-6),abs(w-14),abs(w-20))>=6],comb(20,6)+comb(20,14)+1<(1<<18)),([0],True),"a1ce")
  c6 = (0b000000,0b001111,0b110011,0b111100)
  i6 = [x for x in R(64) if min(popc(x^y) for y in c6)>=2]; same(len(i6),36,"i6s"); sel = []
  for x in i6:
    rw = [Q(popc(x^y)-1) for y in c6]
    if not sel or q_rank(sel+[rw])>q_rank(sel): sel.append(rw)
  same(len(sel),4,"c6r"); eh = Q(1,64); mh = hyb_mat(2,m16,sel,eh)
  ork = q_rank([mh[r][16:] for r in R(12)]); same((q_rank(mh),ork,min(min(r) for r in mh)),(9,4,Q(1,64)),"hybr")
  c6a = (1,15,9,10,41,28); i6a = [x for x in R(64) if min(popc(x^y) for y in c6a)>=3]
  same(i6a,[36,38,48,50,51,53,54,55],"a2i"); ma = [[Q(popc(x^y)-2) for y in c6a] for x in i6a]
  same(q_rank(ma),5,"a2m"); rks = [q_rank(hyb_mat(mm,m16,ma,eh)) for mm in (1,2,3,6)]; same(rks,[6,9,12,21],"a2r")
  return (d3,d4,srk,hd,sl1,rks[-1])

def probe_loop2():
  # Thm 2.1(1a & 2): Admissible_eta + PR #17 4L-batch (B1,B5)
  cg = 0
  for eta,k,rho in PR((Q(0),Q(1,2),Q(1)),(1,4,16),(Q(1,2),Q(3,5))):
    g = 1+Q(2)/rho
    for n in R(10):
      same(g,gamma_eta(k,rho,eta,n),"gec")
      check(g >= n+1+Q(2)/rho+(Q(n*(n-1),2)+n*(1+eta+Q(2)/rho))/(rho*k),"gel")
      g = (1+Q(1)/(rho*k))*g+1+eta/(rho*k); cg += 1
  same(cg,180,"gec2"); mgs2 = []
  for L in R(1,16):
    g41,g40,b75 = gamma_eta(4*L,Q(1,2),Q(1),L-1),gamma_eta(4*L,Q(1,2),Q(0),L-1),gamma_eta(L,Q(1,2),Q(1),L-1)
    same((g41<Q(13,10)*L+9,g40<Q(13,10)*L+Q(33,4)),(True,True),"b17u")
    same(gamma_eta(1,Q(1),Q(0),L-1),Q(4*(1<<(L-1))-1),"k1e")
    if L>=2: same((g41<b75,gamma_eta(1,Q(1,2),Q(0),L-1)>(1<<(L-1))),(True,True),"b17l")
    mg = 13-(4+Q(4)/g41+Q(1,2)*Q(129,8))
    if L==1: same(mg,Q(11,80),"mg1")
    else: mgs2.append(mg)
  same((len(mgs2),min(mgs2)),(14,Q(97,240)),"mg2")
  g10,g401,g400 = gamma_eta(10,Q(1,2),Q(1),9),gamma_eta(40,Q(1,2),Q(1),9),gamma_eta(40,Q(1,2),Q(0),9)
  same((g10/g401,g10/g401>Q(13,5)),(Q(4331313823744,1649880201851),True),"b1r")
  ts_t = tuple(ceil_q(Q(129,128)*g) for g in (g10,g401,g400))
  ts_p = tuple(ceil_q(Q(129,8)/((5+e)*(Q(4)/g)/(Q(1,2)*k))) for k,e,g in ((10,1,g10),(40,1,g401),(40,0,g400)))
  same((ts_t,ts_p),((52,20,19),(171,260,303)),"b1t"); t_p4 = ts_p[1]
  rc,nc,l1c,l2c,l3c = Q(99,100),Q(13,50),Q(4),Q(37,20),Q(79,100)
  same((rc*(l1c-l2c-nc)-l2c,rc*(l2c-l3c-nc)-l3c,rc*(l3c-nc)-2*nc,nc-Q(1,4),Q(4,15)-nc),(Q(211,10000),Q(1,500),Q(47,10000),Q(1,100),Q(1,150)),"b5c")
  # Thm 2.1(1b): Banked-credit DP & 17.55 countermodel (B2)
  dw,ra,wa,ca,sa = Q(1,20),Q(3,5),Q(15,4),Q(4),Q(161,8)
  re = Q(4)+Q(1,4)+dw; nb = re+ra*sa
  same((ra*wa-(dw+ca/2),nb,17-nb,re+3*(ca+dw)+2*(dw+Q(1,2))),(Q(1,5),Q(131,8),Q(5,8),Q(351,20)),"bkt")
  ma = {}
  def dpa(phi,p,d,ent):
    if phi>=sa: return Q(0)
    key = (phi,p,d,ent)
    if key in ma: return ma[key]
    cl = [ent+dpa(phi+wa,1,d,dw)]
    if p==1: cl.append(ent+dpa(phi+wa,0,d,ca+dw))
    if p==0 and d>0: cl.append(ent+dpa(phi+wa,0,d-1,ca+dw))
    best = max(cl); check(ent+ra*(sa-phi)+Q(p,2)*ca+d*(ca+dw-ra*wa)>=best,"bki")
    ma[key] = best; return best
  r_a,p_a = dpa(Q(0),0,1,re),nb+(ca+dw-ra*wa); bkg = p_a-r_a
  same((r_a,p_a,p_a-17,17-r_a,bkg),(Q(331,20),Q(727,40),Q(47,40),Q(9,20),Q(13,8)),"bkd")
  same((Q(4)-Q(1,2),Q(1,2)*Q(7,2)-Q(4,3),13-(4+Q(1,2)+Q(1,2)*Q(129,8))),(Q(7,2),Q(5,12),Q(7,16)),"bkm3")
  g20 = gamma_eta(8,Q(1,2),Q(0),1); same(g20,Q(29,4),"np2g"); n2 = Q(4)/g20; l2 = 5*n2
  same((l2/8,Q(1,2)*(4-l2-n2),2*n2,Q(1,2)*(l2-n2)),(Q(5,8)*n2,Q(5,8)*n2,2*n2,2*n2),"np2t")
  # Thm 2.1(1c): Transverse a=4L (B5: 475, 10601/81, 95)
  ct = 0
  for L in R(3,21):
    same((2*L-3)*((L+1)*(2*L-5)+5*L)-2*((L+1)**2)*(2*L-5),25,"trb")
    rho = 1-Q(5,2*L); a1 = a1_trans(L,rho,Q(0))
    if L>=5: check(a1<Q(64,5)*L+64,"tru")
    check((4*L-3)-(4+Q(4)/a1+rho*(4*L+Q(1,8)))>Q(11,4),"trm")
    for eta in (Q(0),Q(1)): check(a1_trans(L,rho,eta)>(1+eta)*L+2-eta,"trl")
    ct += 1
  a14 = a1_trans(4,Q(3,8),Q(0)); same((ct,a1_trans(3,Q(1,6),Q(0)),a14,a1_trans(5,Q(1,2),Q(0))),(18,Q(475),Q(10601,81),Q(95)),"tr45")
  # Thm 2.2(1-3): Budget-shared (B3), rank-2 safe-box (B4), anti-chain (B6)
  m8,m9 = [],[]
  for k in R(2,25):
    b = k-1; l1,nt = Q(4,b),min(Q(1,2),Q(2,b))
    check(l1-nt>=Q(2,b),"bsw"); same((b*l1,5*b*Q(1,40*b)),(Q(4),Q(1,8)),"bsc")
    check(5*b*(2*k+6)<=16*k*k,"bsb"); m8.append(5-(b*l1+nt)); m9.append(5-(b*l1+nt+Q(1,8)))
  same((len(m8),min(m8),min(m9)),(23,Q(1,2),Q(3,8)),"bsm"); cnp = 0
  for k,L in PR(R(2,8),R(1,8)):
    bl = (k-1)*L; nt = min(Q(1,2),Q(2,bl)); wi = Q(4,bl)-nt; pos(wi,"bsnw")
    same((ceil_q(Q(73,8)/wi)<=5*bl,5*bl*(2*k+6)<=16*k*k*L,5-(4+nt+Q(1,8))>=Q(3,8)),(True,True,True),"bsnp"); cnp += 1
  same((cnp,Q(-2)<=Q(-1),Q(-2)<=Q(-4)),(42,True,False),"bsnc")
  cs,fp,hits = ((1,0),(0,1),(1,1),(1,-1),(2,-1)),0,0
  for z1,z2,tl in PR((0,1,5,14,15),(0,1,6,13,15),(-8,0,8)):
    j1,j2 = z1//2,z2//2; g,sf = [a*z1+b*z2+tl for a,b in cs],[a*(2*j1)+b*(2*j2)-16 for a,b in cs]
    for dr in (-20,-16,-8,-1,0,1):
      h = [g[r]+dr for r in R(5)]; inf,ino = all(h[r]<=g[r] for r in R(5)),all(h[r]<=sf[r] for r in R(5))
      if ino and not inf: fp += 1
      if inf and not ino: check(any(-8<=(cs[r][0]*z1+cs[r][1]*z2)-h[r]<=24 for r in R(5)),"rss"); hits += 1
  same((fp,hits),(0,292),"rsf"); dsz = []
  for k,T in ((2,4),(3,3),(3,4),(4,3)):
    s0 = (k*(T-1))//2; acs = [c for c in PR(R(T),repeat=k) if sum(c)==s0]
    for c,cp in PR(acs,acs):
      if c!=cp: check(any(c[r]>cp[r] for r in R(k)),"acd")
    lb = Q(T**k,k*(T-1)+1); same((len(acs)>=lb,lb>Q(T**(k-1),k)),(True,True),"acl")
    if k==3: same(len(acs),(3*T*T+1)//4,"ack3")
    if k==4: same(len(acs),T*(2*T*T+1)//3,"ack4")
    dsz.append(len(acs))
  same(dsz,[4,7,12,19],"acs")
  return (t_p4,bkg,a14,9,hits,dsz[-1])

def probe_loop3():
  # Thm 3.1(1a,2-O1): 3-arm Glynn, perm_3, Valiant M_GIP, BNS
  r4,s4 = [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]],[[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]]
  t4,ep4 = [[1,2,0,1],[0,1,1,2],[2,0,1,1],[1,1,2,0]],[(1,a,b,c) for a,b,c in PR((1,-1),repeat=3)]
  prs,k2s,rho,nzg = [e[0]*e[1]*e[2]*e[3] for e in ep4],list(C(R(4),2)),Q(1,4),0
  for i,j,kk in PR(R(4),R(4),k2s):
    gr = [sum(r4[w][i]*e[w] for w in R(4)) for e in ep4]
    gs = [sum(s4[w][j]*e[w] for w in R(4)) for e in ep4]
    gt = [sum(t4[w][kk[0]]*e[w] for w in R(4))*sum(t4[w][kk[1]]*e[w] for w in R(4)) for e in ep4]
    pe = Q(perm_mat([[r4[w][i],s4[w][j],t4[w][kk[0]],t4[w][kk[1]]] for w in R(4)]))
    same(Q(sum(prs[t]*gr[t]*gs[t]*gt[t] for t in R(8)),8),pe,"g3i")
    uv = [Q(prs[t]*gr[t],8) for t in R(8)]
    same(sum((uv[a]*uv[b])*(gs[a]*gs[b])*(gt[a]*gt[b]) for a,b in PR(R(8),repeat=2))+rho,pe*pe+rho,"g3s")
    if pe!=0: nzg += 1
  same((nzg,9,comb(4,2)+1),(92,9,7),"g3n"); gsg = [[[0]*8 for _ in R(8)] for _ in R(8)]
  for x,y,z in PR(R(8),repeat=3):
    xb,yb,zb = [[(v>>b)&1 for b in R(3)] for v in (x,y,z)]
    q2 = (yb[1]*zb[2]+yb[2]*zb[1],yb[0]*zb[2]+yb[2]*zb[0],yb[0]*zb[1]+yb[1]*zb[0])
    same(perm_mat([xb,yb,zb]),dot(xb,q2),"p3s"); gz = sum(a*b*c for a,b,c in zip(xb,yb,zb)); same(gz,popc(x&y&z),"gpz")
    gsg[x][y][z] = 1 if (gz&1)==0 else -1
  for x,y,z in PR((0,1,5,7),(0,3,5,7),(0,5,7)):
    mg = [[0]*7 for _ in R(7)]
    for r in R(3): mg[0][1+r],mg[1+r][1+r],mg[1+r][4+r],mg[4+r][4+r],mg[4+r][0] = ((x>>r)&1,1,(y>>r)&1,1,(z>>r)&1)
    same(perm_mat(mg),popc(x&y&z),"vp7")
  bns = Q(sum(sum(gsg[a][c][z]*gsg[a][d][z]*gsg[b][c][z]*gsg[b][d][z] for z in R(8))**2 for a,b,c,d in PR(R(8),repeat=4)),512**2); same(bns,Q(27,64),"bns")
  # Thm 3.1(1c): F_3 shifted equiv (C4), MGF gap, & empirical low-deg
  v2,f3c = list(PR((0,1,2),repeat=2)),0
  for p,q,a,b in PR(v2,repeat=4):
    u = tuple(1 if (p[i]+a[i])%3==1 else (-1 if (p[i]+a[i])%3==2 else 0) for i in R(2))
    v = tuple(1 if (q[i]+b[i])%3==1 else (-1 if (q[i]+b[i])%3==2 else 0) for i in R(2))
    same(dot(p,q)%3==0,(dot(u,v)-dot(p,b)-dot(a,b)-dot(a,q))%3==0,"f3sh"); f3c += 1
  same((f3c,Q(1,2)-Q(4,9)),(6561,Q(1,18)),"f3sc"); v3,m32,m34 = list(PR((-1,0,1),repeat=3)),0,0
  for u,v in PR(v3,repeat=2):
    fu = (1,-u[0]*u[0],-u[1]*u[1],-u[2]*u[2],-2*u[0]*u[1],-2*u[0]*u[2],-2*u[1]*u[2])
    gv = (1,v[0]*v[0],v[1]*v[1],v[2]*v[2],v[0]*v[1],v[0]*v[2],v[1]*v[2])
    w,q2 = dot(u,v),dot(fu,gv); same(q2,1-w*w,"f3q"); ws = Q(q2*q2)+rho; check(ws>=rho,"f3p")
    if ws==(1 if w%3==0 else 0)+rho: m32 += 1
    if abs(w)<=2: m34 += 1
  same((m32,m34),(593,713),"f3m"); v4 = list(PR((-1,0,1),repeat=4))
  m42 = sum(1 for u,v in PR(v4,repeat=2) if abs(dot(u,v))<=1)
  same((Q(m42,6561),81-(3*(1+4+comb(4,2)+4)+1),243-(3*(1+5+comb(5,2)+5)+1)),(Q(1627,2187),35,179),"f34")
  # Thm 3.1(1b,O3-O4): Johnson PSD rk 3/6 (C1), rk-6 90% (C5), C3, & C6
  for d,k,erk,rp,eb,esl,ev in ((4,2,6,3,Q(361,6),Q(137,9),{2:56,1:60,0:65}),(6,3,20,6,Q(37249,20),Q(25903,120),{3:1776,2:1832,1:1892,0:1957})):
    rij,sb = [[2 if a==b else 1 for b in R(d)] for a in R(d)],list(C(R(d),k))
    bk = bk_mat(rij,sb,True); b0 = Q(sum(bk[0]),erk); hc = [[Q(bk[i][j])-b0 for j in R(erk)] for i in R(erk)]
    same((q_rank(bk),b0,q_rank(hc),mat_psd(hc),b0/rp-(bk[0][0]-b0)),(erk,eb,erk-1,True,esl),f"br{d}")
    same((rp*(rp+1)//2>=erk,(rp-1)*rp//2<erk),(True,True),f"bt{d}")
    for (ix,ii),(jx,kk) in PR(enumerate(sb),enumerate(sb)):
      si,sj = set(ii),set(R(d))-set(kk); ov = len(si&sj); pl = [1]
      for mv in ((1 if r in si else 0)+(1 if r in sj else 0) for r in R(d)):
        pl = [pl[0]]+[pl[t]+mv*pl[t-1] for t in R(1,len(pl))]+[mv*pl[-1]]
      same((bk[ix][jx],sum(fac(d-t)*pl[t] for t in R(d+1))),(ev[ov],ev[ov]),f"bi{d}")
  s63,mj6,ev6 = list(C(R(6),3)),0,{3:1776,2:1832,1:1892,0:1957}
  xm = [[1 if r in ii else 0 for r in R(6)] for ii in s63]
  mc = [[Q(60 if a==b else 0)+Q(1772,9) for b in R(6)] for a in R(6)]; check(mat_psd(mc),"bjc")
  ap6 = [[sum(xm[i][a]*mc[a][b]*xm[j][b] for a,b in PR(R(6),repeat=2)) for j in R(20)] for i in R(20)]; same(q_rank(ap6),6,"bjr")
  for (i,ii),(j,kk) in PR(enumerate(s63),enumerate(s63)):
    si,sj = set(ii),set(R(6))-set(kk); ap = 1772+60*sum(1 for r in R(6) if (r in si) and (r not in sj))
    same((ap6[i][j],ap>=1772),(Q(ap),True),"bjp")
    if ap==ev6[len(si&sj)]: mj6 += 1
  same(mj6,360,"bjm"); m3s = [[0,1,1],[1,0,1],[1,1,1]]
  r6 = [[m3s[a%3][b%3] if a//3==b//3 else 0 for b in R(6)] for a in R(6)]; same(r6[0][1],1,"m3d")
  b6m = bk_mat(r6,s63); nzm = sum(1 for row in b6m for v in row if v!=0)
  gf3 = sum((1,9,9,1)[i]*(1,9,9,1)[3-i] for i in R(4))
  same((q_rank(b6m),q_rank([[Q(v)+rho for v in row] for row in b6m]),nzm,gf3,[dot(rw,(3,-1,-1)) for rw in ((2,2,3),(2,3,2),(3,4,4))]),(20,20,164,164,[1,1,1]),"m3s")
  b2h = bk_mat(r4,k2s); same((q_rank(b2h),sum(1 for row in b2h for v in row if v!=0)),(3,12),"h4r")
  s62,nzi = list(C(R(6),2)),0
  for ii,jj,kk in PR(s62,repeat=3):
    si,sj,sk = set(ii),set(jj),set(kk); d3 = (len(si&sj)==0) and (len(sj&sk)==0) and (len(si&sk)==0)
    same(d3,len(si|sj|sk)==6,"i6n")
    if d3: nzi += 1
  same((nzi,Q(nzi,15**3)),(90,Q(2,75)),"i6z"); check(10**10<32*(9**9),"wh2"); nw = 1<<20; rw = nw//100
  check(4*Q(11,4)*Q(nw,rw)<(1<<12),"wlg"); wr = Q(2*nw*rw*12,nw*nw); same((wr,Q(2,5)-wr),(Q(31455,131072),Q(104869,655360)),"wrt")
  return (nzg,bns,m32,mj6,nzm,wr)

def negative_controls(w):
  ch = (("bad_r3","rk3_col",Q(1,16)),("bad_r4","rk4_col",Q(1,64)),("bad_lc","lor_cap",10),("bad_hc","ham_cap",Q(1,4)),("bad_cq","cq_whiten",Q(1,4)),("bad_hb","hyb_mat",22),("bad_ae","adm_eta",20),("bad_bd","bank_dp",Q(0)),("bad_t4","trans_4l",Q(1047,8)),("bad_bs","bs_const",16),("bad_rs","ranks_wk",0),("bad_ab","anti_bar",12),("bad_g3","glynn3",96),("bad_ps","perm_sp",Q(1,2)),("bad_f3","f3_pull",729),("bad_bj","b_john",400),("bad_sh","sp_had",400),("bad_rw","rig_war",Q(7863,65536)))
  return {n:(k,{**w,k:v}) for n,k,v in ch}

def data_checks():
  l1,l2,l3 = probe_loop1(),probe_loop2(),probe_loop3()
  ks = ("rk3_col","rk4_col","lor_cap","ham_cap","cq_whiten","hyb_mat","adm_eta","bank_dp","trans_4l","bs_const","ranks_wk","anti_bar","glynn3","perm_sp","f3_pull","b_john","sp_had","rig_war")
  w = dict(zip(ks,l1+l2+l3))
  exp = dict(zip(ks,(Q(16,49),Q(3,16),8,Q(221,576),Q(1,8),21,260,Q(13,8),Q(10601,81),9,292,19,92,Q(27,64),593,360,164,Q(31455,131072))))
  return w,{k:(lambda d,kk=k,vv=v:d[kk]==vv) for k,v in exp.items()},negative_controls(w)

def main():
  same((is_pos(Q(0)),is_pos(Q(-1))),(False,False),"pos_strict")
  g,rules,dmg = data_checks(); same(len(dmg),18,"dmg_count")
  for n,r in rules.items(): check(r(g),n)
  for n,(k,obj) in dmg.items(): same(next((j for j,t in rules.items() if not t(obj)),None),k,n)
  print("L1:",tuple(g[k] for k in ("rk3_col","rk4_col","lor_cap","ham_cap","cq_whiten","hyb_mat")))
  print("L2:",tuple(g[k] for k in ("adm_eta","bank_dp","trans_4l","bs_const","ranks_wk","anti_bar")))
  print("L3:",tuple(g[k] for k in ("glynn3","perm_sp","f3_pull","b_john","sp_had","rig_war")),"targeted:",len(dmg))

if __name__ == "__main__":
  main()
