"""Exact finite diagnostics for Seam 75S."""
from collections import Counter,deque
from fractions import Fraction as F
from itertools import combinations as cb,combinations_with_replacement as cwr,permutations as pm,product as pr

def check(c,m):
 if not c: raise RuntimeError(m)

def same(a,b,m):
 if a!=b: raise RuntimeError(f"{m}:{a!r}!={b!r}")

def rkm(rows,p):
 pv={}
 for raw in rows:
  r=[v%p for v in raw]
  for i,a in enumerate(r):
   if a:
    if i not in pv: pv[i]=r if a==1 else [((p-1)*x)%p for x in r]; break
    r[:]=[(x-a*y)%p for x,y in zip(r,pv[i])]
 return len(pv)

rk3=lambda rows: rkm(rows,3)
nrw=lambda r: r if next((v for v in r if v),1)==1 else tuple((2*v)%3 for v in r)

def p6(rows):
 a,pv,us=[list(r)+[int(i==j) for j in range(6)] for i,r in enumerate(rows)],[],set()
 for r in range(6):
  ar=a[r]; c=next((j for j in range(7) if j not in us and ar[j]),-1)
  if c<0: return None
  us.add(c); pv.append(c)
  if ar[c]==2: ar[:]=[(2*x)%3 for x in ar]
  for k in range(6):
   if k!=r and a[k][c]: a[k]=[((x-y) if a[k][c]==1 else (x+y))%3 for x,y in zip(a[k],ar)]
 cl,kv,r0=next(j for j in range(7) if j not in us),[0]*7,[[0]*6 for _ in range(7)]; kv[cl]=1
 for i,p in enumerate(pv): kv[p],r0[p]=(-a[i][cl])%3,a[i][7:]
 return tuple(kv),[tuple(r0[r][j] for r in range(7)) for j in range(6)]

def f6(pf,w):
 if not pf: return None
 kv,r0c=pf; dv=sum(x*y for x,y in zip(w,kv))%3
 if not dv: return None
 ks=kv if dv==1 else tuple((2*x)%3 for x in kv)
 return [ks]+[rc if not dt else tuple(((x-y) if dt==1 else (x+y))%3 for x,y in zip(rc,ks))
              for rc in r0c for dt in (sum(x*y for x,y in zip(w,rc))%3,)]

inv7=lambda bm: f6(p6(bm[:6]),bm[6])

def mx(pl,c):
 nx={}
 for m,v in pl.items():
  for i,ci in enumerate(c):
   if ci and not (m&(1<<i)): nx[m+(1<<i)]=(nx.get(m+(1<<i),0)+v*ci)%3
 return {k:v for k,v in nx.items() if v}

def px(cs):
 p={0:1}
 for c in cs: p=mx(p,c)
 return p

def pkr(cs,k):
 ms=[m for m in range(1<<len(cs[0])) if m.bit_count()==k]
 return ms,[[p.get(m,0) for m in ms] for sb in cb(cs,k) for p in (px(sb),) if p]

def dp(bm):
 d=len(bm); pi,eqs={(m,n):i for i,(m,n) in enumerate((m,n) for m in range(d) for n in range(d) if m!=n)},[]
 for a in range(d):
  sz=[0]*len(pi)
  for k in range(d):
   rw=[0]*len(pi)
   for m in range(d):
    if m!=k: rw[pi[(m,k)]],rw[pi[(k,m)]]=(bm[m][a]**2)%3,(-bm[k][a]*bm[m][a])%3
   eqs.append(rw)
   if bm[k][a]: sz=[(s+bm[k][a]*x)%3 for s,x in zip(sz,rw)]
  check(not any(sz),"sz")
 return len(pi)-rk3(eqs)

def sf(bm):
 d,b2=len(bm),[[(x*x)%3 for x in r] for r in bm]
 return sum(len(z)-(rk3([[b2[m][c] for c in z] for m in range(d)]) if z else 0) for k in range(d) for z in ([c for c in range(d) if not b2[k][c]],))

G6,_gp=[],0
for _i in range(1,64):
 _g=_i^(_i>>1); _d=_gp^_g; _gp=_g
 G6.append((_d.bit_length()-1,1 if (_g&_d) else 2,1 if (6-_g.bit_count())%2==0 else 2))

def nz6(cols):
 for cs in cb(cols,6):
  s0=s1=s2=s3=s4=s5=s6=a0=a1=a2=a3=a4=a5=a6=0
  for c,m,sg in G6:
   c0,c1,c2,c3,c4,c5,c6=cs[c]
   s0,s1,s2,s3,s4,s5,s6=(s0+m*c0)%3,(s1+m*c1)%3,(s2+m*c2)%3,(s3+m*c3)%3,(s4+m*c4)%3,(s5+m*c5)%3,(s6+m*c6)%3
   p1,q5=s0*s1,s6*s5; p2,q4=p1*s2,q5*s4; p3,q3=p2*s3,q4*s3; p4,q2=p3*s4,q3*s2
   a0,a1,a2,a3,a4,a5,a6=a0+sg*q2*s1,a1+sg*s0*q2,a2+sg*p1*q3,a3+sg*p2*q4,a4+sg*p3*q5,a5+sg*p4*s6,a6+sg*p4*s5
  if any(x%3 for x in (a0,a1,a2,a3,a4,a5,a6)): return True
 return False

def vs(pl):
 mk=[sum(1<<c for c,v in enumerate(r) if v) for r in pl]
 for ri in cwr(range(len(pl)),7):
  ms=[mk[i] for i in ri]
  if all(sum((m>>c)&1 for m in ms)>=2 for c in range(7)):
   for sm in range(1,128):
    u=0
    for r in range(7):
     if (sm>>r)&1: u|=ms[r]
    if u.bit_count()<sm.bit_count(): break
   else:
    mat=tuple(pl[i] for i in ri)
    if rk3(mat)==3: yield ri,mat

def bfs(adj,st,ok):
 dt,q,ly={st:0},deque([st]),{}
 while q:
  u=q.popleft(); ly.setdefault(dt[u],[]).append(u)
  for v in adj[u]:
   if v in ok and v not in dt: dt[v]=dt[u]+1; q.append(v)
 return dt,ly

def ced(adj,ts):
 out=[]
 for t in ts:
  sn,q=set(),deque(adj[t])
  while q:
   u=q.popleft()
   if u not in sn:
    sn.add(u)
    if u in ts: out.append((t,u))
    else: q.extend(adj[u])
 return out

def md():
 adj,nx={},[0]
 def add(k=1):
  vs=[*range(nx[0],nx[0]+k)]; nx[0]+=k; adj.update((v,[]) for v in vs)
  return vs[0] if k==1 else vs
 def chn(ln,hd):
  p=[hd,*add(ln)]
  for i in range(ln): adj[p[i]].append(p[i+1])
  return p
 def fan(rt,d):
  cur=[rt]
  for _ in range(d): cur=[c for p in cur for ab in (add(2),) for _ in (adj[p].extend(ab),) for c in ab]
  return cur
 def bmg(cur):
  cur=[*cur]
  while len(cur)>1:
   cur=[cur[i] if i+1==len(cur) else (lambda m:(adj[cur[i]].append(m),adj[cur[i+1]].append(m),m)[2])(add()) for i in range(0,len(cur),2)]
  return cur[0]
 return adj,add,chn,fan,bmg

idg=lambda g: max(Counter(v for vs in g.values() for v in vs).values())

def rm6():
 vc,rc=5,[]
 for sz in (8,16):
  fr,kp=Counter(),0
  while True:
   rm=sorted(range(sz),key=lambda x:(fr[x],x))[:sz-3]
   if not all(fr[x]<vc for x in rm): break
   fr.update(rm); check(4*len(rm)>sz,"qt"); kp+=1
  rc.append(kp)
 same(tuple(rc),(8,6),"4V")
 ko=[]
 for d0 in (1,2,3):
  q=2*d0*(2*d0+1); ps=range(0,(3*q)//2+1,d0)
  bt=max(min(q+rh-s1,q-(gm*(d0+1))//d0-max(0,s1-q))-rh+s1+gm+s2 for gm in ps if gm<=q for s1 in ps for s2 in ps if s2<=q for rh in ps if gm+s2-rh<=q)
  same(F(bt,q),F(5*d0+2,2*d0+1),"LP"); ko.append(F(bt,q))
 ua,uadd,uch,ufan,ubmg=md(); utp,ubt,urs,c1s,mgs,ends=[],[],[],[],[],[[],[]]
 for _ in range(2):
  tk,(ur,ufd)=uadd(2),uadd(2); utp+=tk; ua[ubmg(tk)].extend((ur,ufd)); urs.append(ur)
  for a,fl in enumerate(ufan(ufd,1)):
   sp,c=uch(5,ur)[1:],uch(5,fl)[-1]; c1s.append(c)
   for sv,pv in zip(ufan(c,3)[:5],sp): ua[sv].append(pv)
   ufan(c,4); uch(5,c); ends[a].append(sp[-1])
 for pq in ends: mg,bk=ubmg(pq),uadd(2); mgs.append(mg); ua[mg].extend(bk); ubt+=bk
 same(idg(ua),2,"ui"); uts={*utp,*ubt}; uds=set(ua)-uts
 urch=[bfs(ua,t,uds)[0] for t in utp]; rem,cut={u for u in uds if sum(u in r for r in urch)<=2},set()
 for c in c1s:
  ann=set(bfs(ua,c,rem)[1].get(5,())); same(len(ann),1,"tl"); cut|=ann; rem-=ann|set(bfs(ua,c,rem)[0])
 dbp,dhb=(sum(t in utp and w in ubt for t,w in ced(ua,uts|h)) for h in (cut,{*urs,*mgs}))
 same((len(cut),dbp,dhb),(4,16,0),"bp")
 fn=((0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2))
 fa,fadd,fch,ffan,fbmg=md(); ftp,fbt,lh,sps,lt,ptp=[],[],[],[],[],fadd(7)
 for p in ptp: t=fadd(); ftp.append(t); fa[t].append(p)
 po=[ffan(p,2) for p in ptp]
 for pts in fn: ch=fch(3,fbmg([po[p].pop() for p in pts])); lh.append(ch[0]); sps.append(frozenset(ch)); lt.append(ffan(ch[-1],2))
 same((sum(map(len,sps)),len(set().union(*sps))),(28,28),"S+")
 for p in range(7): bp,b=fbmg([lt[i].pop() for i,pts in enumerate(fn) if p in pts]),fadd(); fa[bp].append(b); fbt.append(b)
 same(idg(fa),2,"Fi"); ftm={*ftp,*fbt}; eno,ewh=len(ced(fa,ftm)),ced(fa,ftm|set(lh))
 hhc=sum(u in lh and v in lh for u,v in ewh); same((eno,len(ewh),hhc),(49,42,0),"Fn")
 fd=set(fa)-ftm; frch=[bfs(fa,t,fd) for t in ftp]
 wa0,cv={v:sum(v in dt for dt,_ in frch) for v in fd},{v:sum(w in fbt for u,w in ced(fa,ftm|{v}) if u==v) for v in fd}
 lr3=sum(cv[v] for _,ly in frch for d in (1,2,3) for v in ly.get(d,()) if wa0[v]<=2)
 la=sum(cv[v] for _,ly in frch for d,vs in ly.items() if d>=1 for v in vs if wa0[v]<=2)
 rhs=sum(wa0[v]*cv[v] for v in fd if wa0[v]<=2); same((lr3,la,rhs),(168,210,210),"pf")
 wa,wadd,wch,wfan,wbmg=md(); tu,uh,qhs,qts=wadd(2),wadd(),[],[]; wtp=[*tu]
 for t in tu: wa[t].append(uh)
 for u in wfan(wch(2,uh)[-1],2):
  th,qh,ts=wadd(2),wadd(),wadd(); wtp+=[*th,ts]
  for t in th: wa[t].append(qh)
  qp=wch(3,qh); qhs.append(qh); qts.append(qp[-1]); wa[ts].append(qp[2]); wa[u].append(qp[-1])
 zm,wbt=wbmg(qts),wadd(2); wa[zm].extend(wbt); same(idg(wa),2,"Wd")
 wtm={*wtp,*wbt}; etl,ehd=ced(wa,wtm|{uh,*qts}),ced(wa,wtm|{uh,*qhs})
 hht,tth,est=sum(u in {uh,*qts} and v in {uh,*qts} for u,v in etl),sum(u in wtp and v in wbt for u,v in ehd),len(ced(wa,wtm|{uh,zm}))
 same((hht,len(etl),tth,est),(4,26,8,17),"du")
 return ((tuple(rc),tuple(ko),(len(cut),dbp,dhb)),((eno,len(ewh),hhc),(lr3,rhs),(hht,len(etl),tth,est)))

def pm7():
 dec=lambda s: tuple(tuple(map(int,w)) for w in s.split())
 reps=((1,1,5,0,0,4,"1100000 1011111 1111111 0011112 0011121 0011211 0012111",0),
       (1,2,4,1,2,3,"1000000 0110000 0120000 0001111 0001122 0001212 1121221",1),
       (1,3,3,1,2,2,"1000000 0111000 0112000 0000111 0000112 1121121 1212122",1),
       (2,2,3,1,2,2,"1100000 0011000 0012000 0000111 0000112 1211121 1221212",1))
 p3l,fll=[],[]
 for d1,d2,d3,k1,k2,k3,bs,pu in reps:
  bm=dec(bs); cs=inv7(bm); check(cs and rk3([[x*x%3 for x in r] for r in bm])==3,"r3")
  ap,fl=dp(bm),sf(bm); check(ap>=fl,"fl")
  if pu: same((ap,fl),(k1*(d2+d3-2)+k2*(d1+d3-2)+k3*(d1+d2-2),)*2,"cf")
  p3l.append(ap); fll.append(fl); m3s,r3=pkr(cs,3); rk,lo=rk3(r3),0
  for dt in (d1,d2,d3):
   if dt>=3: mj=((1<<dt)-1)<<lo; same(rk3(r3+[[int(t==i) for t in range(35)] for i,m in enumerate(m3s) if (m&mj)==m]),rk,"A3")
   lo+=dt
 at3,cld=[v for v in pr((0,1),repeat=3) if any(v)],set()
 for k in range(3,8):
  sk=[*pm(range(k))]
  for sb in cb(at3,k):
   if rk3(sb)==3:
    vs0=[vl for c in pr((0,1,2),repeat=3) for vl in (tuple(sum(x*y for x,y in zip(c,a))%3 for a in sb),) if any(vl) and max(vl)<2]
    cld.add((k,len(vs0),min(tuple(sorted(tuple(v[p[i]] for i in range(k)) for v in vs0)) for p in sk)))
 byk,g6r=Counter(k for k,_,_ in cld),sorted({nv for k,nv,_ in cld if k>=6})
 same((len(cld),tuple(byk[k] for k in range(3,8)),tuple(g6r)),(14,(1,4,5,3,1),(3,)),"14f")
 v5=[v for v in pr((0,1,2),repeat=5) if sum(map(bool,v))>=2 and next(x for x in v if x)==1]
 m35,vi,wt5=[m for m in range(32) if m.bit_count()==3],{v:i for i,v in enumerate(v5)},[sum(map(bool,v)) for v in v5]
 cv3=lambda pqs,c: [[p.get(m,0) for m in m35] for pq in pqs for p in (mx(pq,c),) if p]
 le2=eq3=eq3p=0
 for w0 in range(2,6):
  c0=(1,)*w0+(0,)*(5-w0); cd=[i for i,w in enumerate(wt5) if w>=w0 and v5[i]!=c0]
  st0=[[vi[nrw(tuple([v[a[j]] for j in range(w0)]+[(v[b[j]]*s[j])%3 for j in range(5-w0)]))] for v in v5] for a in pm(range(w0)) for b in pm(range(w0,5)) for s in pr((1,2),repeat=5-w0)]
  dn1=set()
  for i1 in cd:
   if i1 not in dn1:
    c1,st1,p01,cd2,sn2=v5[i1],[tb for tb in st0 if tb[i1]==i1],px((c0,v5[i1])),[i for i in cd if i not in dn1 and i!=i1],set()
    dn1.update(tb[i1] for tb in st0)
    for i2 in cd2:
     if i2 not in sn2:
      rem3,c2=[i for i in cd2 if i not in sn2 and i!=i2],v5[i2]; sn2.update(tb[i2] for tb in st1)
      if rk3((c0,c1,c2))==3:
       p2s,r0=(p01,px((c0,c2)),px((c1,c2))),cv3((p01,),c2)
       v3s=[(v5[i],q) for i in rem3 for q in (r0+cv3(p2s,v5[i]),) if rk3(q)<=3 and rk3((c0,c1,c2,v5[i]))==4]
       for a,(c3,q3) in enumerate(v3s):
        p3s=p2s+(px((c0,c3)),px((c1,c3)),px((c2,c3)))
        for c4,_ in v3s[a+1:]:
         rk=rk3(q3+cv3(p3s,c4))
         if rk<=3 and rk3((c0,c1,c2,c3,c4))==5:
          le2+=int(rk<=2)
          if rk==3: eq3+=1; c5=(c0,c1,c2,c3,c4); eq3p+=int(rk3(pkr(c5,4)[1])==2 and rk3(pkr(c5,5)[1])==0)
 same((le2,eq3,eq3p),(0,3,3),"GL5")
 def pcf(d1,d2,d3):
  bs=((1,)*d1+(0,)*(d2+d3),(0,)*d1+(1,)*d2+(0,)*d3,(0,)*(d1+d2)+(1,)*d3)
  pl=[(tm,v) for tm in range(1,8) for v in (tuple(sum(bs[j][c] for j in range(3) if (tm>>j)&1) for c in range(7)),) if sum(v)>=2]
  return [Counter(pl[i][0] for i in ri) for ri,_ in vs([v for _,v in pl])]
 cf5=pcf(1,1,5)
 bf4=sum(c[2]<2 and c[3]<3 and c[4]<4 and c[2]+c[4]+c[6]<6 and c[4]+c[5]<5 and c[2]+c[3]<3 and not c[1] for c in pcf(1,2,4))
 ck2,gr8=sum(c[3]==2 for c in cf5),0
 for c in cf5:
  if c[3]==1: gr8+=int(c[4]>=4)
  elif not c[3]:
   k3,k5,k6,k7=c[4],c[5],c[6],c[7]; s1,s2,kp,b7=k5+k7,k6+k7,2*max(0,k3-1)+max(0,k5-1)+max(0,k6-1),int(k7>0)
   gr8+=int(any(kp+min(1+int(k3+k6>0),s1-r1)+min(1+int(k3+k5>0),s2-r2)>=8 for r1 in range(1,min(5,s1)+1) if s1-r1<=1+b7 and (k3+k6 or r1==5) for r2 in range(1,min(5,s2)+1) if s2-r2<=1+b7 and (k3+k5 or r2==5) and r1+r2>=5-k3+b7))
 k3p,s5=[(1,)+r for r in pr((1,2),repeat=4)],[*pm(range(5))]
 ki,k3f={v:i for i,v in enumerate(k3p)},[(0,0)+v for v in k3p]
 u,ws,nz2=(1,)*5,((2,1,1,1,1),(2,2,1,1,1),(2,2,2,1,1),(2,2,2,2,1)),[v for v in pr((0,1,2),repeat=2) if any(v)]
 tops={((1,0)+u,(2,0)+u,(0,1)+w,(0,2)+w) for w in ws[:2]}
 for w in ws:
  for plk,m in (([(1,1)+(0,)*5,(1,0)+w]+[v+u for v in nz2],3),([(1,0)+w,(2,0)+w]+[v+u for v in nz2 if v[0]],4)):
   for tp in cb(plk,m):
    if rk3(tp)==m and all(sum(tp[r][c]!=0 for r in range(m))>=2 for c in (0,1)):
     tops.add(min(tuple(sorted(nrw(((r[sw]*s0)%3,(r[1-sw]*s1)%3)+r[2:]) for r in tp)) for sw in (0,1) for s0 in (1,2) for s1 in (1,2) if not sw or all(r[2:] in ((0,)*5,u) for r in tp)))
 d8t=i5=z5=sv5=0
 for top in sorted(tops):
  mp,sn,dok=[[1<<ki[nrw(tuple(v[q[j]] for j in range(5)))] for v in k3p] for q in s5 if all(r[2+q[j]]==r[2+j] for r in top for j in range(5))],set(),None
  for ck in cb(range(16),7-len(top)):
   mk=sum(1<<i for i in ck)
   if mk not in sn:
    sn.update(sum(tb[i] for i in ck) for tb in mp); bm=top+tuple(k3f[i] for i in ck); cs=inv7(bm)
    if cs:
     if dok is None:
      dok=dp(bm)>=8; d8t+=int(dok)
      if not dok: break
     i5+=1
     if all(c.count(0)<6 for c in cs) and not nz6(cs): z5+=1; sv5+=int(rk3(pkr(cs,5)[1])<=4)
 bk6,s7,sg6={},[*pm(range(7))],[(1,)+s for s in pr((1,2),repeat=6)]
 for bs in ("000111 011001 101010","000111 011001 101011","000111 011011 101101"):
  bt=dec(bs)
  for d0 in range(6):
   br=[r+(r[d0],) for r in bt]
   pl=[v for v in sorted({tuple(sum(cf[r]*br[r][c] for r in range(3))%3 for c in range(7)) for cf in pr((0,1,2),repeat=3) if any(cf)}) if max(v)<2 and sum(v)>=2]
   for _,mat in vs(pl): bk6.setdefault((tuple(sorted(map(sum,mat))),tuple(sorted(sum(mat[r][c] for r in range(7)) for c in range(7)))),set()).add(mat)
 orbs6=sorted(min(orb) for mats in bk6.values() for sn in (set(),) for mat in sorted(mats) if mat not in sn for orb in ({tuple(sorted(tuple(r[p[c]] for c in range(7)) for r in mat)) for p in s7},) if not sn.update(orb))
 def orep(plk,cds,gs,ti,prv=()):
  out,omp={},{}
  for mk,sb in cds:
   if mk not in omp:
    orb=[sum(g[ti][i] for i in sb) for g in gs]; cn=min(orb)
    for o in orb: omp[o]=cn
    ci=[i for i in range(len(plk)) if (cn>>i)&1]; rws=prv+tuple(plk[i] for i in ci)
    if rk3(rws)==len(rws): out[cn]=rws,[g for g in gs if sum(g[ti][i] for i in ci)==cn]
  return out,omp
 def aud(mat):
  rc,cw=Counter(mat),[sum(mat[r][c] for r in range(7)) for c in range(7)]
  r0,r1,r2=sorted(rc,key=lambda r:(-rc[r],-sum(r),r)); m0,m1,m2=rc[r0],rc[r1],rc[r2]
  pls=[[tuple((1 if c==nz[0] else mp[c]) if rt[c] else 0 for c in range(7)) for vs0 in pr((1,2),repeat=len(nz)-1) for mp in (dict(zip(nz[1:],vs0)),)] for rt in (r0,r1,r2) for nz in ([c for c in range(7) if rt[c]],)]
  idx,ga=[{v:1<<i for i,v in enumerate(pt)} for pt in pls],[]
  for p in s7:
   if all(cw[p[c]]==cw[c] and r0[p[c]]==r0[c] for c in range(7)) and tuple(sorted(tuple(r[p[c]] for c in range(7)) for r in mat))==mat:
    f1,f2,f12=tuple(r1[p[c]] for c in range(7))==r1,tuple(r2[p[c]] for c in range(7))==r2,m1==m2 and tuple(r1[p[c]] for c in range(7))==r2
    for s in sg6:
     tr=lambda t:[idx[t][nrw(tuple((v[p[c]]*s[c])%3 for c in range(7)))] for v in pls[t]]
     ga.append((tr(0),tr(1) if f1 else None,tr(2) if f2 else None,[idx[1][nrw(tuple((v[p[c]]*s[c])%3 for c in range(7)))] for v in pls[2]] if f12 else None))
  cd0=[(1+sum(1<<i for i in ck),(0,)+ck) for ck in cb(range(1,len(pls[0])),m0-1)]
  c1v,c2v=([(sum(1<<i for i in s),s) for s in cb(range(len(pls[t])),mt) if rk3(tuple(pls[t][i] for i in s))==mt] for t,mt in ((1,m1),(2,m2)))
  ic=zc=sc=0
  for rw0,st0 in orep(pls[0],cd0,ga,0)[0].values():
   s01,msw=[g for g in st0 if g[1]],[g[3] for g in st0 if g[3]]
   c1d,o1m=orep(pls[1],c1v,s01,1,rw0)
   for cn1,(r01,st1) in c1d.items():
    mp2,pfs,sn2=[g[2] for g in st1 if g[2]],{0:p6(r01)} if m2==1 else {},set()
    for mk2,sb2 in c2v:
     if mk2 not in sn2:
      a,b=(0,sb2[0]) if m2==1 else sb2
      for tb in mp2: sn2.add(tb[b] if m2==1 else (tb[a]|tb[b]))
      if msw and any(o1m[t12[b] if m2==1 else (t12[a]|t12[b])]<cn1 for t12 in msw): continue
      if a not in pfs: pfs[a]=p6(r01+(pls[2][a],))
      cs=f6(pfs[a],pls[2][b])
      if cs:
       ic+=1
       if all(c.count(0)<6 for c in cs) and not nz6(cs): zc+=1; sc+=int(rk3(pkr(cs,5)[1])<=4)
  return ic,zc,sc
 i7,z7,s7v=aud(dec("0001111 0001111 0001111 0110011 0110011 1010101 1010101"))
 a6=i6=z6=s6=0
 for mat in orbs6:
  if any((sum(r)==3 and c==3) or (sum(r)==4 and c==4) for r,c in Counter(mat).items()): a6+=1
  else: ic,zc,sc=aud(mat); i6,z6,s6=i6+ic,z6+zc,s6+sc
 same(((d8t,i5,z5,sv5),(i7,z7,s7v),(len(orbs6),a6,i6,z6,s6)),((26,1101,3,0),(257,5,0),(34,9,58635,33,0)),"67")
 return ((tuple(p3l),tuple(fll),(len(cld),tuple(byk[k] for k in range(3,8)),g6r[0])),
         ((le2,eq3,eq3p),(len(cf5),ck2,gr8,d8t,i5,z5,sv5,bf4)),
         ((i7,z7,s7v),(len(orbs6),a6,i6,z6,s6)))

def das():
 u5,gp=[[int(j>=i) for j in range(5)] for i in range(5)],((1,0),(0,1),(1,1),(2,3),(3,4))
 rk2,r3=rkm(u5,2),rk3(u5)
 k6=sum(all(sum(x[i]*gp[i][j] for i in range(5))%6==0 for j in range(2)) for x in pr(range(6),repeat=5))
 check(len({tuple(sum(u5[r][i]*gp[i][j] for i in range(5))%6 for j in range(2)) for r in range(5)})==5,"k6")
 same((rk2,r3,k6),(5,5,216),"ct")
 mi=[[1]*3 for _ in range(3)]
 rki,nzi,tri,crt=rk3(mi),sum(x!=0 for r in mi for x in r),sum(mi[i][i] for i in range(3))%3,{((c*3)%6,(c*2)%6) for c in range(6)}
 same((rki,nzi,tri,len(crt)),(1,9,0,6),"is")
 fc=[v for v in pr((0,1),repeat=3) if any(v)]
 mxa,d14,d15=max(Counter(fc).values()),(14+6)//7,(15+6)//7; same((d14,d15),(2,3),"d15")
 h22,gsh=((1,1,0,0),(1,2,0,0),(0,0,1,1),(0,0,1,2)),((1,0,1,0),(0,1,0,1),(0,1,1,0),(1,0,0,2))
 check(rk3(gsh)==4,"sh")
 hgc=[tuple(sum(h22[r][k]*gsh[k][c] for k in range(4))%3 for r in range(4)) for c in range(4)]
 ph,ps=(tuple(rk3(pkr(cs,k)[1]) for k in range(1,5)) for cs in ([*zip(*h22)],hgc))
 same((len(fc),mxa,d15*5,ph,ps),(7,1,15,(4,4,0,0),(4,5,4,0)),"s2")
 return ((rk2,r3,k6),(rki,nzi,tri,len(crt)),(len(fc),mxa,d15*5,ph,ps))

def evidence():
 return dict(resmod6=rm6(),perm7=pm7(),da_stop=das())

EXP={
 "resmod6":(((8,6),(F(7,3),F(12,5),F(17,7)),(4,16,0)),((49,42,0),(168,210),(4,26,8,17))),
 "perm7":(((8,13,12,13),(4,13,12,13),(14,(1,4,5,3,1),3)),((0,3,3),(174,48,11,26,1101,3,0,234)),((257,5,0),(34,9,58635,33,0))),
 "da_stop":((5,5,216),(1,9,0,6),(7,1,15,(4,4,0,0),(4,5,4,0))),
}

def data_checks():
 w=evidence(); tests={k:(lambda z,k=k:z[k]==EXP[k]) for k in EXP}; corrupt={}
 for lbl,key,pos,sb,val in (
  ("LP","resmod6",0,1,(F(5,2),F(8,3),F(11,4))),("Fano","resmod6",1,0,(49,49,0)),
  ("Dual","resmod6",1,2,(0,26,8,17)),("P3p","perm7",0,0,(7,13,12,13)),
  ("GL5","perm7",1,0,(1,3,3)),("At67","perm7",2,1,(34,9,58635,33,1)),
  ("Cut6","da_stop",0,2,36),("CRT","da_stop",1,3,2),
 ):
  pt,sp=list(w[key]),list(w[key][pos]); sp[sb]=val; pt[pos]=tuple(sp); corrupt[lbl]=key,{**w,key:tuple(pt)}
 same(len(corrupt),8,"cr")
 return w,tests,corrupt

def main():
 w,tests,corrupt=data_checks()
 for k,fn in tests.items(): check(fn(w),k)
 for exp,cand in corrupt.values(): same(next((k for k,fn in tests.items() if not fn(cand)),None),exp,"fl")
 for k,v in w.items(): print(k,v)
 print("targeted",len(corrupt))

if __name__=="__main__":
 main()
