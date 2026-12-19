# SPDX-License-Identifier: Apache-2.0
"""Integer balance and probes. No dependence on the kernels, stage-88 scripts or Lean."""
from pathlib import Path
from math import log2
from fractions import Fraction as F
import csv,json
assert __debug__
R=Path('.')
def ceil(n,d):return (n+d-1)//d
def lg(n):return n.bit_length()-1
def costs(N,m,H,w,b,t,P):
 s=t*w;I=s//(b-1);M=max(m,N-m)//3;n=(M-1)//2;h=lg(M)-2;d=lg(H);v=h-2
 p=lg(min(H,P,(M-1)//(4*I)));gp=1<<p;Y=b-H-p+8
 q=max(z for z in range(lg(h)+1) if (1<<h)+(1<<z)*ceil(I*Y,h-1+z)<=n)
 D=h-1+q
 const=2*M.bit_length()+ceil(n,1<<d)
 def plan(a):
  Z=ceil(a*Y,D);W=ceil(s-a*(b-1)+w,v);J=const+(p+1)*a+(d+1)*Z
  ez=D*Z-a*Y;ew=v*W-(s-a*(b-1)+w)
  assert 0<=ez<D and 0<=ew<v
  rows=a+Z+W
  slack=w+10*a+(H-D+d+1)*Z+(H-v)*W+const+ez+ew
  assert H*rows+J-s==slack>=0
  assert (t-a*(b-1)//w)*w<=W*v and (1<<h)+W<=M
  assert (1<<q)*Z+(1<<h)<=n and 4*gp*a+1<=M
  return J,rows,Z,W
 return I,gp,q,plan,(D,const,p,d,Y)
def verify():
 sessions=[]
 with open(R/'group.csv') as f:
  for row in csv.DictReader(f):
   v={k:int(x) for k,x in row.items()};sessions.append(v)
   N,m,w,b,t,P,B,a=[v[k] for k in 'N m w b t P B a'.split()]
   H=(N-1).bit_length()
   I,G,q,plan,ads=costs(N,m,H,w,b,t,P)
   assert (I,G,q)==(v['I'],v['G'],v['q'])
   assert plan(a)==tuple(v[k] for k in ['price','paid','Z','W'])
   assert plan(a)[0]<=B and (a==I or plan(a+1)[0]>B)
   assert v['max_read']<=8*G+2 and v['max_update']<=8*G+4 and v['loss']<=8*a
   assert v['calls']==9*t and v['snapshots']==6
 assert len(sessions)==1874 and max(x['maxloss'] for x in sessions)==12
 stats={k:sum(x[k] for x in sessions) for k in 'N calls snapshots cross skips a loss'.split()}
 stats.update(sessions=len(sessions),zero=sum(not x['a'] for x in sessions),
  some=sum(0<x['a']<x['I'] for x in sessions),full=sum(x['a']==x['I'] for x in sessions),
  qZero=sum(x['q']==0 for x in sessions),maxLoss=max(x['maxloss'] for x in sessions),
  exactPrice=sum(x['B']==x['price'] for x in sessions),
  smallG=sum(x['G']<1<<lg(min(x['P'],(x['N']-1).bit_length())) for x in sessions))
 print(stats)
 with open(R/'witness.csv') as f:
  ws=list(csv.DictReader(f))
 assert len(ws)==8
 for i in range(4):
  x,y=ws[2*i:2*i+2]
  assert x['method']=='fast' and y['method']=='scan' and x['digest']==y['digest']
  assert int(x['addresses'])==3111 and int(y['addresses'])==2047
  assert int(x['max_read'])<=4 and int(x['max_update'])<=4
  assert int(y['max_read'])<=4*2**27 and int(y['max_update'])<=4*2**27
 stats['witness_calls']=sum(int(x['calls']) for x in ws)
 (R/'summary.json').write_text(json.dumps(stats,indent=2)+'\n')
def sweep():
 rows=[];checked=0
 # Half runs, S=N. L is itself a power of two. The layout is calculated
 # using whole integers and an inverse price, not by evaluating an f fraction.
 for ell in range(7,17):
  H=1<<ell;N=1<<H;X=N//H
  for c in [2,3,5]:
   for i in range(ell+1):
    P=1<<i
    I,G,q,plan,dims=costs(N,N//2,H,H,c*H,X,P)
    D,K,p,d,Y=dims
    full=plan(I)[0]
    # Include both sides of the initial and final description thresholds.
    prices=[K-1,K,K+1,full//4,full//2,3*full//4,full-1,full,full+1,N]
    for B in prices:
     if B<K:
      assert plan(0)[0]>B
      continue
     n=min(I,(B-K)*D//((p+1)*D+(d+1)*Y))
     while plan(n)[0]>B:n-=1
     J,r,_,_=plan(n)
     assert J<=B and (n==I or B<plan(n+1)[0])
     assert min(B,full)-J < p+1+(d+1)*ceil(Y,D)
     # Admissible upper bound for each integral construction with E=1024H.
     # g terms use the true cap 8P+4, not P itself.
     T=min(N,(8*P+4)*X)
     u=min(d,lg(8*P+4));g=ceil(T,1<<u)+ceil(N-T,1<<d)
     assert (N-1024*H)*(c*H+d-u)<=(c*H*(H+d+1)+d-u)*r+c*H*g
     assert N<=1024*H+B+H*r
     checked+=1
     rows.append([ell,H,c,i,G,q,float(F(B,X)),float(F(J,X)),float(F(N-H*r,r)),float(F(H*r+J-N,X)),n==I])
 with open(R/'budgets.csv','w',newline='') as f:
  w=csv.writer(f);w.writerow('lambda L c logP G q BoverX JoverX gain balanceOverX full'.split());w.writerows(rows)
 print('integer budget samples',checked,'balance range',min(x[9] for x in rows),max(x[9] for x in rows))
 # Symbolic paths: avoid allocating N or even L. Choose lambda=2^j, L=2^lambda,
 # P_r=P_w=2^(lambda-j); c=2. Loss j/2 diverges, normalized gain tends to one.
 with open(R/'paths.csv','w',newline='') as f:
  wr=csv.writer(f);wr.writerow(['j','lambda','logP','P_over_L','main_term_loss','normalized_main_gain','oscillating_loss'])
  for j in [2,4,8,12,16,20,24,32,48,64]:
   lam=1<<j
   wr.writerow([j,lam,lam-j,str(F(1,lam)),str(F(j,2)),str(1-F(j,2*lam)),str(F(lam,2) if j%8 else 0)])
verify();sweep()

