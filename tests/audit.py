# SPDX-License-Identifier: Apache-2.0
"""Counterexample-directed finite tests. No import of access or layout code."""
from itertools import combinations_with_replacement as cwr,product
from collections import Counter
from math import comb
import json
from pathlib import Path
assert __debug__
s=Counter()
def put(d,key,value):
 assert d.setdefault(key,value)==value
def replay():
 # N=4, H=2, k=w=2, b=4. All low fields free. Store y as a
 # rank-relative high symbol at the selected row. On odd y dirty
 # the unprobed partner too. Closing sets all prefixes back to ranks.
 for read in (False,True):
  code1={};code2={};broken={};badlow={}
  for host in product(range(4),repeat=4):
   for y,z in product(range(4),repeat=2):
    label=(host,y,z)
    hot=2+((host[0]^host[1])&1)
    cold=5-hot
    orig=[4*i+host[i] for i in range(4)]
    m=orig.copy();m[hot]^=y<<2
    paid={hot} if y else set()
    if y&1:m[cold]^=4;paid.add(cold)
    # z can be dummy for a read. The write suffix varies its order by z.
    start=0 if read else z&1
    path=[start,1-start,hot,cold]
    end=m.copy()
    if read:
     assert (m[hot]>>2)^hot==y
     if y==2: # a store, then a repeated read, with unchanged value
      paid.add(start);end[start]=m[start];assert end[start]==m[start]
    else:
     end[hot]=orig[hot]^(z<<2)
     paid.add(hot)
     if z==3:
      paid.add(start);end[start]=0;end[start]=m[start]
     assert (end[hot]>>2)^hot==z
    assert all((end[i]&3)==host[i] for i in range(4))
    j=len(paid.intersection(path[:3]))
    a=tuple((i,m[q]) for i,q in enumerate(path[:3]) if m[q]!=orig[q]) if read else tuple((q,end[q]) for q in range(4) if m[q]!=end[q])
    assert len(a)<=j
    put(code1,(j,host,z if read else y,a),label)
    hi=tuple(1+((m[q]>>2)^q) if q in paid else 0 for q in path[:3])
    low=tuple(m[q]&3 for q in path)
    tail=(m[cold]>>2)^cold
    assert bool(tail)+j<=len(paid)
    put(code2,(j,z,low,hi,tail),label)
    # Decode physical order from previous reveals, not the true hot row.
    hot2=2+((low[0]^low[1])&1)
    restored=[None]*4
    for q,l,h in zip([start,1-start,hot2,5-hot2],low,[max(0,i-1) for i in hi]+[tail]):
     restored[q]=4*(h^q)+l
    assert restored==m
    if not read:
     # Invalid shortcut: retain deltas only where the frozen array
     # already differed. Even conditioning on full prefix loses z.
     invalid=(host,y,tuple((i,v) for i,v in a if m[i]!=orig[i]))
     if broken.setdefault(invalid,label)!=label:s['missed_updates']+=1
     if sum(m[i]!=orig[i] for i in path[:3])<len(a):s['frozen_undercharge']+=1
    s['read_labels' if read else 'overwrite_labels']+=1
  assert len(code1)==len(code2)==4096
 assert s['missed_updates']>0

def groups():
 # All top-H sorted sequences including ties, all chosen low symbols,
 # all replacement bodies for a toy b; one can leave other fields arbitrary.
 for H,G in [(2,1),(3,1),(2,2),(3,2),(2,4)]:
  p=G.bit_length()-1;b=2*H
  for v in cwr(range(1<<H),4*G+1):
   d=next(i for i in range(H) if (v[-1]>>i)-(v[0]>>i)<=G)
   assert 2**d * G<=G+2*(v[-1]-v[0])
   ok=[i for i in range(1,len(v),2) if v[i-1]>>d==v[i+1]>>d][:G]
   assert len(ok)==G
   s['anchor_sequences']+=1
   # For larger groups test every possible location by a singleton xor.
   patterns=product(range(G),repeat=G) if G<4 else [(j,0,0,0) for j in range(G)]
   for lows in patterns:
    loc=0
    for z in lows:loc^=z
    i=ok[loc];base=[(x<<H)|((j*5+3)%2**H) for j,x in enumerate(v)]
    for j,x in zip(ok,lows):base[j]=((base[j]>>p)<<p)|x
    mid=(base[i]>>p)%2**(H+d-p)
    for data in range(1<<(b-1)):
     new=base.copy();new[i]=((1-(base[i]>>(b-1)))<<(b-1))+data
     marks=[j for j in range(1,len(v),2)
            if (new[j-1]>>(b-1))==(new[j+1]>>(b-1))!=(new[j]>>(b-1))]
     assert marks==[i]
     result=ok.index(marks[0])
     for j in ok:
      if j!=i:result^=new[j]%G
     new[i]=(((new[i-1]>>(H+d))<<(H+d))|(mid<<p)|result)
     assert base==new
     s['group_updates']+=1
 # Counterexample to replacing a mean loss bound with a per-group one.
 N=2**20;M=N//3;a=1024;G=1;C=(M-1)//(4*G*a)
 assert 4096<=(N-1)//C
 s['spike_loss']=next(i for i in range(20) if 4096>>i<=1)
 assert (0>>8)!=(2048>>8)!=(4096>>8) and s['spike_loss']>8
 # In a valid group the left neighbor alone can falsely flag an untouched row.
 # Sorted top bits 0,1,1,1,1. Mark at i=3. Testing only the left gives 1,3.
 x=[0,1,1,0,1]
 assert [i for i in (1,3) if x[i]!=x[i-1]]==[1,3]
 assert [i for i in (1,3) if x[i]!=x[i-1]==x[i+1]]==[3]

def bound():
 for n in range(2,25):
  H=(n-1).bit_length()
  for b in [2*H,3*H,4*H]:
   # Count sparse support with an explicit symbol per nonzero.
   def ball(n,k,i):return sum(comb(n,z)<< (z*k) for z in range(min(i,n)+1))
   for T in range(n+1):
    D=n-T
    for d in range(H.bit_length()+1):
     for u in range(d+1):
      g=(T+(1<<u)-1)//(1<<u)+(D+(1<<d)-1)//(1<<d)
      A=b+d+1
      for r in range(n+1):
       tot=0;mx=A*((H+d+1)*r)//(A+d-u)
       for j in range(min(r,T)+1):
        c=min(ball(n,b,j),ball(T,H,j)*ball(D,H,r-j))
        assert c<=1<<(g+mx)
        tot+=c;s['bucket_inequalities']+=1
       assert tot<=1<<(g+mx+r.bit_length())
       s['batch_inequalities']+=1
replay();groups();bound()
print(dict(s))
Path('audit.json').write_text(json.dumps(dict(s),indent=2)+'\n')

