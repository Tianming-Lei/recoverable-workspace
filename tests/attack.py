# SPDX-License-Identifier: Apache-2.0
"""Finite local adversaries independent of the two C++ implementations."""
from itertools import product
from collections import Counter,deque
from pathlib import Path
from math import comb
import json
out=Path('.')
assert __debug__
s=Counter()
# A one-word example. On the first assignment, one of three rows is chosen
# by the program. Later overwrites all stay there. Before any write the value
# is zero. Closing reconstructs the rank. The externally retained slot includes
# a "none" state. Explore all policies, all histories up to state equivalence.
def adversary():
 for rule in product(range(3),repeat=4):
  s['policies']+=1
  # state stores (slot, stored message, physical write mask)
  todo=deque([(-1,0,0)]); known=set(todo)
  while todo:
   slot,y,paid=todo.popleft()
   for z in range(4):
    dest=slot if slot>=0 else rule[z]
    nxt=(dest,z,paid|(1<<dest))
    assert nxt[2].bit_count()<=1
    if nxt not in known:known.add(nxt);todo.append(nxt)
    s['transitions']+=1
    if paid:assert paid==nxt[2]
  s['states']+=len(known)
  s['no_common_set_before_prefix']+=len(set(rule))>1
  s['three_way_union']+=len(set(rule))==3
  # Choose a canonical maximum prefix by trying assignment 0. A host-dependent
  # rotation changes the selected physical address across hosts.
  for mode in ('read','overwrite'):
   seen1=set();seen2=set()
   for low in product(range(4),repeat=3):
    rows=[4*i+v for i,v in enumerate(low)]
    index=(rule[0]+sum(low))%3
    for y,z in product(range(4),repeat=2):
     before=list(rows);before[index]^=y*4;after=list(before)
     if mode=='overwrite':after[index]=rows[index]^(4*z)
     # Optional read of an unpaid row before first touch of the paid row.
     i=(index+1+(z&1))%3 if mode=='overwrite' else (index+1)%3
     path=(i,index,3-i-index)
     one=(low,z if mode=='read' else y,index,
          (before if mode=='read' else after)[index])
     two=(z,index,tuple(before[i]&3 for i in path),before[index]>>2)
     assert one not in seen1 and two not in seen2
     seen1.add(one);seen2.add(two)
     s[mode+'_triples']+=1
   assert len(seen1)==len(seen2)==1024
 # An invalid variant sends relative post values without identifying *which*
 # paid row changed. Reproduce a collision after a prefix reaching two rows.
 # Host 0,1,2. Two old high symbols were both zeroed. Either replacement
 # stores symbol 3 at just one of the first two addresses. The relative changed
 # list alone is the same. Both resulting snapshots are distinguishable.
 base=(0,0,8)
 ends=[(12,0,8),(0,12,8)]
 assert ends[0]!=ends[1] and len({tuple(y for x,y in zip(base,a) if x!=y) for a in ends})==1
 s['missing_physical_mask_collision']=1
def finite():
 # Standalone integer cut, varying candidate r. Capped sum for high j.
 H=27;N=1<<H;S=77760;T=11520;E=1728
 assert (N-1)//2-((1<<25)+2047*(1<<14))==16383
 for r in range(1,2062):
  # For j<=1369 use one 2061-bit mask per label and at most 1369 words.
  terms=[r+54*1369]+[1440+31*j+1024+45*(r-j) for j in range(1370,r+1)]
  assert sum(1<<p for p in terms) < (1<<(S-E))
  s['excluded_positive_r']+=1
  if r==2061:s['worst_class_exponent']=max(terms)
 # Test the exact combinatorial vs the blocked second code at tiny sizes.
 # No logs, no float and no construction used.
 for n in range(2,20):
  h=(n-1).bit_length()
  for T in range(n+1):
   D=n-T
   for u in range(4):
    for d in range(u,5):
     m1=(T+2**u-1)>>u;m2=(D+2**d-1)>>d
     for r in range(n+1):
      for j in range(min(T,r)+1):
       a=comb(T,j)*2**(h*j)
       b=sum(comb(D,i)*(2**h-1)**i for i in range(min(D,r-j)+1))
       assert a*b<=1<<(m1+m2+(h+u+1)*j+(h+d+1)*(r-j))
       s['exact_prefix_tail_counts']+=1
def capacity():
 # Constructive worst-case minute examples: all endpoints under a small bit cap.
 for H in range(2,10):
  for G in [1,2,4,8,16]:
   for x in range(1<<H):
    for y in range(x,1<<H):
     drop=next(i for i in range(H) if (y>>i)-(x>>i)<=G)
     assert (1<<drop)*G<=G+2*(y-x)
     if drop:assert (y-x)>G*(1<<(drop-1))
     s['endpoint_tests']+=1
 # Counterexample to replacing the difference of rounded endpoints by
 # the rounded difference: two rejections for a group needing one survivor.
 x,m,y=1,2,4
 assert (y-x)>>1==1 and (y>>1)-(x>>1)==2
 assert len({x>>1,m>>1,y>>1})==3
 s['rounding_rejection_example']=1
adversary();finite();capacity()
(out/'attacks.json').write_text(json.dumps(dict(s),indent=2)+'\n')
print(s)

