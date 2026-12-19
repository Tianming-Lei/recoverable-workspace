# SPDX-License-Identifier: Apache-2.0
"""Recompute layouts and matched sample statistics from actual session rows."""
from pathlib import Path
from collections import defaultdict
import csv,json
assert __debug__
def up(n,k): return (n+k-1)//k
def lg(x): return x.bit_length()-1
groups=defaultdict(list)
cases=defaultdict(dict)
sweep=defaultdict(list)
with open('sessions.csv') as f:
 for x in csv.DictReader(f):
  x={k:(v if k=='method' else int(v)) for k,v in x.items()}
  kind=x['method']
  N,m,k,w,b,t,P,G=[x[k] for k in 'N m k w b t P G'.split()]
  assert t*8==x['operations'] and x['distinct']==x['a']+x['z']+x['r']
  key=(N,m,k,w,b,t,x['tail'],x['shape'])
  L=max(m,N-m)
  if kind in ('sweep','group'):
   h=lg(L//3)-2;M=L//3;n=(M-1)//2
   I=t*w//(b-1); a=x['a'];d=lg(k)
   p=max(i for i in range(k) if 2**i<=min(k,P) and 4*2**i*I<M)
   assert G==1<<p
   Y=b-k-p+8
   q=max(i for i in range(h) if 2**i<=h and 2**i*up(I*Y,h-1+i)+2**h<=n)
   z=lambda a:up(a*Y,h-1+q)
   cost=lambda a:2*M.bit_length()+a*(p+1)+up(n,2**d)+(d+1)*z(a)
   assert a==max(i for i in range(I+1) if cost(i)<=x['B'])
   assert x['cost']==cost(a) and x['z']==z(a) and x['r']==up(t*w-a*(b-1)+w,h-2)
   assert x['sumLoss']<=8*a and x['maxLoss']<k
   assert x['spares']==z(a)-up(a*(b-k-p)+x['sumLoss'],h-1+q)
   assert x['maxRead']<=8*G+2 and x['maxWrite']<=8*G+4
   assert x['opening']+x['closing']<=32*N
  if kind=='scan':
   D=max(h-1+g for h in range(2,k+1) for g in range(w+1) if 2**h+up(t*w,h-1+g)*2**g<=(L-1)//2)
   assert x['r']==up(t*w,D)
  if kind=='sweep':
   sweep[(x['shape'],P)].append(x);groups['sweep'].append(x)
  else:
   tag=kind if kind!='group' else f'P{P}'
   assert tag not in cases[key]
   cases[key][tag]=x;groups[tag].append(x)
assert len(cases)==224 and len(sweep)==15
for case in cases.values():
 assert len({x['digest'] for x in case.values()})==1
 assert len(case)==3+next(iter(case.values()))['k'].bit_length()
for seq in sweep.values():
 assert len(seq)==17 and len({x['digest'] for x in seq})==1
 assert all(x['a']<y['a'] and x['B']<y['B'] for x,y in zip(seq,seq[1:]))
assert len({x['digest'] for x in groups['sweep']})==3
def stats(rows):
 s=dict(n=len(rows))
 for k in 'operations distinct reads writes cross sumLoss spares readBatch writeBatch'.split():s[k]=sum(x[k] for x in rows)
 for k in 'maxRead maxWrite maxLoss'.split():s[k]=max(x[k] for x in rows)
 return s
result={k:stats(a) for k,a in groups.items()}
result['total']=stats(sum(groups.values(),[]))
for k in ['V','F87','P1','P16']:
 xs=[t['scan']['distinct']-t[k]['distinct'] for t in cases.values() if k in t]
 result['scan_vs_'+k]=[sum(d<0 for d in xs),xs.count(0),sum(d>0 for d in xs)]
result['comparable']={k:stats([a[k] for a in cases.values() if 'P16' in a]) for k in ('V','F87','P1','P2','P4','P8','P16','scan')}
assert result['total']['n']==1935
Path('matrix.json').write_text(json.dumps(result,indent=2)+'\n')
for name,x in result.items():
 if name!='comparable':print(name,x)

