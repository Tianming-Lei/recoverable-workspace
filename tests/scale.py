# SPDX-License-Identifier: Apache-2.0
"""Exact integer dry run. N bits are never allocated. Display decimals only after tests."""
import csv
from fractions import Fraction as Q
assert __debug__
def up(n,k):return (n+k-1)//k
def lg(n):return n.bit_length()-1
def rate(S,r,L):return float(Q(S-L*r,r))
def simulate(d,c,j,step):
 L=1<<d; N=1<<L; S=N; X=N//L; b=L*c; M=N//3; n=(M-1)//2
 h=lg(M)-2; v=h-2; I=S//(b-1); e=M.bit_length()
 P=1<<j
 p=max(i for i in range(j+1) if 4*(1<<i)*I<M)
 Y=b-L-p+8
 q=max(i for i in range(h.bit_length()) if (1<<i)*up(I*Y,h-1+i)+(1<<h)<=n)
 Z=lambda a:up(a*Y,h-1+q)
 W=lambda a:up(S-a*(b-1)+L,v)
 assert (1<<h)+W(0)<=M
 g=up(n,1<<d)
 cost=lambda a:2*e+a*(p+1)+g+(d+1)*Z(a)
 a=I*step//4
 R=a+Z(a)+W(a)
 B=cost(a)
 assert cost(0)<=B<=N and S<=(a*(b-1)//L)*L+W(a)*v
 # Compare against the two-batch theorem with the allowed *physical*
 # per-operation bound (8P+4), not a smaller nominal P.
 T=min(N,(8*P+4)*X);D=N-T;u=min(d,lg(8*P+4))
 g1=up(T,1<<u);g2=up(D,1<<d)
 E=1024*L
 num=(b+d+1)*(L+d+1)
 den=b+d+1+d-u
 minR=max(up((S-E-L-1-g1-g2)*den,num),up(S-E-B-1,L))
 assert minR<=R and R<=N
 # One-run direct stream witness, no address limit (K=2^N).
 slowR=up(S,L+d-6)
 assert (1<<(L-3))+(L//4)*slowR<=(N-1)//2
 # Unrestricted fast read OR overwrite, four physical probes per word.
 lower4=up((S-E-L-1-5*X)*(b+2*d+1),num)
 target=min(Q(B,X),Q((c-1)*d+j,c))
 return [d,L,c,P,step,p,q,float(Q(B,X)),float(target),rate(S,R,L),rate(S,minR,L),rate(S,slowR,L),rate(S,lower4,L),int(slowR<lower4)]
rows=[simulate(d,c,j,step) for d in range(7,17) for c in (2,3,4) for j in range(d+1) for step in range(5)]
with open('scale.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow('d L bOverL P quarter p q BOverX leadingGain groupedGain upperGain directGain upper4Gain directStrictVs4'.split());w.writerows(rows)
print('scale rows',len(rows))
for row in rows:
 if row[0]==16 and row[2]==2 and row[4]==4 and row[3] in (1,256,65536):print(row)

