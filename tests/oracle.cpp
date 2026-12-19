// SPDX-License-Identifier: Apache-2.0
#include <cstdio>
#include <cstdlib>
#include <utility>
// Independent materialized bit oracle vs unchanged Stage 88 grouped kernel.
#include <vector>
#include <cstdio>
#include <random>
#include <set>
#include <numeric>
#include <fstream>
std::vector<unsigned char> touched;
#include "instrument.hpp"
#include "variable.hpp"
using V=std::vector<U>;
#define ck(x) do {if(!(x)){std::fprintf(stderr,"check failed line %d in case %llu\n",__LINE__,runs);std::exit(3);}}while(0)
U runs=0;
std::ofstream log89("group.csv");
U pow2(U h){return U(1)<<h;}
U low(U h){return pow2(h)-1;}
U ceilq(U a,U b){return (a+b-1)/b;}
U lg(U n){return std::bit_width(n)-1;}
struct Stream{
 std::vector<unsigned char> v;U p=0;
 void add(U x,U n){for(U i=0;i<n;i++)v.push_back((x>>i)&1);}
 U get(U n){U z=0;for(U i=0;i<n;i++)z|=U(v.at(p++))<<i;return z;}
};
void one(U N,U m,U b,U w,U k,U t,U tail,U P,U part,U pat,U margin,bool spike=false){
 const U H=lg(N-1)+1,L=std::max(m,N-m),start=m>=N-m?0:m,M=L/3,n=(M-1)/2,h=lg(M)-2;
 const U I=t*w/(b-1),d=lg(H),e=lg(M)+1;
 ck(I&&w>=k&&k>=H&&b>=k+w);
 U G=1;while(2*G<=P && 2*G<=H && 8*G*I<M)G*=2;
 ck(4*G*I<M);
 U p=lg(G),Y=b-H-p+8,q=0;
 for(U i=0;pow2(i)<=h;i++)if(pow2(h)+pow2(i)*ceilq(I*Y,h-1+i)<=n)q=i;
 U D=h-1+q;
 ck(pow2(h)+ceilq(I*Y,D)*pow2(q)<=n);
 auto price=[&](U a){return 2*e+a*(p+1)+(d+1)*ceilq(a*Y,D)+ceilq(n,pow2(d));};
 U a=I*part/4;
 if(margin==2)a=std::min<U>(I,1);
 U B=margin==1&&a<I?price(a+1)-1:price(a);
 if(margin==3){a=I;B=N;}
 const U A=a*(b-1)/w,Z=ceilq(a*Y,D),W=ceilq(t*w-a*(b-1)+w,h-2);
 ck(pow2(h)+W<=M && W>=t-A && B>=price(a));
 U step=a*4*G,ns=a?(M-1)/step:0;
 V original(N);std::mt19937_64 rng(N+w+b+P+pat+91);
 for(U i=0;i<N;i++){
    U j=i<m?i:i-m,len=i<m?m:N-m;
    U x=pat==0?low(k):pat==1?low(k)*j/len:pat==2?(j>=len/2?low(k):0):
      pat==3?std::min(low(k),j*511):pat==4?low(k)*(j/7)/ceilq(len,7):
      low(k)*((j/128)*128+std::min<U>(127,j%128*15))/(ceilq(len,128)*128);
    if(spike){U s=(ns-1)*step;x=i<s+2?0:i<s+4?2048:4096;}
    U payload=(pat==0?low(b-k):rng()&low(b-k));
    original[i]=(x<<(b-k))|payload;
 }
 // Compute both starts directly from the input, without reading kernel fields.
 auto key=[&](U i,U width){return original.at(i)>>(b-width);};
 U slab=start,wa=start+2*M;
 if(a){
    bool found=false;
    for(U i=0;i<ns;i++){
       U l=start+i*step;
       if((key(l+step,H)-key(l,H))*ns<=low(H)){slab=l;found=true;}
    }ck(found);
 }
 bool pass=false;
 for(U l=start+2*M;l+W<=start+3*M;l+=W){
   auto right=std::min(l+W,start+3*M-1);
   if(key(right,h)-key(l,h)<=W){wa=l;pass=true;}
 }ck(pass);
 V mem=original,oracle=original,sites,middle;Stream parts,header,bitmap,window;
 header.add(slab-start,e);header.add(wa-start-2*M,e);
 U loss=0,peak=0,skips=0;
 for(U g=0;g<a;g++){
   U l=slab+4*g*G,width=1;
   // Find maximum acceptable width upwards, opposite the program's direction.
   for(U j=1;j<=H;j++)if(key(l+4*G,j)<=key(l,j)+G)width=j;
   V elig;
   for(U i=l+1;i<l+4*G;i+=2)if(key(i-1,width)==key(i+1,width))elig.push_back(i);
   ck(elig.size()>=G);loss+=H-width;peak=std::max(peak,H-width);
   U choice=0;for(U i=0;i<G;i++)choice^=original[elig[i]]%G;
   U pos=elig.at(choice),slot=(pos-l-1)/2;skips+=slot!=choice;
   sites.push_back(pos);header.add(slot,p+1);
   parts.add(original[pos]>>p,b-width-p);
   oracle[pos]=pow2(b-1)*(1-key(pos,1));
 }
 ck(loss<=8*a && parts.v.size()<=Z*D);
 U slack=Z*D-parts.v.size();
 parts.v.resize(Z*D,0);
 V eligible;
 U mid=start+M;
 for(U i=0;i<n;i++){
   U id=mid+2*i+1;
   if(key(id-1,h)==key(id+1,h))eligible.push_back(id);
 }
 ck(eligible.size()>=Z*pow2(q));
 for(U j=0;j<Z;j++){
   U s=j*pow2(q),sel=0;
   for(U i=s;i<s+pow2(q);++i)sel^=original[eligible[i]]&low(q);
   U pos=eligible.at(s+sel);
   middle.push_back((pos-mid-1)/2);
   U pkt=parts.get(D);
   U interior=(original[pos]>>q)&low(b-h-q);
   oracle[pos]=(pow2(b-1)*(1-key(pos,1)))|((pkt&low(h-1))<<(b-h))|(interior<<q)|(pkt>>(h-1));
 }
 U next=0;
 for(U i=0;i<n;i+=pow2(d)){
    while(next<Z&&middle[next]<i+pow2(d)){header.add(1,1);header.add(middle[next++]-i,d);}
    header.add(0,1);
 }
 ck(header.v.size()==price(a)&&header.v.size()<=B&&next==Z);
 // Decode the description without access to the host or the selected indices.
 std::set<U> paid;
 U left=start+header.get(e),right=start+2*M+header.get(e);
 for(U i=0;i<a;i++)paid.insert(left+4*G*i+2*header.get(p+1)+1);
 for(U i=0;i<n;i+=pow2(d))while(header.get(1))paid.insert(mid+2*(i+header.get(d))+1);
 for(U i=0;i<W;i++)paid.insert(right+i);
 ck(header.p==header.v.size() && paid.size()==a+Z+W);
 bitmap.v.resize(2*W);
 for(U j=0;j<W;j++)bitmap.v.at(j+key(wa+j,h)-key(wa,h))=1;
 for(U j=0;j<t-A;j++)window.add(original[wa+j],w);
 ck(window.v.size()<=(h-2)*W);window.v.resize((h-2)*W);
 for(U j=0;j<W;j++){
    U bottom=original[wa+j]&low(b-h);
    if(j<t-A)bottom&=~low(w);
    oracle[wa+j]=(bitmap.get(2)<<(b-2))|(window.get(h-2)<<(b-h))|bottom;
 }
 touched.assign(N,0);
 Grouped g(mem.data(),{N,m,w,k,b,t,B});
 g.plan(P);g.open();
 ck(g.a==a && g.G==G && g.s.p==q && g.s.z==Z && g.s.r==W && g.charge==header.v.size());
 ck(g.maxLoss==peak && g.sumLoss==loss && g.spares==slack/D);
 ck(mem==oracle);
 auto checkSet=[&](){for(U i=0;i<N;++i)if(touched[i])ck(paid.count(i));for(U i:paid)ck(touched[i]);};
 checkSet();
 V ref(t);
 U calls=0,xword=0,mxr=0,mxw=0,snapshots=1;
 auto op=[&](U i,bool write,U x){
    x&=low(i+1==t?tail:w);
    U pre=g.bus.reads+g.bus.writes;
    U ret=g.access(i,write,x);
    U fee=g.bus.reads+g.bus.writes-pre;
    ++calls;
    if(write){mxw=std::max(mxw,fee);ref[i]=x;}
    else {mxr=std::max(mxr,fee);ck(ret==ref[i]);}
    bool cross=i<A && (i*w/(b-1))!=((i+1)*w-1)/(b-1);
    xword+=cross;
    U slices=1+U(cross);
    ck(fee==(i<A?slices*(4*G+1+U(write)):1+U(write))&&fee<=8*P+4);
    if(!write)return;
    // Update the entire corresponding physical image bit by bit.
    for(U j=0;j<w;j++){
       U bit=i*w+j,addr=i<A?sites.at(bit/(b-1)):wa+i-A,off=i<A?bit%(b-1):j;
       oracle[addr]=(oracle[addr]&~pow2(off))|(((x>>j)&1)<<off);
    }
 };
 for(U i=0;i<t;i++)op(i,false,0);
 for(int round=0;round<3;round++){
    for(U i=0;i<t;i++)op(round==1?t-1-i:i,true,round==0?low(w):round==1?0:rng());
    ck(oracle==mem);++snapshots;
    for(U i=0;i<t;i++)op(t-1-i,false,0);
 }
 for(U i=0;i<t;i++){U j=rng()%t,wr=rng()%2,x=rng();op(j,wr,x);}
 ck(oracle==mem);++snapshots;
 for(U i=0;i<t;i++)op(i,false,0);
 g.close();ck(mem==original);checkSet();++snapshots;
 log89<<N<<','<<m<<','<<k<<','<<w<<','<<b<<','<<t<<','<<tail<<','<<P<<','<<pat<<','<<B<<','<<price(a)<<','<<G<<','<<q<<','<<a<<','<<I<<','<<Z<<','<<W<<','<<A<<','<<paid.size()<<','<<loss<<','<<peak<<','<<slack<<','<<skips<<','<<calls<<','<<xword<<','<<mxr<<','<<mxw<<','<<snapshots<<','<<spike<<'\n';
 ++runs;
}
int main(){
 log89<<"N,m,k,w,b,t,tail,P,pattern,B,price,G,q,a,I,Z,W,ta,paid,loss,maxloss,padding,skips,calls,cross,max_read,max_update,snapshots,spike\n";
 for(U n:{4096ULL,8209ULL,32769ULL,65535ULL})for(U m:{1ULL,n/2,n-1,n}){
    U H=lg(n-1)+1;
    for(U mode:{0ULL,1ULL,2ULL}){
       U k=H+(mode==1?2:0),w=mode==0?H:mode==1?k+3:31,b=mode==0?2*H:mode==1?2*w+1:64;
       U t=std::max<U>(9,n/(w*16));
       for(U P:{1ULL,3ULL,7ULL,11ULL,19ULL,n}){
         for(U j=0;j<6;j++)one(n,m,b,w,k,t,j==0?1:j==1?w-1:w,P,j%5,j,(j+P)%4);
       }
    }
 }
 one(1<<20,1<<20,40,20,20,1997,20,1,4,1,0,true);
 // Additional boundary: all user words fit in carriers, no user word in window.
 one(1<<15,1<<15,30,15,15,145,1,7,4,5,0);
 // Heterogeneous probe scales capped by the actual physical region, including q=0.
 for(U n:{4096ULL,16384ULL,65537ULL})for(U m:{n,n/2})for(U j=0;j<2;j++){
    U H=lg(n-1)+1,t=n==4096?(m==n?(j?300:172):(j?128:80)):
      n==16384?(m==n?(j?1170:784):(j?626:352)):(m==n?(j?3855:3313):(j?2651:1517));
    for(U pat=0;pat<6;++pat)for(U part=2;part<=4;part+=2)
        one(n,m,2*H,H,H,t,pat?H:1,n,part,pat,0);
 }
 std::printf("audited %llu sessions\n",runs);
}

