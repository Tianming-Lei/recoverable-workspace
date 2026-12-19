// SPDX-License-Identifier: Apache-2.0
#include <cstdio>
#include <cstdlib>
#include <utility>
// Exact separation test, no Stage 88 implementation code.
// Host occupies 1 GiB. Static measurement state and reference words are test-only.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <vector>
using U=std::uint64_t;
using I=std::uint32_t;
constexpr I H=27,N=1u<<H,B=54,T=2880,S=T*H, Q=14,G=1u<<Q,D=38,Z=(S+D-1)/D;
constexpr U mask(I n){return (U(1)<<n)-1;}
constexpr U TAG=U(1)<<53, BODY=(mask(15)<<14);
static_assert(S==77760 && Z==2047 && Z*G+(1<<25)<=(N-1)/2);
#define CHECK(x) do { if(!(x)){std::fprintf(stderr,"witness check at %d\n",__LINE__);std::exit(2);} } while(0)
namespace harness {
std::unique_ptr<U[]> A;
std::vector<U> footprint(N/64);
U loads,stores,distinct;
bool sealed;
inline U get(I i){CHECK(i<N);++loads;return A[i];}
inline void set(I i,U v){
 CHECK(i<N && (v>>54)==0);
 ++stores;U m=U(1)<<(i%64);
 if(!(footprint[i/64]&m)){CHECK(!sealed);footprint[i/64]|=m;++distinct;}
 A[i]=v;
}
}
using harness::get;
using harness::set;
// Start at candidate u=0 and retain only the last selected row and resume cursor.
struct Scan {
 I u=0, next=0, last=0;
 static constexpr I n=(N-1)/2;
 // Locate one group by keeping its end cursor. Only intact even anchors
 // determine eligibility, including when the selected odd key is corrupted.
 static I pick(I& c,bool init,bool restore){
    I begin=c,v=0,loc=0,rank=0,accepted=0;
    while(accepted<G){
       CHECK(c<n); I i=2*c+1;++c;
       U left=get(i-1)>>29;
       if(left!=(get(i+1)>>29))continue;
       U x=get(i);
       if(!init && ((x>>53)!=(left>>24))){
          CHECK(!loc);loc=i;rank=accepted;
       }else v^=I(x&mask(Q));
       ++accepted;
    }
    if(init){
       for(I z=begin;z<c;z++){
          I i=2*z+1;
          U left=get(i-1)>>29;
          if(left!=(get(i+1)>>29))continue;
          if(v){--v;continue;}
          set(i,((get(i)&BODY)|(((left>>24)^1)<<53)));
          return i;
       }
       CHECK(false);
    }
    CHECK(loc);
    if(restore)set(loc,((get(loc-1)>>29)<<29)|(get(loc)&BODY)|(rank^v));
    return loc;
 }
 void open(){I c=0;for(I j=0;j<Z;++j)pick(c,true,false);}
 void close(){I c=0;for(I j=0;j<Z;++j)pick(c,false,true);}
 I row(I j){
    if(j+1<next)u=next=0;
    while(next<=j){last=pick(u,false,false);++next;}
    return last;
 }
 U access(I i,bool wr,U x){
    I start=i*H,rem=H;U ans=0;
    while(rem){
       I j=row(start/D),o=start%D,nbit=std::min(D-o,rem);
       U v=get(j),data=(v&mask(Q))|(((v>>29)&mask(24))<<Q);
       if(wr){
          data=(data&~(mask(nbit)<<o))|(((x>>(H-rem))&mask(nbit))<<o);
          set(j,(v&(TAG|BODY))|(data&mask(Q))|((data>>Q)<<29));
       }else ans|=((data>>o)&mask(nbit))<<(H-rem);
       start+=nbit;rem-=nbit;
    }
    return ans;
 }
};
// Separate, uniform window with 25 bits per record. Top-two bucket
// lengths are saved in three counters; bitmap updated before backups.
struct Fast {
 static constexpr I R=(S+24)/25;
 static_assert((N/R)*(R+1ULL)>=N);
 I first=0,base=0,end[3]{};
 I prefix(I i)const{return i<end[0]?0:i<end[1]?1:i<end[2]?2:3;}
 void open(){
    while((get(base+R-1)>>27)-(get(base)>>27)>R){base+=R;CHECK(base<=N-R);}
    first=I(get(base)>>27);
    for(I i=0;i<R;i++){
       U x=get(base+i);
       for(I k=0;k<3;k++)end[k]+=(x>>52)<=k;
       set(base+i,x&mask(52));
    }
    for(I i=0;i<R;i++){
       I key=(prefix(i)<<25)|I((get(base+i)>>27)&mask(25));
       I p=i+key-first;CHECK(p<2*R);
       set(base+p/2,get(base+p/2)|(U(1)<<(52+p%2)));
    }
    for(I i=0;i<T;i++){
       U x=get(base+i);set(base+i,x&~mask(H));
       for(I t=0;t<H;t++){
          I p=i*H+t,j=base+p/25,k=27+p%25;
          set(j,(get(j)&~(U(1)<<k))|(((x>>t)&1)<<k));
       }
    }
 }
 U access(I i,bool wr,U x){
    U v=get(base+i);
    if(wr)set(base+i,(v&~mask(H))|(x&mask(H)));
    return wr?0:v&mask(H);
 }
 void close(){
    for(I i=0;i<T;i++){
       U x=0;for(I t=0;t<H;t++){I p=i*H+t;x|=((get(base+p/25)>>(27+p%25))&1)<<t;}
       set(base+i,(get(base+i)&~mask(H))|x);
    }
    I i=0;
    for(I p=0;p<2*R;++p){
       if((get(base+p/2)>>(52+p%2))&1){
          CHECK(i<R);U key=first+p-i;
          set(base+i,(get(base+i)&~(mask(25)<<27))|((key&mask(25))<<27));++i;
       }
    }
    CHECK(i==R);
    for(I j=0;j<R;j++)set(base+j,(get(base+j)&mask(52))|(U(prefix(j))<<52));
 }
};
U mix(U x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
U source(I i,I shape){
 U high=shape==0?0:shape==1?i:shape==2?(std::min<U>(mask(25),i/2)<<2):((i/1024)*1024);
 U low=mix(i+U(1000000000)*shape)&mask(H);
 // On the flat host force every chosen row to be the last eligible in its group.
 if(shape==0)low=(i%(2*G)==1?mask(Q):0)|(low&~mask(Q));
 return high<<H|low;
}
template<class Algo>
void test(const char* name,I shape,I rows,I bound){
 using namespace harness;
 loads=stores=distinct=0;sealed=false;std::fill(footprint.begin(),footprint.end(),0);
 Algo a;
 a.open();CHECK(distinct==rows);sealed=true;
 U open=loads+stores;U expected[T]{},cnt=0,mxr=0,mxw=0,checksum=0;
 auto op=[&](I j,bool wr,U x=0){
    U before=loads+stores;x&=mask(H);
    auto y=a.access(j,wr,x);U cost=loads+stores-before;
    CHECK(cost<=bound);
    if(wr){expected[j]=x;mxw=std::max(mxw,cost);}
    else {CHECK(y==expected[j]);mxr=std::max(mxr,cost);checksum=checksum*131+y;}
    ++cnt;
 };
 for(I j=0;j<T;j++)op(j,false);
 for(I j=0;j<T;j++)op(j,true,mix(j+331));
 for(I j=0;j<T;j++)op(j,false);
 U start=loads+stores;
 for(I j=0;j<T;j++)op(j,true,mix(j+12345));
 U ow=loads+stores-start;
 for(I j=0;j<T;j++)op(j,false);
 U rd=loads+stores-start-ow;
 for(I j: {T-1,0u,1u,T-1,7u,T/2,8u,T-2,3u,T/3}){
    op(j,false);op(j,true,~expected[j]);op(j,false);
 }
 for(I j=0;j<T;j++)op(j,false);
 U user=loads+stores;
 a.close();U closing=loads+stores-user;
 CHECK(distinct==rows);
 for(I j=0;j<N;j++)CHECK(A[j]==source(j,shape));
 std::printf("%s,%u,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu\n",
    name,shape,cnt,distinct,open,closing,ow,rd,mxr,mxw,loads,stores,checksum);
 std::fflush(stdout);
}
int main(){
 using namespace harness;
 A.reset(new U[N]);
 std::puts("method,shape,calls,addresses,open,close,overwrite,readback,max_read,max_update,loads,stores,digest");
 for(I shape=0;shape<4;shape++){
    for(I i=0;i<N;i++)A[i]=source(i,shape);
    test<Fast>("fast",shape,Fast::R,4);
    test<Scan>("scan",shape,Z,4*N);
 }
}

