// SPDX-License-Identifier: Apache-2.0
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
#include <fstream>
#include <random>
#include <type_traits>
#include <iostream>
std::vector<unsigned char> touched;
#include "instrument.hpp"
#include "window.hpp"
#include "variable.hpp"
std::ofstream out("sessions.csv");
U sessions=0;
template<class A>
void run(const char* name,Parameters in,U shape,U tail,U P,const std::vector<U>& src){
    auto mem=src;
    auto [N,m,w,k,b,t,B]=in;
    touched.assign(N,0);
    A d(mem.data(),in);
    U G=0,cost=0,a=0,z=0,r=0,maxloss=0,sumloss=0,spare=0,bound=0;
    if constexpr(std::is_same_v<A,Grouped>){
        d.plan(P);G=d.G;cost=d.charge;a=d.a;z=d.s.z;r=d.s.r;bound=8*G+4;
    }else{
        d.plan();
        if constexpr(std::is_same_v<A,Direct>){G=1ULL<<d.s.p;r=d.rows;bound=8*N+8;}
        if constexpr(std::is_same_v<A,Device>){a=d.s.a;z=d.s.z;r=d.s.r;bound=4;}
        if constexpr(std::is_same_v<A,Flex>){r=d.r;bound=2;}
    }
    auto probes=[&](){return d.bus.reads+d.bus.writes;};
    d.open(); U open=probes();
    if constexpr(std::is_same_v<A,Grouped>){maxloss=d.maxLoss;sumloss=d.sumLoss;spare=d.spares;}
    auto signature=[&](){U h=0;for(U i=0;i<N;i++)if(touched[i])h=65537*h+i+1;return h;};
    U sig=signature();
    need(U(std::count(touched.begin(),touched.end(),1))==a+z+r);
    std::vector<U> ref(t);
    U mx[2]{},digest=0,nop=0,cross=0;
    std::mt19937_64 rng(7183+N+m+w+b+shape+tail);
    auto op=[&](U i,bool wr,U x=0){
        U n=i+1==t?tail:w;x&=mask63(n);
        digest=((digest*65537+i)*3+wr)*65537+x;
        U q=probes();
        U ans=d.access(i,wr,x);
        ++nop;mx[wr]=std::max(mx[wr],probes()-q);
        if(wr)ref[i]=x;else need(ref[i]==ans);
        if constexpr(std::is_same_v<A,Grouped>)cross+=i<d.s.ta && i*w%(b-1)+w>b-1;
    };
    for(U j=0;j<t;j++)op(j,false);
    for(U j=0;j<t;j++)op(j,true,rng());
    for(U j=0;j<t;j++)op(j,false);
    U readBatch=probes();
    for(U j=0;j<t;j++)op(j,true,rng());
    U writeBatch=probes()-readBatch;
    for(U j=0;j<t;j++)op(j,false);
    U readAgain=probes()-readBatch-writeBatch;
    for(U j=0;j<2*t;j++){
        U i=rng()%t;bool wr=bool(rng()%2);U val=rng();op(i,wr,val);
    }
    for(U j=t;j;j--)op(j-1,false);
    need(mx[0]<=bound && mx[1]<=bound && nop==8*t);
    U before=probes();
    d.close();
    need(mem==src && signature()==sig);
    U distinct=std::count(touched.begin(),touched.end(),1);
    need(distinct==a+z+r);
    out<<name<<','<<N<<','<<m<<','<<k<<','<<w<<','<<b<<','<<t<<','<<tail<<','<<shape<<','<<B<<','<<P<<','<<G<<','<<cost<<','<<a<<','<<z<<','<<r<<','<<distinct<<','<<nop<<','<<maxloss<<','<<sumloss<<','<<spare<<','<<cross<<','<<open<<','<<probes()-before<<','<<readAgain<<','<<writeBatch<<','<<mx[0]<<','<<mx[1]<<','<<d.bus.reads<<','<<d.bus.writes<<','<<sig<<','<<digest<<'\n';
    ++sessions;
}
void grid(U N,U m,U w,U b,U scale,U tail,U shape,bool sweep){
    U H=lg63(N-1)+1,t=N/(scale*w),K=mask63(H);
    std::vector<U> src(N);
    std::mt19937_64 rng(N*7919+m+shape);
    for(U i=0;i<N;i++){
        U j=i<m?i:i-m,n=i<m?m:N-m;
        U key=shape==0?0:shape==1?j*K/n:shape==2?(j*17/n)*K/16:shape==3?(j<n/3?0:K):
          shape==4?std::min(K,j*128):shape==5?(j/64)*K/((n+63)/64):
          ((j/256)*256+std::min<U>(255,(j%256)*16))*K/(((n+255)/256)*256);
        src[i]=(key<<(b-H))|(rng()&mask63(b-H));
    }
    Parameters spec{N,m,w,H,b,t,N};
    if(!sweep){
        run<Flex>("V",spec,shape,tail,0,src);
        run<Device>("F87",spec,shape,tail,0,src);
        run<Direct>("scan",spec,shape,tail,N,src);
    }
    for(U P=1;P<=H;P*=2){
        if(sweep){
            Parameters q=spec;Grouped g(src.data(),q);
            g.geometry(P);
            for(U i=0;i<=16;i++){
                q.B=g.cost(i*g.I/16);
                run<Grouped>("sweep",q,shape,tail,P,src);
            }
        }else run<Grouped>("group",spec,shape,tail,P,src);
    }
}
int main(){
    out<<"method,N,m,k,w,b,t,tail,shape,B,P,G,cost,a,z,r,distinct,operations,maxLoss,sumLoss,spares,cross,opening,closing,readBatch,writeBatch,maxRead,maxWrite,reads,writes,signature,digest\n";
    for(U N:{8192ULL,16347ULL,65536ULL,131072ULL})
    for(U m:{N,U(0),N/2,N/7})
    for(U j:{0ULL,1ULL}){
        U H=lg63(N-1)+1,w=H+3*j,b=j?64:2*H;
        for(U shape=0;shape<7;shape++)grid(N,m,w,b,32,j?(shape%2?1:w-1):w,shape,false);
    }
    for(U shape:{0ULL,1ULL,6ULL})grid(262144,262144,18,36,16,17,shape,true);
    std::cout<<"sessions "<<sessions<<std::endl;
    return !out.good();
}
