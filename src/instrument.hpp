// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <cstdint>
#include <bit>
#include <algorithm>
#include <cstdlib>
using U=std::uint64_t;
inline void need(bool b){if(!b)std::abort();}
inline U mask63(U k){need(k<=64);return k==64 ? ~U(0) : (U(1)<<k)-1;}
inline U lg63(U v){need(v!=0);return std::bit_width(v)-1;}
inline U ceil63(U v,U d){return v/d+U(v%d!=0);}
struct Count {
    U loops{},flush{},plans{},seeks{},pairs{},hits{},fragments{},peak{},used{},q{},extra{},splitPut{},get{},put{};
};
struct Bus {
    U *a;
    U N,reads{},writes{};
    U read(U j){need(j<N);++reads;return a[j];}
    void write(U j,U v){need(j<N);++writes;touched[j]=1;a[j]=v;}
};
struct Parameters {
    U N,m,w,k,b,t,B;
};
struct Plan {
    U M,n,h,v,p,D,I,a,z,r,ta,ti,ca,wa,mid,base,blocks;
    bool fallback;
};
struct Cursor63 {U pos{};};
struct Buffer63 {
    U buf{},fill{};
    template<class Emit> void push(U x,U len,U width,Emit& out,Count& c){
        while(len){
            U k=std::min(len,width-fill);
            buf|=(x&mask63(k))<<fill;
            x>>=k;len-=k;fill+=k;
            ++c.fragments;c.peak=std::max(c.peak,fill);
            if(fill==width){out(buf);buf=fill=0;}
        }
    }
    template<class Source> U take(U len,U width,Source& next,Count& c){
        U value=0,got=0;
        while(got<len){
            if(!fill){buf=next();fill=width;c.peak=std::max(c.peak,fill);}
            U k=std::min(len-got,fill);
            value|=(buf&mask63(k))<<got;
            buf>>=k;fill-=k;got+=k;++c.fragments;
        }
        return value;
    }
};
// Single-use. Caller supplies the only record array.
// plan(); open(); access(...) per command; close(). No retained results.
struct Device {
    Device(U* mem,Parameters p):bus{mem,p.N},in(p){}
    Device(const Device&)=delete;
    Device& operator=(const Device&)=delete;
    U charge() const {
        return bus.reads+bus.writes+c.fragments+c.flush+c.loops+c.get+3;
    }
    Bus bus;
    Parameters in;
    Plan s{};
    Count c{};
    U first{},top{},end0{},end1{},end2{};
    U high(U j){return bus.read(j)>>(in.b-s.h);}
    void sub(U i,U off,U width,U x){
        bus.write(i,(bus.read(i)&~(mask63(width)<<off))|((x&mask63(width))<<off));
    }
    U seek(U start,U length,U r){
        if(!r)return start;
        for(U i=length/r;i;--i){++c.loops;
            ++c.seeks;
            U l=start+(i-1)*r;
            if(high(std::min(start+length-1,l+r))<=high(l)+r)return l;
        }
        std::abort();
    }
    // No array modifications until feasibility checks and candidate search finish.
    __declspec(noinline) void plan(){
        auto [N,m,w,k,b,t,B]=in;
        need(N>=128 && N<=U(1)<<40 && m<=N && w>=3 && k>=3 && k<=w && w<=61 && b<=64 && b>=w+k && t>0 && t<=N);
        U L=std::max(m,N-m),start=m>=N-m?0:m,S=t*w;
        s.M=L/3;s.n=(s.M-1)/2;
        s.h=lg63(s.M)-2;need(s.h>=3 && s.h<=k);
        s.v=s.h-2;s.I=S/b;
        U d=lg63(lg63(N))+1,e=lg63(s.M)+1,g=ceil63(s.n,U(1)<<d);
        U Y=b-s.h+2;
        s.p=lg63(s.h);
        for(;;){++c.loops;
            ++c.plans;
            s.D=s.h-1+s.p;
            if((U(1)<<s.p)*ceil63(s.I*Y,s.D)+(U(1)<<s.h)<=s.n)break;
            need(s.p>0);--s.p;
        }
        need((U(1)<<s.h)+std::max(s.I,ceil63(S+w,s.v))<=s.M);
        U fh=0;
        for(s.base=ceil63(S,k-2);s.base<=L;++s.base){++c.loops;
            ++c.plans;
            s.blocks=std::min(L/s.base,U(1)<<std::min<U>(B,41));
            fh=std::min(k,lg63(s.blocks*(s.base+1)));
            if(fh>2 && s.base*(fh-2)>=S)break;
        }
        need(s.base<=L);
        U best=s.base;
        s.fallback=true;
        for(U i=0;i<=s.I;++i){++c.loops;
            ++c.plans;
            U z=ceil63(i*Y,s.D),r=ceil63(S-i*b+w,s.v),rows=i+z+r;
            if(2*e+g+(d+1)*z>B)continue;
            if(rows<best || (s.fallback && rows==best)){
                s.a=i;s.z=z;s.r=r;best=rows;s.fallback=false;
            }
        }
        s.mid=start+s.M;
        if(s.fallback){
            s.a=s.z=0;s.r=s.base;s.h=fh;s.v=fh-2;
            s.wa=seek(start,s.blocks*s.r,s.r);
        }else{
            s.ca=seek(start,s.M,s.a);
            s.wa=seek(start+2*s.M,s.M,s.r);
        }
        s.ta=s.a*b/w;s.ti=t-s.ta;
        need(s.r>=s.ti && s.ti*w<=s.r*s.v);
    }
    // Each call consumes one otherwise disjoint group of eligible centers.
    __declspec(noinline) U center(Cursor63& cur,int mode,U packet=0){
        U lo=cur.pos,cnt=0,par=0,j=0,rank=0,off=in.b-s.h;
        auto pay=[&](U result){
            need(s.mid+2*lo<j&&j<s.mid+2*cur.pos);
            return result;
        };
        while(cnt<(U(1)<<s.p)){++c.loops;
            need(cur.pos<s.n);
            U i=s.mid+2*(cur.pos++)+1;
            ++c.pairs;
            U l=bus.read(i-1);
            if((l>>off)!=high(i+1))continue;
            ++c.hits;
            U v=bus.read(i);
            if(mode && ((v^l)>>(in.b-1))){need(!j);j=i;rank=cnt;}
            else par^=v&mask63(s.p);
            ++cnt;
        }
        if(mode){
            need(j!=0);
            U val=bus.read(j);
            if(mode==2){
                U anchor=high(j-1);
                bus.write(j,(anchor<<off)|(bus.read(j)&mask63(off)&~mask63(s.p))|(rank^par));
            }
            return pay(((val>>off)&mask63(s.h-1))|((val&mask63(s.p))<<(s.h-1)));
        }
        for(U z=lo;z<cur.pos;++z){++c.loops;
            ++c.pairs;
            U i=s.mid+2*z+1;
            U leftKey=high(i-1); U rightKey=high(i+1); if(leftKey==rightKey){
                if(!par){j=i;break;}
                --par;
            }
        }
        need(j!=0);
        U tag=1-(bus.read(j-1)>>(in.b-1));
        bus.write(j,(tag<<(in.b-1))|((packet&mask63(s.h-1))<<off)|
            (bus.read(j)&mask63(off)&~mask63(s.p))|(packet>>(s.h-1)));
        return pay(0);
    }
    U bucket(U i)const{return i<end0?0:i<end1?1:i<end2?2:3;}
    __declspec(noinline) void open(){
        if(s.a){
            Cursor63 cur;Buffer63 b;U sent=0;
            auto send=[&](U x){center(cur,0,x);++sent;};
            first=high(s.ca);
            U j=0,next=0;
            for(U i=0;i<2*s.a;++i){++c.loops;
                bool bit=j<s.a && i==next;
                b.push(bit,1,s.D,send,c);
                if(bit && ++j<s.a)next=j+high(s.ca+j)-first;
            }
            need(j==s.a);
            for(U i=0;i<s.a;++i){++c.loops;b.push(bus.read(s.ca+i)&mask63(in.b-s.h),in.b-s.h,s.D,send,c);}
            if(b.fill){U t=b.buf|(mask63(s.D-b.fill)<<b.fill);++c.flush;send(t);}
            need(sent==s.z);
            for(U i=0;i<s.a;++i){++c.loops;bus.write(s.ca+i,0);}
        }
        top=high(s.wa);
        for(U i=0;i<s.r;++i){++c.loops;
            U v=bus.read(s.wa+i)>>(in.b-2);
            end0+=v==0;end1+=v<=1;end2+=v<=2;
        }
        for(U i=0;i<s.r;++i){++c.loops;sub(s.wa+i,in.b-2,2,0);}
        for(U i=0;i<s.r;++i){++c.loops;
            U pos=i+((bucket(i)<<s.v)|(high(s.wa+i)&mask63(s.v)))-top;
            need(pos<2*s.r);sub(s.wa+pos/2,in.b-2+pos%2,1,1);
        }
        U j=0;Buffer63 w;
        auto save=[&](U x){sub(s.wa+j++,in.b-s.h,s.v,x);};
        for(U i=0;i<s.ti;++i){++c.loops;w.push(bus.read(s.wa+i)&mask63(in.w),in.w,s.v,save,c);}
        if(w.fill){++c.flush;save(w.buf);}
        need(j<=s.r);
        while(j<s.r){++c.loops;save(0);}
        for(U i=0;i<s.ti;++i){++c.loops;sub(s.wa+i,0,in.w,0);}
    }
    __declspec(noinline) U access(U j,bool write,U val=0){
        need(j<in.t);++c.q;++c.loops;if(write)++c.put;else ++c.get;
        if(j>=s.ta){
            U i=s.wa+(j-s.ta);
            if(!write)return bus.read(i)&mask63(in.w);
            sub(i,0,in.w,val);return 0;
        }
        U i=s.ca+j*in.w/in.b,o=j*in.w%in.b,k=std::min(in.w,in.b-o);
        c.extra+=k<in.w;c.splitPut+=write && k<in.w;
        if(write){
            sub(i,o,k,val);
            if(k<in.w)sub(i+1,0,in.w-k,val>>k);
            return 0;
        }
        U x=(bus.read(i)>>o)&mask63(k);
        if(k<in.w)x|=(bus.read(i+1)&mask63(in.w-k))<<k;
        return x;
    }
    __declspec(noinline) void close(){
        U j=0;Buffer63 b;
        auto src=[&](){return high(s.wa+j++)&mask63(s.v);};
        for(U i=0;i<s.ti;++i){++c.loops;sub(s.wa+i,0,in.w,b.take(in.w,s.v,src,c));}
        c.used=j;
        j=0;
        for(U i=0;i<2*s.r;++i)if((++c.loops,true)&&(bus.read(s.wa+i/2)>>(in.b-2+i%2))&1){
            need(j<s.r);sub(s.wa+j,in.b-s.h,s.v,top+i-j);++j;
        }
        need(j==s.r);
        for(U i=0;i<s.r;++i){++c.loops;sub(s.wa+i,in.b-2,2,bucket(i));}
        if(s.a){
            Cursor63 cur;Buffer63 u;U received=0;
            auto next=[&](){++received;return center(cur,1);};
            j=0;
            for(U i=0;i<2*s.a;++i)if((++c.loops,true)&&u.take(1,s.D,next,c)){
                need(j<s.a);sub(s.ca+j,in.b-s.h,s.h,first+i-j);++j;
            }
            need(j==s.a);
            for(U i=0;i<s.a;++i){++c.loops;sub(s.ca+i,0,in.b-s.h,u.take(in.b-s.h,s.D,next,c));}
            need(received==s.z);
            Cursor63 fix;
            for(U i=0;i<s.z;++i){++c.loops;center(fix,2);}
        }
    }
};

