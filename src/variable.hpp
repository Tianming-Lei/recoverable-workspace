// SPDX-License-Identifier: Apache-2.0
#pragma once
// Uses Stage 87 Device::center, window and buffer code without changing them.
// All fields are a constant number of 64-bit words for the tested ranges.
// The direct variant has one record per packet and no additional backup.
struct Direct : Device {
    using Device::Device;
    U rows{};
    void plan(){
        U L=std::max(in.m,in.N-in.m);
        s.mid=(in.m>=in.N-in.m?0:in.m);
        s.n=(L-1)/2;
        // Choose the largest feasible payload. The theorem only needs a
        // constant loss on h and p=log L+O(1) with L denoting log2(N).
        for(U h=2;h<=in.k;++h)for(U p=0;p<=in.w;++p){
            U D=h-1+p,z=ceil63(in.t*in.w,D);
            if((1ULL<<h)+z*(1ULL<<p)<=s.n && D>s.D){
                s.h=h;s.p=p;s.D=D;rows=z;
            }
        }
        need(rows>0 && in.B==in.N);
    }
    void open(){
        Cursor63 cur;
        for(U i=0;i<rows;i++)center(cur,0,0);
    }
    U access(U j,bool wr,U val){
        need(j<in.t);
        U pos=j*in.w,offset=pos%s.D,used=0,res=0;
        // No inter-call cache. Scan from the first candidate on every access.
        Cursor63 cur;
        for(U i=0;i<pos/s.D;i++)center(cur,1);
        while(used<in.w){
            U lo=cur.pos,x=center(cur,1),take=std::min(in.w-used,s.D-offset);
            if(wr){
                U m=mask63(take)<<offset;
                x=(x&~m)|(((val>>used)<<offset)&m);
                // Rediscover the selected row in just this group. Preserve tag.
                U loc=0;
                for(U j0=lo;j0<cur.pos;j0++){
                    U i=s.mid+2*j0+1;
                    if(high(i-1)==high(i+1)&&((bus.read(i-1)^bus.read(i))>>(in.b-1))){
                        need(!loc);loc=i;
                    }
                }
                need(loc);
                sub(loc,in.b-s.h,s.h-1,x);
                if(s.p)sub(loc,0,s.p,x>>(s.h-1));
            }else res|=((x>>offset)&mask63(take))<<used;
            used+=take;offset=0;
        }
        return res;
    }
    void close(){Cursor63 cur;for(U i=0;i<rows;i++) center(cur,2);}
};

struct Grouped : Device {
    using Device::Device;
    U H{},p{},G{},I{},Y{},a{},start{},charge{},rows{},limit{},spares{},maxLoss{},sumLoss{},slab{};
    U pref(U i){return bus.read(i)>>(in.b-H);}
    // Public geometry. Use the largest affordable allocation to expose all
    // regimes, including those dominated by the window in finite examples.
    void geometry(U probes){
        U L=std::max(in.m,in.N-in.m);
        start=(in.m>=in.N-in.m?0:in.m);
        limit=probes;
        H=lg63(in.N-1)+1;
        need(in.k>=H && in.w>=in.k && in.b<=64 && in.b>=in.k+in.w);
        s.M=L/3;s.mid=start+s.M;s.n=(s.M-1)/2;
        s.h=lg63(s.M)-2;s.v=s.h-2;
        I=in.t*in.w/(in.b-1);
        need(I>0 && s.M>in.N/7 && in.N>=4096 && probes);
        p=lg63(std::min(H,probes));
        while(4*(1ULL<<p)*I+1>s.M){need(p>0);--p;}
        G=1ULL<<p;
        Y=in.b-H-p+8;
        s.p=lg63(s.h);
        for(;;){
            s.D=s.h-1+s.p;
            if((1ULL<<s.p)*ceil63(I*Y,s.D)+(1ULL<<s.h)<=s.n)break;
            need(s.p>0);--s.p;
        }
        need((1ULL<<s.h)+ceil63(in.t*in.w+in.w,s.v)<=s.M);
    }
    U cost(U i) const {
        U e=lg63(s.M)+1,d=lg63(H);
        U g=ceil63(s.n,1ULL<<d);
        return 2*e+i*(p+1)+g+(d+1)*ceil63(i*Y,s.D);
    }
    void plan(U probes){
        geometry(probes);
        need(in.B>=cost(0));
        for(U i=0;i<=I;i++)if(cost(i)<=in.B)a=i;
        charge=cost(a);
        s.z=ceil63(a*Y,s.D);
        s.ta=a*(in.b-1)/in.w;s.ti=in.t-s.ta;
        s.r=ceil63(in.t*in.w-a*(in.b-1)+in.w,s.v);
        rows=a+s.z+s.r;
        s.wa=seek(start+2*s.M,s.M,s.r);
        need(s.ti*in.w<=s.r*s.v && s.wa+s.r<=start+3*s.M);
        if(a){
            U span=4*G*a,C=(s.M-1)/span;
            bool found=false;
            for(U j=C;j;j--){
                slab=start+(j-1)*span;
                if(pref(slab+span)-pref(slab)<=mask63(H)/C){found=true;break;}
            }
            need(found && slab+span<start+s.M);
        }
    }
    struct Info {U k,idx,low;};
    Info select(U i,bool repair){
        U l=slab+4*G*i,lo=pref(l),hi=pref(l+4*G),loss=0;
        while((hi>>loss)-(lo>>loss)>G){++loss;need(loss<H);}
        if(!repair){sumLoss+=loss;maxLoss=std::max(maxLoss,loss);}
        U k=H-loss,off=in.b-k,cnt=0,par=0,loc=0,rank=0;
        for(U j=l+1;j<l+4*G && cnt<G;j+=2){
            U left=bus.read(j-1);
            if((left>>off)!=(bus.read(j+1)>>off))continue;
            U v=bus.read(j);
            if(repair && ((v^left)>>(in.b-1))){
                need(!loc);loc=j;rank=cnt;
            }else par^=v&mask63(p);
            ++cnt;
        }
        need(cnt==G);
        if(repair){need(loc);return {k,loc,par^rank};}
        for(U j=l+1;j<l+4*G;j+=2){
            if((bus.read(j-1)>>off)==(bus.read(j+1)>>off)){
                if(!par)return {k,j,0};
                --par;
            }
        }
        std::abort();
    }
    void open(){
        Cursor63 cur;Buffer63 b;U used=0;
        auto send=[&](U v){need(used<s.z);center(cur,0,v);++used;};
        for(U i=0;i<a;++i){
            auto [k,j,orig]=select(i,false);
            U len=in.b-k-p,x=bus.read(j);
            b.push((x>>p)&mask63(len),len,s.D,send,c);
            bus.write(j,((x>>(in.b-1))^1ULL)<<(in.b-1));
        }
        need(sumLoss<=8*a);
        if(b.fill)send(b.buf);
        spares=s.z-used;
        while(used<s.z)send(0);
        // s.a remains zero. The base class operates only on the right window.
        need(!s.a);Device::open();
    }
    U piece(U i,U o,U n,bool wr,U val){
        need(i<a && o+n<in.b);
        U l=slab+4*G*i,prev=bus.read(l)>>(in.b-1),idx=0,x=0;
        for(U j=l+1;j<l+4*G;j+=2){
            U v=bus.read(j),next=bus.read(j+1)>>(in.b-1);
            if(prev==next && (v>>(in.b-1))!=prev){need(!idx);idx=j;x=v;}
            prev=next;
        }
        need(idx);
        if(wr){
            U mask=mask63(n)<<o;
            bus.write(idx,(x&~mask)|((val<<o)&mask));
            return 0;
        }
        return (x>>o)&mask63(n);
    }
    U access(U j,bool wr,U val){
        need(j<in.t);
        if(j>=s.ta)return Device::access(j,wr,val);
        U W=in.b-1,i=j*in.w/W,o=j*in.w%W,t=std::min(in.w,W-o);
        U x=piece(i,o,t,wr,val);
        if(t<in.w)x|=piece(i+1,0,in.w-t,wr,val>>t)<<t;
        return x;
    }
    void close(){
        Device::close();
        Cursor63 cur;Buffer63 b;U used=0;
        auto next=[&](){need(used<s.z);++used;return center(cur,1);};
        for(U i=0;i<a;i++){
            auto [k,j,orig]=select(i,true);
            U len=in.b-k-p,body=b.take(len,s.D,next,c);
            U highMask=mask63(k)<<(in.b-k);
            bus.write(j,(bus.read(j-1)&highMask)|(body<<p)|orig);
        }
        need(used+spares==s.z);
        Cursor63 fix;
        for(U j=0;j<s.z;j++)center(fix,2);
    }
};
