// SPDX-License-Identifier: Apache-2.0
// Audit comparator. Input widths and bounds as in the submitted test grid.
// Each row donates one to three MSBs to a bitmap stored in planes.
struct Flex {
 Bus bus; Parameters in;
 U r{},h{},delta{},base{},first{},end[8]{};
 Flex(U* a,Parameters u):bus{a,u.N},in(u){}
 U flags(U i)const{return 1+(i<delta)+(r+i<delta);}
 U cap(U i)const{return h-flags(i);}
 U high(U i){return bus.read(base+i)>>(in.b-h);}
 void field(U j,U o,U len,U x){
   bus.write(base+j,(bus.read(base+j)&~(mask63(len)<<o))|((x&mask63(len))<<o));
 }
 U prefix(U j){
   U u=0;while(u<7&&j>=end[u])++u;
   return u;
 }
 void plan(){
   auto [N,m,w,k,b,t,B]=in;
   U L=std::max(m,N-m), S=t*w;
   base=(m>=N-m)?0:m;
   U C=0;
   for(r=ceil63(S,k-1);r<=L;r++){
     C=std::min(L/r,U(1)<<std::min<U>(B,41));
     h=std::min(k,lg63(C*(2*r+1)));
     delta=mask63(h)/C;
     if(h>=4 && delta<=2*r && r*(h-1)>=S+delta)break;
   }
   need(r<=L);
   for(U j=C;j>0;j--){
     U i=(j-1)*r;
     if(high(i+r-1)-high(i)<=delta){base+=i;return;}
   }
   need(false);
 }
 void open(){
   auto [N,m,w,k,b,t,B]=in;
   first=high(0);
   for(U i=0;i<r;i++) ++end[high(i)>>(h-3)];
   for(U i=1;i<8;i++)end[i]+=end[i-1];
   for(U i=0;i<r;i++)field(i,b-flags(i),flags(i),0);
   for(U i=0;i<r;i++){
     U v=(prefix(i)<<(h-3))|(high(i)&mask63(h-3));
     U pos=i+v-first;need(pos<r+delta);
     field(pos%r,b-1-pos/r,1,1);
   }
   U row=0,off=0;
   for(U i=0;i<t;i++){
     U x=bus.read(base+i),left=w;
     while(left){
       need(row<r);
       U n=std::min(left,cap(row)-off);
       field(row,b-h+off,n,x);x>>=n;left-=n;off+=n;
       if(off==cap(row)){++row;off=0;}
     }
     field(i,0,w,0);
   }
 }
 U access(U j,bool wr,U x){
   need(j<in.t);
   if(wr){field(j,0,in.w,x);return 0;}
   return bus.read(base+j)&mask63(in.w);
 }
 void close(){
   U row=0,off=0,b=in.b;
   for(U i=0;i<in.t;i++){
     U x=0,len=0;
     while(len<in.w){
       need(row<r);
       U n=std::min(in.w-len,cap(row)-off);
       x|=((high(row)>>off)&mask63(n))<<len;
       len+=n;off+=n;
       if(off==cap(row)){++row;off=0;}
     }
     field(i,0,in.w,x);
   }
   U j=0;
   for(U p=0;p<r+delta;p++)
     if((bus.read(base+p%r)>>(b-1-p/r))&1){
       need(j<r);field(j,b-h,cap(j),first+p-j);++j;
     }
   need(j==r);
   for(U i=0;i<r;i++)field(i,b-3,3,prefix(i));
 }
};
