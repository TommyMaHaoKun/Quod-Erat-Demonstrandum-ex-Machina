#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdbool.h>
#include <inttypes.h>
#include <assert.h>
#include <time.h>
typedef uint64_t u64;
typedef uint32_t u32;
typedef __uint128_t u128;
#define LIMIT 4000000
static bool crossed[LIMIT];
static u32 base[300000],nbase;
static void init(void) {
 for (u32 p=2; p<LIMIT; ++p) if (!crossed[p]) {
  base[nbase++]=p;
  if (p<=2000) for(u32 j=p*p; j<LIMIT; j+=p) crossed[j]=true;
 }
}
/* Column j records one candidate number, the j-th odd integer in the block. */
#define SEG (1u<<18)
#define PRE (3*5*7*11*13*17)
static uint8_t first[PRE+SEG];
static void prepare(void){
 for (u32 i=0;i<PRE+SEG;i++){
  u32 x=2*i+1;
  first[i]=(x%3 && x%5 && x%7 && x%11 && x%13 && x%17);
 }
}
typedef struct { u64 low; u32 which,number; u32 prime[SEG]; uint8_t flag[SEG]; u32 shift[300000];} stream;
static void refill(stream *s){
 u64 low=s->low, end=low+2*SEG;
 if(end>(u64)LIMIT*LIMIT)abort();
 u32 offset=(u32)((low>>1)%PRE);
 for(u32 i=0;i<SEG;i++)s->flag[i]=(uint8_t)first[offset+i];
 if(low==0){s->flag[0]=0; for(int k=1;k<7;k++)s->flag[base[k]>>1]=1;}
 for(u32 k=7;k<nbase;k++){
  u32 p=base[k]; u64 t=(u64)p*p;
  if(t>=end)break;
  u32 i=(t>=low ? (u32)((t-low)>>1) : s->shift[k]);
  for(;i<SEG;i+=p)s->flag[i]=0;
  s->shift[k]=i-SEG;
 }
 u32 count=0;
 for(u32 i=0;i<SEG;i++){
  s->prime[count]=2*i+1;
  count+=s->flag[i];
 }
 s->which=0;
 s->number=count;
 s->low=end;
}
static inline u64 advance(stream *s){
 while(s->which==s->number)refill(s);
 return s->low-2*SEG+s->prime[s->which++];
}
static stream x,y;
#define SCALE (1ULL<<32)
static inline u64 inverse(u64 p){return (SCALE+p-1)/p;}

/* A positive test uses the elementary order criterion in a prime field. */
typedef struct {u64 p,div[16],neg,one,r2;u32 r;} factors;
static factors factor(u64 p){
 factors result={0};
 result.p=p;
 u64 inv=1;
 for(int k=0;k<6;k++)inv*=2-p*inv;
 result.neg=0-inv;
 result.one=((u128)1<<64)%p;
 result.r2=(u128)result.one*result.one%p;
 u64 z=p-1;
 for(u32 i=0;i<nbase;i++){
  u32 d=base[i];
  if ((u64)d*d>z)break;
  if (z%d)continue;
  result.div[result.r++]=d;
  do z/=d; while(z%d==0);
 }
 if (z>1) result.div[result.r++]=z;
 return result;
}
/* Montgomery products modulo the odd prime f->p, with R=2^64. */
static inline u64 multiply(u64 x,u64 y,const factors *f){
 u128 w=(u128)x*y;
 u64 z=(w+(u128)((u64)w*f->neg)*f->p)>>64;
 return z>=f->p ? z-f->p : z;
}
static bool primitive(u64 g,const factors *f){
 u64 a=multiply(g,f->r2,f);
 for (u32 i=0;i<f->r;i++){
  u64 x=f->one,y=a,k=(f->p-1)/f->div[i];
  while(k){
   if(k&1)x=multiply(x,y,f);
   y=multiply(y,y,f);
   k>>=1;
  }
  if(x==f->one)return false;
 }
 return true;
}
static u64 checked,maxg,maxp,maxq;
static void pair(const factors *f,const factors *h){
 for (u32 j=0;j<nbase&&base[j]<f->p;j++){
  u64 g=base[j];
  if (primitive(g,f)&&primitive(g,h)){
   ++checked;
   if(g>maxg){maxg=g; maxp=f->p;maxq=h->p;}
   return;
  }
 }
 fprintf(stderr,"No witness at %llu and %llu\n", f->p,h->p); abort();
}
static u64 lower(u32 a){
 u64 B=0;
 while ((21*a*(B+1))*(21*a*(B+1))<100*(1ULL<<a))++B;
 return B;
}


/* A signature lists the exact divisors <=31. Any further distinct prime
   divisors are bounded below by consecutive primes starting at 37. */
static inline u32 signature(u64 z){
 return ((z%3==0)<<0)|((z%5==0)<<1)|((z%7==0)<<2)|((z%11==0)<<3)
       |((z%13==0)<<4)|((z%17==0)<<5)|((z%19==0)<<6)|((z%23==0)<<7)
       |((z%29==0)<<8)|((z%31==0)<<9);
}
typedef struct {u32 t,s; u64 h;} info;
static info data[2][1024][7];
static uint8_t good[1024][1024];
static void prepare_data(u32 a){
 u64 B=lower(a);
 for(u32 side=0;side<2;side++){
  u64 cap=(side?6ULL:2ULL)<<a;
  for(u32 mask=0;mask<1024;mask++){
   u64 z=2;
   for(u32 j=1;j<=10;++j)if(mask&(1u<<(j-1)))z*=base[j];
   u32 stop=11;
   while(z<=cap/base[stop])z*=base[stop++];
   for(u32 k=0;k<7;k++){
    info v={0,0,0};
    for(u32 j=0;j<stop;j++){
     if(j>=1&&j<=10&&!(mask&(1u<<(j-1))))continue;
     if(j<k)v.t++;else{v.s++;v.h+=inverse(base[j]);}
    }
    data[side][mask][k]=v;
   }
  }
 }
 for(u32 i=0;i<1024;i++)for(u32 j=0;j<1024;j++){
  good[i][j]=0;
  for(u32 k=0;k<7;k++){
   info u=data[0][i][k],v=data[1][j][k];
   u64 W=1ULL<<(u.t+v.t), s=u.s+v.s;
   if (u.h+v.h>=SCALE)continue;
   u64 delta=SCALE-u.h-v.h;
   if (s==0 ? W<=B : (B>=2*W&&(B-2*W)*delta>=W*(s-1)*SCALE)){
    good[i][j]=1;
    break;
   }
  }
 }
}

static void scan(u32 end){
 init();prepare();advance(&y);
 u64 n=1;
 clock_t start=clock();
 u32 a=2;
 for(;;){
  ++n;u64 p=advance(&x);advance(&y);u64 q=advance(&y);
  if(n==2)continue;
  if(q>=3*p)abort();
  while(p>=(1ULL<<(a+1))){
   ++a;
   if(a<20)continue;
   printf("p >= 2^%u: n=%llu p=%llu q=%llu checked=%llu largest=%llu (%llu,%llu) time=%.1fs\n",
    a,n,p,q,checked,maxg,maxp,maxq,(double)(clock()-start)/CLOCKS_PER_SEC);
   fflush(stdout);
   if(a>=end)return;
   if(a>=28)prepare_data(a);
  }
  if(a>=28 && good[signature(p-1)][signature(q-1)])continue;
  factors f=factor(p),h=factor(q);
  pair(&f,&h);
 }
}
int main(void){scan(39);return 0;}
