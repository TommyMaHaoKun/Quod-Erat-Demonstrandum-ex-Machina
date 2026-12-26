#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdbool.h>
#include <inttypes.h>
#include <assert.h>
#include <time.h>
typedef unsigned long long u64;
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
static stream x;
#define SCALE (1ULL<<32)
static inline u64 inverse(u64 p){return (SCALE+p-1)/p;}

/* A positive test uses the elementary order criterion in a prime field. */
typedef struct {u64 p,div[16],neg,one,r2;u32 r;} factors;
static factors setup(u64 p){
 factors result={0};
 result.p=p;
 u64 inv=1;
 for(int k=0;k<6;k++)inv*=2-p*inv;
 result.neg=0-inv;
 result.one=((u128)1<<64)%p;
 result.r2=(u128)result.one*result.one%p;
 return result;
}
static factors factor(u64 p){
 factors result=setup(p);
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

static inline bool noncube(u64 g,const factors *f){
 u64 x=f->one,y=multiply(g%f->p,f->r2,f),k=(f->p-1)/3;
 while(k){
  if(k&1)x=multiply(x,y,f);
  y=multiply(y,y,f);
  k>>=1;
 }
 return x!=f->one;
}
static inline u64 product(u64 m,u64 n){
 return 2*m*n*(m*m-n*n)*(m*m+n*n);
}
/* A small-shape certificate: if 3 does not divide p-1 any shape works.
   Otherwise test the elements with hypotenuse at most 85. */
static bool small_shape(u64 p){
 if(p%3==2)return true;
 factors f=setup(p);
 for(u64 m=2;m<=9;m++)for(u64 n=1;n<m&&m*m+n*n<=85;n++)
  if(noncube(product(m,n),&f))return true;
 return false;
}
static u64 tested,cleared,maxc,maxt,last;
/* Search explicitly for a triangle and a scale passing the order criterion. */
static void witness(u64 p){
 factors f=factor(p);
 ++tested; last=p;
 for(u64 m=2;m<=256;m++)for(u64 n=1;n<m;n++){
  u64 c=m*m+n*n;
  if (c>=p)break;
  u64 g=product(m,n)%p;
  if(p%3==1&&!noncube(g,&f))continue;
  for(u64 t=1;t<=256&&c*t<p;t++){
   u64 v=(u128)g*t*t*t%p;
   if (!primitive(v,&f))continue;
   if (c>maxc)maxc=c;
   if (t>maxt)maxt=t;
   return;
  }
 }
 fprintf(stderr,"No witness for %llu\n",p);abort();
}
int main(void){
 init();prepare();
 clock_t start=clock();
 u32 a=5;u64 index=1;
 for(;;){
  u64 p=advance(&x);++index;
  if(p<=31)continue;
  while(p>=(1ULL<<(a+1))){
   ++a;
   if(a<20)continue;
   printf("2^%u next=(%llu,%llu) direct=%llu small=%llu maxc=%llu maxt=%llu last=%llu time=%.1fs\n",
      a,index,p,tested,cleared,maxc,maxt,last,(double)(clock()-start)/CLOCKS_PER_SEC);
   fflush(stdout);
   if(a>=37)return 0;
  }
  if(p>=(1ULL<<29)&&small_shape(p))++cleared;
  else witness(p);
 }
}
