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

typedef struct {u64 value, score;} item;
#define MAXITEM 4000000
static item list[MAXITEM];
static factors *sides;
static u64 lo,hi,goal,bound,possible,tests;
static u32 used;
static u64 score(u32 r,u64 g){
 return bound*g + 256*(r>4 ? r-4:0)*SCALE;
}
static bool prime(u64 n) {
 for(u32 i=0;i<nbase;i++){
  u32 p=base[i];
  if ((u64)p*p>n)return true;
  if (n%p==0)return false;
 }
 abort();
}
static void inspect(u64 n){
 if(n<lo || n>=hi)return;
 ++tests;
 u64 g=0, m=n-1;
 u32 r=0;
 for(u32 i=0;i<nbase;i++){
  u32 p=base[i];
  if((u64)p*p>m)break;
  if(m%p)continue;
  if(++r>4)g+=inverse(p);
  do m/=p; while(m%p==0);
 }
 if(m>1 && ++r>4)g+=inverse(m);
 u64 v=score(r,g);
 if (v+possible<goal||!prime(n))return;
 if (used>=MAXITEM)abort();
 list[used++]=(item){n,v};
}
static u64 largest(u64 z,u32 r,u64 g,u32 i){
 for(;z<=(hi-1)/base[i];++i){
  z*=base[i];
  if (++r>4)g+=inverse(base[i]);
 }
 return score(r,g);
}
static void explore(u64 z,u32 r,u64 g,u32 i){
 if (largest(z,r,g,i)+possible<goal)return;
 if (i>=35 || score(r,g)+possible>=goal) {
  for(u64 m=z;m<hi;m+=z)inspect(m+1);
  return;
 }
 explore(z,r,g,i+1);
 if(z<=(hi-1)/base[i])
  explore(z*base[i],r+1,g+(r>=4 ? inverse(base[i]):0),i+1);
}
static int compare(const void *A,const void *B){
 const item *a=A,*b=B;
 return (a->score==b->score ? (a->value>b->value)-(a->value<b->value) : (a->score<b->score)-(a->score>b->score));
}
static void tail(u32 a){
 u64 b=lower(a);
 lo=1ULL<<a;hi=6*lo; used=0;tests=0;
 bound=b-512; goal=(bound+256)*SCALE;
 possible=largest(1,0,0,0);
 explore(2,1,0,1);
 qsort(list,used,sizeof(item),compare);
 u32 count=0;
 for(u32 i=0;i<used;i++)if(!i||compare(&list[i],&list[i-1]))list[count++]=list[i];
 sides=calloc(count,sizeof(factors));
 if(count&&!sides)abort();
 for(u32 i=0;i<count;i++)sides[i]=factor(list[i].value);
 u64 pairs=0;
 for(u32 i=0;i<count;i++){
  u64 p=list[i].value;
  for(u32 j=0;j<count&&list[i].score+list[j].score>=goal;j++){
   u64 q=list[j].value;
   if(p<2*lo && p<q && q<3*p){++pairs;pair(&sides[i],&sides[j]);}
  }
 }
 free(sides);
 printf("a=%u multiples=%llu total=%u unique=%u pairs=%llu\n",a,tests,used,count,pairs);fflush(stdout);
}
int main(void){
 init();
 tail(41);tail(40);tail(39);
 printf("checked=%llu largest=%llu (%llu,%llu)\n",checked,maxg,maxp,maxq);
 return 0;
}
