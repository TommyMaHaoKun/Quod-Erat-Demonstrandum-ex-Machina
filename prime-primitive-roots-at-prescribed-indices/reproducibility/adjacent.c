/* The adjacent-prime variant uses the same factor and signature routines. */
#define main double_index_main
#include "stream.c"
#undef main
int main(void){
 init();prepare();
 u64 q=advance(&x),n=1;
 clock_t start=clock();
 u32 a=2;
 for(;;){
  ++n;u64 p=q;q=advance(&x);
  if(n==2||n==4||n==8)continue;
  if(q>=3*p)abort();
  while(p>=(1ULL<<(a+1))){
   ++a;
   if(a<20)continue;
   printf("p >= 2^%u: n=%llu p=%llu q=%llu checked=%llu largest=%llu (%llu,%llu) time=%.1fs\n",
    a,n,p,q,checked,maxg,maxp,maxq,(double)(clock()-start)/CLOCKS_PER_SEC);
   fflush(stdout);
   if(a>=39)return 0;
   if(a>=28)prepare_data(a);
  }
  if(a>=28 && good[signature(p-1)][signature(q-1)])continue;
  factors f=factor(p),h=factor(q);
  pair(&f,&h);
 }
}
