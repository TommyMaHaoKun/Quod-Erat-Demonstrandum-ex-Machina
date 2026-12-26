/* Independent direct test below 2^29 and a deterministic sample above it.
   Each selected odd prime is sieved in a block of 2^20 consecutive integers.
   All modular powers use ordinary remainders and verify the order criterion. */
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t U;
typedef __uint128_t W;
enum { N=1<<20, LIMIT=400000 };
static uint8_t cross[N],sieve[LIMIT];
static uint32_t prime[40000],count;
static U nprimes,ntests,nfallback,maxc,maxt,firstbad;
static void init(void) {
    for(uint32_t i=2;i<LIMIT;i++) if(!sieve[i]){
        prime[count++]=i;
        for(uint32_t j=i+i;j<LIMIT;j+=i)sieve[j]=1;
    }
}
static U power(U a,U k,U p) {
    U z=1;
    if (p<1ULL<<31) {
        uint32_t r=1,b=a,q=p;
        while(k) {
            if(k%2)r=(U)r*b%q;
            k/=2;
            b=(U)b*b%q;
        }
        return r;
    }
    while(k) {
        if(k%2)z=(W)z*a%p;
        k/=2;
        a=(W)a*a%p;
    }
    return z;
}
static int noncube(U p,U g) {
    return g && power(g,(p-1)/3,p)!=1;
}
static void direct(U p) {
    U z=p-1,div[20];
    int r=0;
    ++ntests;
    for(uint32_t i=0;i<count;i++) {
        U d=prime[i];
        if(d*d>z)break;
        if(z%d==0){
            div[r++]=(p-1)/d;
            while(z%d==0) z/=d;
        }
    }
    if(z>1)div[r++]=(p-1)/z;
    for(U m=2;m<=256;m++)for(U n=1;n<m;n++) {
        U a=m*m-n*n,b=2*m*n,c=m*m+n*n;
        if(c>=p) break;
        if(a*a+b*b!=c*c||a==b||a>=c||b>=c)abort();
        U h=a*b*c%p;
        if(p%3==1 && !noncube(p,h)) continue;
        for(U t=1;t<=256&&c*t<p;t++) {
            U g=(W)(a*t)*(b*t)*(c*t)%p;
            if(!g)abort();
            int i=0;
            while(i<r && power(g,div[i],p)!=1)i++;
            if(i==r) {
                if(c>maxc)maxc=c;
                if(t>maxt)maxt=t;
                return;
            }
        }
    }
    fprintf(stderr,"No witness at %" PRIu64 "\n",p);
    abort();
}
static int shape(U p) {
    if(p%3==2) return 1;
    /* Independently enumerate primitive and nonprimitive shapes by legs. */
    static U values[256],size=0;
    if(!size)for(U c=5;c<=85;c++)for(U a=1;a<c;a++)for(U b=a+1;b<c;b++) {
        if(a*a+b*b==c*c) {
            if(size>=256)abort();
            values[size++]=a*b*c;
        }
    }
    for(U j=0;j<size;j++) if(noncube(p,values[j]))return 1;
    return 0;
}
static void block(U lo){
    memset(cross,0,sizeof(cross));
    U hi=lo+N;
    for(uint32_t i=0;i<count;i++){
        U d=prime[i];
        if(d*d>=hi)break;
        U start=(lo+d-1)/d*d;
        if(start<d*d)start=d*d;
        for(U j=start;j<hi;j+=d) cross[j-lo]=1;
    }
    for(U p=lo+1;p<hi;p+=2){
        if(p<=31||cross[p-lo])continue;
        nprimes++;
        if(p>=1ULL<<29) {
            if(shape(p))continue;
            nfallback++;
            if(!firstbad)firstbad=p;
        }
        direct(p);
    }
}
static void report(int k) {
    printf("k=%d primes=%" PRIu64 " direct=%" PRIu64 " fallback=%" PRIu64 " first=%" PRIu64 " maxc=%" PRIu64 " maxt=%" PRIu64 "\n",k,nprimes,ntests,nfallback,firstbad,maxc,maxt);
    fflush(stdout);
}
int main(void) {
    init();
    for(U j=0;j<512;j++) {
        block(j*N);
        if((j+1)%64==0)report((int)(j+1));
    }
    nprimes=ntests=nfallback=firstbad=maxc=maxt=0;
    for(int a=29;a<37;a++) {
        U width=1ULL<<a;
        for(int j=0;j<16;j++)block(width+width*j/16);
        block(2*width-N);
        report(a);
    }
}
