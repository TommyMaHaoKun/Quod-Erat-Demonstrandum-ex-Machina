/* Exact order checks with binary powers and ordinary integer remainders. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t U;
typedef __uint128_t W;
#define M 1800
typedef struct {
    U p, score, factors[16];
    int r;
    unsigned char status[M];
} Item;
static U prime[M];
static U modpow(U x,U y,U n) {
    U v=1;
    for(;y;y/=2) {
        if (y%2) v=(W)v*x%n;
        x=(W)x*x%n;
    }
    return v;
}
static int works(Item *a, int i) {
    if (!a->status[i]) {
        int good=1;
        for (int j=0;j<a->r;j++) {
            if (modpow(prime[i],(a->p-1)/a->factors[j],a->p)==1) {
                good=0;
                break;
            }
        }
        a->status[i]=good+1;
    }
    return a->status[i]-1;
}
static int rev(const void *x,const void *y) {
    const Item *a=*(Item *const *)x, *b=*(Item *const *)y;
    if(a->score==b->score)return (a->p>b->p)-(a->p<b->p);
    return(a->score<b->score)-(a->score>b->score);
}
int main(int argc,char **argv) {
    if(argc!=2) return 1;
    FILE *fp=fopen(argv[1],"r");
    if(!fp) return 1;
    int a,n;
    U target;
    if(fscanf(fp,"%d %" SCNu64 " %d",&a,&target,&n)!=3)abort();
    Item *items=calloc(n,sizeof(Item));
    Item **ranked=calloc(n,sizeof(Item *));
    for (int i=0;i<n;i++) {
        Item *it=ranked[i]=items+i;
        if(fscanf(fp,"%" SCNu64 " %" SCNu64 " %d",&it->p,&it->score,&it->r)!=3||it->r>16)abort();
        U z=it->p-1;
        for(int j=0;j<it->r;j++) {
            U d;
            if(fscanf(fp,"%" SCNu64,&d)!=1||d<2||z%d) abort();
            it->factors[j]=d;
            while(z%d==0)z/=d;
        }
        if(z!=1)abort();
    }
    fclose(fp);
    for (int k=2,i=0;i<M;k++){
        int d=2;
        while(d*d<=k&&k%d)d++;
        if(d*d>k)prime[i++]=k;
    }
    qsort(ranked,n,sizeof(Item *),rev);
    U pairs=0,maxw=0,mp=0,mq=0;
    for (int i=0;i<n;i++) {
        Item *p=items+i;
        if(p->p>=(2ULL<<a))break;
        for(int j=0;j<n&&p->score+ranked[j]->score>=target;j++) {
            Item *q=ranked[j];
            if(q->p<=p->p||q->p>=3*p->p)continue;
            int k=0;
            while(k<M&&(!works(p,k)||!works(q,k))) k++;
            if(k==M||prime[k]>=p->p)abort();
            if(prime[k]>maxw){maxw=prime[k];mp=p->p;mq=q->p;}
            pairs++;
        }
    }
    printf("a=%d candidates=%d pairs=%" PRIu64 " maximum=%" PRIu64 " (%" PRIu64 ",%" PRIu64 ")\n",a,n,pairs,maxw,mp,mq);
    free(items);free(ranked);
}
