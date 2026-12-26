/* Exact parameter box verifier for the posterior-crossing argument.
   C11.  The integer scale is 2^24 and n <= 24. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
typedef int64_t I;
#define ONE INT64_C(16777216)
#define MAX 26
typedef struct {I p,P,s,S,t,T;} box;
static I lo(I x,I y){return x<y?x:y;}
static I hi(I x,I y){return x>y?x:y;}
static I ceiling(I a,I b){return a/b+(a%b>0);}
static I upper(int i,int j,int d,int e,int h,box z){
    I a[MAX][MAX],b[MAX][MAX];
    static I g[MAX][MAX][MAX];
    for(int k=0;k<=h;k++)for(int m=0;m<=k;m++){
        I w1=(i-d+m)*ONE*ONE, w2=(j-e+m)*ONE*ONE;
        a[k][m]=(i+k==0?z.P:hi(ceiling(z.P*z.t+w1,z.t+ONE*(i+k)),ceiling(z.P*z.T+w1,z.T+ONE*(i+k))));
        b[k][m]=(j+k==0?z.p:lo((z.p*z.s+w2)/(z.s+ONE*(j+k)),(z.p*z.S+w2)/(z.S+ONE*(j+k))));
    }
    for(int l=0;l<=h;l++)for(int m=0;m<=l;m++)for(int r=0;r<=h-l;r++)
        g[l][m][r]=a[l][m]-b[h-l][r];
    for(int k=h-1;k>=0;k--)for(int l=0;l<=k;l++)for(int m=0;m<=l;m++){
        I left=a[l][m];
        for(int r=0;r<=k-l;r++){
            I right=b[k-l][r];
            I v=left*hi(g[l+1][m+1][r],0)+(ONE-left)*hi(g[l+1][m][r],0)
                +right*lo(g[l][m][r+1],0)+(ONE-right)*lo(g[l][m][r],0);
            g[l][m][r]=ceiling(v,ONE);
        }
    }
    return g[0][0][0];
}
static int possible(int i,int j,int d,int e,int h,box z){
    if(upper(i,j,d,e,h,z)<=0)return 0;
    for(int u=0;u<i;u++)for(int v=0;v<d&&v<=u;v++){
        if(d-v>i-u || v*ONE>u*(ONE-z.p))continue;
        if(upper(j,u,e,v,h+i-u,z)>0)return 1;
    }
    return 0;
}
static I verify(int i,int j,int d,int e,int h,box z){
    if(z.s>z.T || z.t>z.S+ONE*(j-i))return 0;
    z.s=hi(z.s,z.t-ONE*(j-i));z.S=lo(z.S,z.T);
    z.t=hi(z.t,z.s);z.T=lo(z.T,z.S+ONE*(j-i));
    if(!possible(i,j,d,e,h,z))return 1;
    I w0=z.P-z.p;
    I w1=(((z.S-z.s)*ONE)/(z.S+ONE*j)*j*ONE)/(z.s+ONE*j);
    I w2=(((z.T-z.t)*ONE)/(z.T+ONE*i)*i*ONE)/(z.t+ONE*i);
    box y=z;
    if(hi(w0,hi(w1,w2))<4){
        printf("insufficient scale at %d %d %d %d %d box %lld %lld %lld %lld %lld %lld\n",i,j,d,e,h,
            (long long)z.p,(long long)z.P,(long long)z.s,(long long)z.S,(long long)z.t,(long long)z.T);exit(2);
    }
    if(w0>=w1&&w0>=w2)y.P=z.p=(z.p+z.P)/2;
    else if(w1>=w2)y.S=z.s=(z.s+z.S)/2;
    else y.T=z.t=(z.t+z.T)/2;
    I high=verify(i,j,d,e,h,z);
    return high+verify(i,j,d,e,h,y);
}
int main(int argc,char**argv){
    int limit=argc>1?atoi(argv[1]):15;
    if(limit<1 || limit>24)return 1;
    for(int n=1;n<=limit;n++){
        I leaves=0;int cases=0;
        for(int i=1;i<n;i++)for(int j=i+1;j<n-i;j++){
            int h=n-i-j;
            for(int d=1;d<=i;d++)for(int e=d+1;e<j;e++){
                int m=j*d-i*e;
                if(m<=0 || h*(e-d)<=m || (i>1 && i==d))continue;
                I tmax=ceiling(ONE*j*(h*(e-d)-m),m);
                I pmin=ONE*(i-d)/i,pmax=ceiling(ONE*(j-e),j);
                if(i>1)pmax=lo(pmax,ceiling(ONE*(i-d),i-1));
                if(pmin>pmax)continue;
                leaves+=verify(i,j,d,e,h,(box){pmin,pmax,0,tmax,0,tmax});
                cases++;
            }
        }
        printf("%d %d %lld\n",n,cases,(long long)leaves);fflush(stdout);
    }
    return 0;
}
