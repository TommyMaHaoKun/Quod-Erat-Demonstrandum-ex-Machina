using System;
using System.Collections.Generic;
public static class BerryCrossCheck {
    const long Unit = 1L << 24;
    const int Side = 325;
    static long[] A = new long[Side];
    static long[] B = new long[Side];
    static long[] gap = new long[Side*Side];
    static int ix(int k, int wins) { return (k*(k+1))/2+wins; }
    static long up(long num, long den) { return (num >= 0 ? num+den-1 : num) / den; }
    struct Box {
        public long lo, hi, s, S, t, T;
    }
    static long posterior(long prior, long mass, int observations, int wins, bool ceil) {
        if (observations == 0) return prior;
        long num = prior*mass + wins*Unit*Unit;
        long den = mass+observations*Unit;
        return ceil ? up(num, den) : num/den;
    }
    static bool positive(int nt, int dt, int ns, int ds, int h, Box b) {
        // Independent storage for each count quadruple. Use the sign of
        // mass derivative to select the extremizer in each arm separately.
        for (int k=0; k<=h; ++k) for (int r=0; r<=k; ++r) {
            int x=nt-dt+r, y=ns-ds+r, pos=ix(k,r);
            long t=b.hi*(nt+k) >= x*Unit ? b.T : b.t;
            long s=b.lo*(ns+k) >= y*Unit ? b.s : b.S;
            A[pos]=posterior(b.hi,t,nt+k,x,true);
            B[pos]=posterior(b.lo,s,ns+k,y,false);
        }
        for (int k=h; k>=0; --k) for (int i=0; i<=k; ++i) {
            int j=k-i;
            for (int a=0; a<=i; ++a) {
                int ip=ix(i,a), ip1=ix(i+1,a);
                long p=A[ip];
                for (int b1=0; b1<=j; ++b1) {
                    int jp=ix(j,b1), jp1=ix(j+1,b1);
                    long q=B[jp];
                    int idx=ip*Side+jp;
                    if (k==h) { gap[idx]=p-q; continue; }
                    long posWin=Math.Max(0L,gap[(ip1+1)*Side+jp]);
                    long posLoss=Math.Max(0L,gap[ip1*Side+jp]);
                    long negWin=Math.Min(0L,gap[ip*Side+jp1+1]);
                    long negLoss=Math.Min(0L,gap[ip*Side+jp1]);
                    gap[idx]=posLoss+negLoss+up(p*(posWin-posLoss)+q*(negWin-negLoss),Unit);
                }
            }
        }
        return gap[0]>0;
    }
    static bool unresolved(int i,int j,int d,int e,int h,Box b) {
        if (!positive(i,d,j,e,h,b)) return false;
        // Use the possible remaining number of observations on arm one
        // to recover its prefix just before the last update of arm two.
        for (int rem=1; rem<=i; ++rem) {
            int u=i-rem;
            for (int v=Math.Max(0,d-rem); v<=Math.Min(u,d-1); ++v) {
                if (u*(Unit-b.lo) >= v*Unit && positive(j,e,u,v,h+rem,b)) return true;
            }
        }
        return false;
    }

    static long influence(long u,long v,int k) {
        return (v-u)*Unit/(v+Unit*k)*k*Unit/(u+Unit*k);
    }
    static long count(int i,int j,int d,int e,int h,Box first) {
        Stack<Box> todo=new Stack<Box>();
        todo.Push(first);
        long leaves=0;
        while (todo.Count>0) {
            Box b=todo.Pop();
            long shift=(j-i)*Unit;
            b.s=Math.Max(b.s,b.t-shift);
            b.S=Math.Min(b.S,b.T);
            b.t=Math.Max(b.t,b.s);
            b.T=Math.Min(b.T,b.S+shift);
            if (b.s>b.S || b.t>b.T) continue;
            if (!unresolved(i,j,d,e,h,b)) { ++leaves; continue; }
            long P=b.hi-b.lo, S=influence(b.s,b.S,j), T=influence(b.t,b.T,i);
            long M=Math.Max(P,Math.Max(S,T));
            if (M<4) throw new InvalidOperationException();
            Box c=b;
            if (P==M) { c.hi=b.lo=(b.lo+b.hi)/2; }
            else if (S==M) { c.S=b.s=(b.s+b.S)/2; }
            else { c.T=b.t=(b.t+b.T)/2; }
            todo.Push(b);
            todo.Push(c);
        }
        return leaves;
    }
    public static void Run(int through) {
        for (int n=1; n<=through; ++n) {
            int cases=0;
            long leaves=0;
            for (int h=1; h<n; ++h) for (int i=1; 2*i<n-h; ++i) {
                int j=n-h-i;
                for (int e=2; e<j; ++e) for (int d=1; d<e && d<=i; ++d) {
                    if (i>1 && i==d) continue;
                    int delta=j*d-i*e;
                    if (delta<1 || delta>=(e-d)*h) continue;
                    Box b=new Box();
                    b.lo=(i-d)*Unit/i;
                    b.hi=up((j-e)*Unit,j);
                    if(i>1) b.hi=Math.Min(b.hi,up((i-d)*Unit,i-1));
                    if(b.lo>b.hi) continue;
                    b.S=b.T=up((h*(e-d)-delta)*Unit*j,delta);
                    ++cases;
                    leaves+=count(i,j,d,e,h,b);
                }
            }
            Console.WriteLine("{0} {1} {2}",n,cases,leaves);
        }
    }
}
