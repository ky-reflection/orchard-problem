"""Integers for the smooth cubic cap at 270..281 and an overlap check up to 558.

No point sets or arrangements are generated. The variable K counts all originals
outside the smooth locus, including a singular original if present.
"""
from collections import Counter
from math import comb

def require(ok,*details):
    if not ok:
        raise ArithmeticError(details)


def record(minima,key,value,*args):
    require(value>0,key,value,*args)
    item=(value,)+args
    if key not in minima or item<minima[key]:
        minima[key]=item


def test(n,K,stats,mins):
    m=n-K
    if K<4:
        require(31*K<=6*(n-32))
        stats['small complement']+=1
        return
    delta=2*(n%3==0)
    J=87*(n-delta)-630
    E=2*(n-4-delta)
    # W is 15 times the coefficient of the retained path count in L.
    W=9*m+51 if m<=165 else 10*m+120
    require(m>=161 and W>120 and 360*10<=8*W)
    P=9*J-8*m*K
    bound=(P*W-1080*m*(m-1))//(9*(W-120))
    floor=max(0,K*(m-K+1))
    if bound<floor:
        record(mins,'pair payment',floor-bound,n,K)
        stats['pair payment']+=1
        return
    D=m+min(bound,m*K+E)
    gap=[l for l in range(m+1) if (m-l)*(l-2*K-2)>E or l*(m-l)>D]
    require(gap,n,K)
    M=min(gap)-1
    high=max(gap)+1
    require(len(gap)==high-M-1 and 0<=M<high<=m)
    record(mins,'closure',high-2*M,n,K)
    h=high-D//m-K-1
    record(mins,'outlier degree',h,n,K)
    smax=E//h
    require(m>2*smax)
    record(mins,'coset completion',(m-smax)*(m-2*smax)-D,n,K)
    for s in range(smax+1):
        u=m-s
        B=D-2*s*(u-s)
        if B<0:continue
        require(u>M,n,K,s)
        stats['outlier counts']+=1
        for r in range(1+u*M//(u-M)):
            stats['candidate holes']+=1
            if r*(u-r)>B:continue
            ell=K+s
            slack=2*u*ell-2*ell*ell-6*u+2+r*(u-r)-6*K*r
            record(mins,'reinsertion',slack,n,K,s,r)
            stats['hole comparisons']+=1
    stats['translations']+=1


def small_caps(n):
    # The two rough reducible caps exclude the whole pencil and force J8 >= 16.
    L=max(i for i in range(2,n+1) if comb(i,2)<=n-4)
    A=max(i for i in range(2,n+1) if i*(i-1)<=i*(n-i)+2*n)
    require(L<=24 and 2*A<=n+8 and max(161,L+A,3*L)<n-7)
    # Minimum over y uses the sign of 448 - 4a and 7y+X<=n.
    # These are integer X values, including all allowed high-line totals.
    for a in range(87,A+1):
        for X in range(n+1):
            y=(n-X)//7 if a>112 else 0
            lower4=64*n+(2*n-8*y-X-2*a)*(2*a-32)+a*max(0,4*(a-17)-2*X)
            require(lower4>4*(87*n-630-384*y-76*X),n,a,X,y)
    require(n-1-159+9>=18 and 2*L<=159)


def main():
    for lo,hi in ((270,281),(282,558)):
        stats,mins=Counter(),{}
        for n in range(lo,hi+1):
            if hi==281:
                small_caps(n)
            for K in range(1,n-160 if hi==281 else 103):
                test(n,K,stats,mins)
        print('range',lo,hi,dict(stats))
        print('positive margins',mins)
    print('smooth cap 160, conic cap 86, line cap 24 at 270..281')
    print('alternative exclusion for K=1..102 at 282..558')


if __name__=='__main__':
    main()
