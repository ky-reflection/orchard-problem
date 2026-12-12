"""Independent verification of the two near-cubic estimates below 282.

Use direct fractional payments and the two separate counts in the
tangent argument. No profiles or bounds from the first checker are imported.
"""
from fractions import Fraction as Q
from collections import Counter
from math import comb


def req(condition,*data):
    if not condition:raise ArithmeticError(data)


def compute(n,stats):
    budget=87*(n-2*(n%3==0))-630
    e=2*(n-4-2*(n%3==0))
    for m in range(161,n):
        k=n-m
        if k<4:
            req((n-32)*6>=31*k)
            continue
        left=Q(budget)-Q(8*m*k,9)
        slope=8+(Q(3*m-23,5) if m<=165 else Q(2*m,3))
        req(3*8/slope<=Q(8,10) and 8/slope<1)
        def pays(s):
            return s+max(0,m*(m-1)-s)*8/slope<=left
        S=max(0,m*k-2*comb(k,2))
        if not pays(S):
            stats['payment']+=1
            continue
        # Largest allowed S by bisection on its direct necessary payment.
        j=m*k+e+1
        while S+1<j:
            t=(S+j)//2
            if pays(t):S=t
            else:j=t
        D=m+S
        def ok(loss):
            size=m-loss
            used=size*loss
            return used<=D and used<=e+2*size*(k+1)
        low=0
        while ok(low+1):low+=1
        hi=next(i for i in range(low+1,m+1) if ok(i))
        req(2*low<hi,n,k,low,hi)
        stats['translation']+=1
        degree=hi-(D//m)-(1+k)
        req(degree>0)
        for u in range(m,-1,-1):
            s=m-u
            if s*degree>e:break
            req(u*(u-s)>D and u>low)
            if D<2*s*(u-s):continue
            r=0
            while u*r<=(u+r)*low:
                stats['candidate holes']+=1
                if r*(u-r)+2*s*(u-s)<=D:
                    # Each proper tangency removes three successful tuples.
                    # Reusing it in an exact triple adds six. Taking u such
                    # tangencies at every size overestimates the total.
                    completed=u*u-r*(u-r)-3*u
                    added=6*(u+k*r+comb(n-u,2))
                    difference=n*(n-3)+2-completed-added
                    req(difference>0,n,k,s,r)
                    stats['least']=min(stats['least'],(difference,n,k,s,r))
                    stats['reinsertion']+=1
                r+=1

    for a in range(87,n+1):
        if a*(a-1)>a*(n-a)+2*n:continue
        for y in range((n-7)//7+1):
            # The cost difference is affine except at 2(a-17).
            for X in {0,min(2*(a-17),n-7-7*y),n-7-7*y}:
                clean=Q(n-a-4*y)-Q(X,2)
                pay=16*n+clean*(a-16)+a*max(0,a-17-Q(X,2))
                req(pay>87*n-630-384*y-76*X,n,a,y,X)
                stats['conic']+=1


if __name__=='__main__':
    stats=Counter()
    stats['least']=(10**9,)
    for n in range(270,282):
        compute(n,stats)
    print('independent caps',dict(stats))
