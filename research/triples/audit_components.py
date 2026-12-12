"""Second arithmetic check for the component arguments in components282.md.

The only iterated quantities are cardinalities, losses and admissible prices.
Use direct lower costs, the full two-loss interval, the energy minimum as a
rational piecewise expression, and individual values of the rich pair count.
"""
from math import comb
from fractions import Fraction as Q
from collections import Counter


def demand(ok,*data):
    if not ok:raise ArithmeticError(data)


STATS=Counter()
MINS={}


def keep(name,gap,*where):
    demand(gap>0,name,gap,*where)
    if name not in MINS or gap<MINS[name][0]:MINS[name]=gap,where


def inspect_near(n,k,sing):
    smooth=n-k-sing
    a=n-k
    K=k+sing
    pair=n-4-(2 if n%3==0 else 0)
    deficit=2*pair-sing*(smooth-k)
    total=87*(pair+4)-630
    if 31*K<=6*(n-32):return
    STATS['near outside old lemma']+=1
    exterior=Q(8*a*k,9)
    interior=a*min(a-1,k+8)-2*comb(k,2)
    if exterior+interior>total:return
    demand(a-1>=k+8 and smooth>=18)
    def permits(t):
        mixed=smooth*k-2*t
        triple=smooth*(smooth-1-sing)-mixed-deficit
        supplement=Q(8*triple,1)/Q(2*smooth+24,3)
        charge=exterior+sing*(a-1)+mixed+max(8*smooth,supplement)
        return charge<=total
    if not permits(comb(k,2)):return
    lo,hi=-1,comb(k,2)
    while lo+1<hi:
        mid=(lo+hi)//2
        if permits(mid):hi=mid
        else:lo=mid
    # Number of permitted failures from the cheapest possible charge.
    D=smooth+deficit+smooth*k-2*hi
    STATS['near translation']+=1
    def allowed(lam):
        users=smooth-lam
        left=users*lam
        cost=users*(1+k)+min(pair+comb(users,2),deficit)
        return left<=2*cost
    M=0
    while M<smooth and allowed(M+1):M+=1
    demand(M<smooth-1)
    first=next(l for l in range(M+1,smooth+1) if allowed(l))
    demand(all(allowed(i) for i in range(first,smooth+1)))
    L=smooth-first
    # Minimize over both losses explicitly, using no vertex formula.
    if 2*M>=first:
        costs=[l*(smooth-l) for l in range(M+1)]
        least=min(costs[x]+min(costs[first-x:]) for x in range(first-M,M+1))
        upper=2*(D+min(deficit,pair+comb(L,2))+(k+1)*L)
        keep('closure',least-upper,n,k,sing,first,M,hi)
    # All possible numbers of outliers, including zero.
    least_degree=first-(D//smooth)-k-1
    demand(least_degree>0)
    for s in range(smooth+1):
        if s*least_degree>deficit:break
        u=smooth-s
        keep('coset completion',u*(u-s)-D,n,k,sing,s)
        large=D-2*s*(u-s)
        if large<0:continue
        demand(0<=M<u)
        r=0
        while u*r<=(u+r)*M:
            STATS['possible hole counts']+=1
            t=Q(u**2*r,u+r)
            price=min(t,large)
            lower=Q((u*u-price)**2,u)
            if r:lower+=Q(price**2,r)
            upper=u**3-(u-M)*u*r
            # Some translate has at least the ceiling of the mean loss.
            least=(u*r+u+r-1)//(u+r)
            allowed_loss=min(least*(smooth-least),M*(smooth-M))<=D
            if lower<=upper and r*(u-r)<=large and allowed_loss:
                ell=K+s
                gap=(u+ell)*(u+ell-3)-(u+r)*(u+r-3)-4
                gap+=3*r*(u-5)-6*K*(6+r)-6*comb(ell,2)
                keep('reinsertion',gap,n,k,sing,s,r,hi)
                STATS['actual hole comparisons']+=1
            r+=1


def inspect_large(n,a,cap):
    k=n-a
    pair=n-4-2*(n%3==0)
    cost=(193*(pair+4)-1402)//2
    if a*(k+min(a-1,k+9))-2*comb(k,2)>cost:return
    # X is tested directly, including integers not attainable by rich lines.
    for X in range(pair+1):
        budget=cost-75*X-a*k
        if budget<18*a:break
        STATS['large with rich cost']+=1
        for q in (27,36):
            choices=[(h,u) for h in range(1,5) for u in range(q) if 9*h+u<q]
            worst=0
            for h,e in choices:
                worst=max(worst,(1+8*h)*(q-9*h-e))
                for j,f in choices:
                    if j>=h:
                        keep('actual overlap',k-e-f-X//2-9*h*j,n,k,X,q,h,e,j,f)
            if 2*((9+q)*a-worst)>2*budget+X*q:break
        else:
            demand(a<=cap,n,k,a,X)
            STATS['large not excluded']+=1


def main():
    for n in range(282,559):
        cap=165 if n<294 else 145 if n<306 else 135 if n<334 else 129
        for g in (0,1):
            for k in range(102):
                inspect_near(n,k,g)
        for a in range(130,n-101):
            inspect_large(n,a,cap)
    print('independent component checks',dict(STATS))
    for name,data in MINS.items():print('positive gap',name,data)


if __name__=='__main__':
    main()
