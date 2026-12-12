"""Independent upper bounds on mesh prices before compression.

Use the reverse flow verifier, a second generation of the entry rows, two
cyclic boundary counts, and unbounded knapsack in class-first order.
"""
from collections import Counter,defaultdict
from bisect import bisect_left
from audit_282 import CHECKS,S,J,cycles,data,profiles,require
from audit_range import cost


def prices(a,lim):
    cap=a*(a-3)+6
    if a>=42:
        candidates=[a*a-7*a+36]
        for u in range(a-3,a+1):
            for r in range(9):
                # Take either sign at each pivot, removing the bad pivots
                # and at most the six degeneracies and five choices per hole.
                retained=2*u-2*(r*(r-1)//2+4*r+6+5*r)
                forbidden=max(0,2*(retained-3))
                full=(u+r)*(u+r-3)+6
                candidates.append(full-3*r*(u-5)-forbidden)
        cap=max(candidates)
    h=cap//22
    require(h<=J)
    cycle=Counter()
    for n in range(12,a//2+1):
        cycle |= cycles(n)
    require(all(w*S<=m*max(9000,300*a-2300) for m,w in cycle.items()),a)
    dp=[0]*(h+1)
    prev=0
    for j in range(1,h+1):
        prev=max(prev,cycle[j])
        unit=max(prev,lim[j])//6*6
        if unit<=18*j:continue
        for m in range(j,h+1):
            dp[m]=max(dp[m],dp[m-j]+unit)
    for m in range(h+1):
        yield m,min(cap-4*m,dp[m])//6*6


def main():
    claimed=defaultdict(list)
    for a,g,m,w in data('curves_mesh.csv'):
        require(g==0 and w%6==0 and m>=0 and w>=0)
        claimed[a].append((m,w))
    require(set(claimed)==set(range(42,161)))
    for a,g,lim in profiles(cost):
        pp=claimed[a]
        if a>=42:
            require(pp[0]==(0,0) and all(j>i for (i,_),(j,_) in zip(pp,pp[1:])))
            require(all(w*S<=max(9000,300*a-2300)*m for m,w in pp))
        # Every line above 18m is covered by a point or a chord on one
        # side of the kink at a. This proves the claim at every tax.
        xx=[m for m,w in pp]
        for m,w in prices(a,lim):
            CHECKS['capacities']+=1
            if w<=18*m:continue
            j=bisect_left(xx,m)
            require(a>=42 and j<len(pp),a,m)
            y,v=pp[j]
            if m==y:
                require(w<=v,a,m,w,v)
                CHECKS['vertices']+=1
            else:
                require(j>0)
                x,u=pp[j-1]
                require(not (x<a<y) and (w-u)*(y-x)<=(v-u)*(m-x),a,m)
                CHECKS['interpolated']+=1
        if a%20==0:print('through',a,dict(CHECKS),flush=True)
        if a==160:break
    require(a==160)
    print('mesh excess for every price and every nonnegative repeat charge OK')


if __name__=='__main__':
    main()
