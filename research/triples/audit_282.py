"""Second pass for 282. Check the full profiles before compression.

Call the same validated allocation primitive, in reverse row order. Regenerate
the rows of each label model independently. Use a size-first unbounded
knapsack recurrence, then compare directly to every listed price.
"""
import csv
from collections import Counter,defaultdict
from functools import cache
from pathlib import Path
import re

from audit_bands import positive, table
from check_six import cuts
from check_labels import allocate, require

ROOT=Path(__file__).resolve().parent
S=500
J=1340
CHECKS=Counter()


def data(f):
    with (ROOT/f).open(encoding='ascii') as h:
        return [tuple(map(int,row)) for row in list(csv.reader(h))[1:]]


def lean_profile(name='orchard_282.lean'):
    src=(ROOT/name).read_text(encoding='utf-8')
    block=src.split('def profiles : List Profile := [',1)[1].split('def factor',1)[0]
    result=[]
    for a,g,pairs in re.findall(r'⟨(\d+), (\d+), \[(.*?)\]⟩',block):
        result.append((int(a),int(g),0,0))
        for m,w in re.findall(r'\((\d+),(\d+)\)',pairs):
            result.append((int(a),int(g),int(m),int(w)))
    return result


def arc(n):
    sets=[[] for _ in range(3)]
    for i in range(n-11,-1,-1):
        x=i+4
        for j in range(n-8-x,-1,-1):
            y=j+4
            z=n-x-y
            sets[(x-z)%3].append((6,x-z,y-x,z-y))
    return sets


def split(n):
    for N in range(n-6,n//2,-1):
        h=n-N
        if N<12:continue
        by=[[],[]]
        for d in range(N-4,3,-1):
            for i in range(h-2,0,-1):
                w=6-2*(min(d,N-d)==4)-4*(min(i,h-1-i)==1)
                by[(d+i)%2].append((w,i,d+i,N-d+i))
        yield from by
    if n%2 and n>=25:
        k=(n-1)//2
        yield [(6-2*(j-i==4)-2*(j==k-2)-2*(i==1),j+i,i,j)
               for j in range(k-2,4,-1) for i in range(j-4,0,-1)]
    n-=4
    for x in range(6,n//3+1):
        if (x+n)%2: continue
        y=(n-x)//2
        yield [(6-2*(i==1 or i==x-2)-2*(j==1 or j==y-2),j+i,i,j)
               for j in range(y-2,0,-1) for i in range(x-2,0,-1)]


def test_cost(rows,p):
    CHECKS['allocations']+=1
    return 10**8-allocate(rows,p,10**8,('audit',p))


def profiles(cost=test_cost):
    prior=[0]*(J+1)
    for a in range(13,166):
        rate=max(9000,300*a-2300)
        blocks=arc(a)
        ps=cuts(a)
        lines=[(p,max(cost(rows,p) for rows in blocks)) for p in ps]
        require(lines[-1]==(rate,0),a,lines[-1])
        cur=[max(prior[m],min((m*m+3)//2,min((p*m+w)//S for p,w in lines)))
             for m in range(J+1)]
        for model in split(a):
            rows=[(6,i,j,k) for w,i,j,k in model if w!=0]
            CHECKS['other models']+=1
            total=6*len(rows)
            require(cost(rows,rate)==0,'linear',a)
            need=[m for m in range(1,min(J,total//18)+1)
                  if min(total,(m*m+3)//2,rate*m//S)>max(18*m,cur[m])]
            for p in [ps[0],*ps[1:-1]]:
                if not need:break
                d=cost(rows,p)
                need=[m for m in need if (p*m+d)//S>max(18*m,cur[m])]
            require(not need,a,need[:4])
        yield a,0,cur
        prior=cur


@cache
def cycles(n):
    cap=Counter()
    # users v and singles u, so the repeated users are v-u
    for v in range(1,n+1):
        for u in range(v+1):
            def upper(k):
                # Count outward edges of intervals directly.
                def boundary(m):
                    return 2*sum(min(d,m,n-m) for d in range(1,k+1))
                h=v-u
                near=h*max(0,2*k+v-n)
                far=max(0,boundary(h)-h*(n-v))
                initial=v*(v-1)+u-(u*u+1)//2-near-far
                cap2=max(v*v-i*i-(u-i)**2-h*(2*k+1)-boundary(i)-boundary(u-i)
                         for i in range(u+1))+(n-v)*min(2*k,v)
                return min(initial,cap2)
            z3=upper(3)
            for r in range(1,n+1):
                m=r+2*v-u
                def point(k,edges):
                    if n%2: return min(edges,r*(n-2*k-1))
                    good=min(r,n//2)
                    return min(edges,r*(n-2*k-2)+2*good)
                cap[m]=max(cap[m],3*point(3,z3))
    return cap


def combine(a,lim):
    aa=a*(a-3)+6
    cap=min(aa-54,(a-3)*aa//(a-1))
    h=cap//20
    require(h<=J)
    cycle=Counter()
    for n in range(12,a//2+1): cycle |= cycles(n)
    require(all(w*S<=m*max(9000,300*a-2300) for m,w in cycle.items()),a)
    dp=[0]*(h+1)
    prev=0
    for l in range(1,h+1):
        prev=max(prev,cycle[l])
        unit=max(prev,lim[l])//6*6
        if unit<=18*l:continue
        for j in range(l,h+1):
            dp[j]=max(dp[j],dp[j-l]+unit)
    return [(j,min(cap-2*j,dp[j])//6*6) for j in range(h+1)]


def audit():
    from check_318 import read_csv
    rows=table('orchard_282.lean')
    require(rows==data('bands282.csv')==read_csv('bands282.csv'))
    d=lean_profile()
    require(d==data('curves282.csv'))
    print('Lean tables match',len(rows),'bands and',len(d),'profile records',flush=True)
    P=sorted(set(r[8] for r in rows))
    values=defaultdict(dict)
    for a,g,model in profiles():
        profile=combine(a,model)
        if a<42:
            require(all(w<=18*j for j,w in profile),a)
            continue
        claimed=[(j,w) for t,c,j,w in d if (a,g)==(t,c)]
        for p in P:
            answer=max(100*w-p*m for m,w in profile)
            require(answer==max(100*w-p*m for m,w in claimed),a,g,p)
            values[p][a,g]=answer
            CHECKS['profile values']+=1
        if a%20==0:print('recomputed through',a,dict(CHECKS),flush=True)
    for n,hi,u,v,mode,top,l,r,p,R in rows:
        if u:
            for size in range(u,v+1):
                reserve=values[p][size,0]
                if size>=130:
                    num=193*n-1402-2*size*(n-size+36)+612
                    reserve=min(2*reserve,max(0,num//9)*max(0,60*size-460-p))
                    require(reserve<=200*R)
                else: require(reserve<=100*R)
        s=u or 1
        cnum=(u-9) if u else 1
        f=u*(u-9) if u else 1
        lo=s*(l-9000*bool(u))
        up=s*(r-9000*bool(u))
        K=9*cnum*(250000*(n*n-45*n+266-R)-1250*p*(19*n-142))
        e=9000000*f*(n-u)
        for (a,g),w in values[p].items():
            if not w or a>top: continue
            x=s*(1000*a-9000*bool(u))
            D=s*w*2500*(a-9)
            require(x>up and 9*cnum*(500000*n-11250000-23750*p)*(x-up)**2>=9000000*f*D)
            def part(t,h):
                return K*(x-t)*(x-h)-D*(e-t*h)
            depth=positive(part(lo,lo),part(lo,up),part(up,up))
            CHECKS['Bernstein comparisons']+=1
            CHECKS['max depth']=max(depth,CHECKS['max depth'])
    print('independent verification OK',dict(CHECKS))


if __name__=='__main__':
    audit()
