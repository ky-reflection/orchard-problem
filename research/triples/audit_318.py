"""Second pass for 318. Check the full profiles before compression.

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
from check_four import cuts
from check_labels import allocate, require

ROOT=Path(__file__).resolve().parent
S=500
J=720
CHECKS=Counter()


def data(f):
    with (ROOT/f).open(encoding='ascii') as h:
        return [tuple(map(int,row)) for row in list(csv.reader(h))[1:]]


def lean_profile():
    src=(ROOT/'orchard_318.lean').read_text(encoding='utf-8')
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
            sets[(x-z)%3].append((6 if min(x,y,z)>4 else 2,x-z,y-x,z-y))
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


def gap(n):
    rows=defaultdict(list)
    for k in range(n-2,0,-1):
        for j in range(k-4,0,-1):
            for i in range(j-4,0,-1):
                if n-k+i<4: continue
                w=0
                if j-i>=5 and i>=2:w+=2
                if k-j>=5 and k<=n-3:w+=2
                if n-k+i>=5 and min(i,n-1-k)>=2:w+=2
                if 4 in (j-i,k-j,n+i-k): w=min(w,2)
                rows[i+j+k].append((w,i,j,k))
    yield from rows.values()


def test_cost(rows,p):
    CHECKS['allocations']+=1
    return 10**8-allocate(rows,p,10**8,('audit',p))


def profiles(least_grid=55):
    prior=[0]*(J+1)
    for a in range(43,133):
        lines=[(p,max(test_cost(rows,p) for rows in arc_cache)) for p,arc_cache in
               ((p,blocks) for blocks in (arc(a),) for p in cuts(a))]
        cur=[max(prior[m],min((m*m+3)//2,min((p*m+w)//S for p,w in lines)))
             for m in range(J+1)]
        is_grid=least_grid<=a<=59
        target=prior if is_grid else cur
        ps=cuts(a-1 if is_grid else a)
        for rows in [*split(a),*(gap(a) if is_grid else [])]:
            CHECKS['other models']+=1
            total=sum(z[0] for z in rows)
            # Verify all of the noncircular models directly at the highest
            # price and use lower prices only on still relevant lengths.
            need=[m for m in range(1,min(J,total//18)+1)
                  if min(total,(m*m+3)//2)>max(18*m,target[m])]
            for p in [ps[-1],ps[0],*ps[1:-1]]:
                if not need: break
                d=test_cost(rows,p)
                need=[m for m in need if (p*m+d)//S>max(18*m,target[m])]
            require(not need,a,need[:4])
        if is_grid: yield a,0,prior
        yield a,int(is_grid),cur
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
            z3,z4=upper(3),upper(4)
            for r in range(1,n+1):
                m=r+2*v-u
                def point(k,edges):
                    if n%2: return min(edges,r*(n-2*k-1))
                    good=min(r,n//2)
                    return min(edges,r*(n-2*k-2)+2*good)
                cap[m]=max(cap[m],2*point(4,z4)+point(3,z3))
    return cap


def combine(a,lim):
    aa=a*(a-3)+6
    cap=min(aa-54,(a-3)*aa//(a-1))
    h=cap//24
    require(h<=J)
    cycle=Counter()
    for n in range(12,a//2+1): cycle |= cycles(n)
    dp=[0]*(h+1)
    prev=0
    for l in range(1,h+1):
        prev=max(prev,cycle[l])
        unit=max(prev,lim[l])//2*2
        if unit<=18*l:continue
        for j in range(l,h+1):
            dp[j]=max(dp[j],dp[j-l]+unit)
    return [(j,min(cap-6*j,dp[j])//2*2) for j in range(h+1)]


def audit():
    from check_318 import read_csv
    rows=table('orchard_318.lean')
    require(rows==data('bands318.csv')==read_csv('bands318.csv'))
    d=lean_profile()
    require(d==data('curves318.csv'))
    print('Lean tables match',len(rows),'bands and',len(d),'profile records',flush=True)
    P=sorted(set(r[8] for r in rows))
    values=defaultdict(dict)
    for a,g,model in profiles():
        profile=combine(a,model)
        claimed=[(j,w) for t,c,j,w in d if (a,g)==(t,c)]
        for p in P:
            answer=max(100*w-p*m for m,w in profile)
            require(answer==max(100*w-p*m for m,w in claimed),a,g,p)
            values[p][a,g]=answer
            CHECKS['profile values']+=1
        if a%20==0:print('recomputed through',a,dict(CHECKS),flush=True)
    for n,hi,u,v,mode,top,l,r,p,R,gain in rows:
        s=u or 1
        cnum=(u-9) if u else 1
        f=u*(u-9) if u else 1
        lo=s*(l-9000*bool(u))
        up=s*(r-9000*bool(u))
        K=9*cnum*(250000*(n*n-82*n+558-R+gain)-1250*p*(19*n-142))
        e=9000000*f*(n-u)+7290000*(mode==1)
        for (a,g),w in values[p].items():
            if not w or a>top: continue
            use=g and mode==1
            off=(240 if a==55 else 900) if use else 0
            x=s*(1000*a+off-9000*bool(u))
            D=s*w*(2500*(a-9+int(use))-3201*int(use and a==55))
            require(x>up and 9*cnum*(500000*n-20500000-23750*p)*(x-up)**2>=9000000*f*D)
            def part(t,h):
                return K*(x-t)*(x-h)-D*(e-t*h)
            depth=positive(part(lo,lo),part(lo,up),part(up,up))
            CHECKS['Bernstein comparisons']+=1
            CHECKS['max depth']=max(depth,CHECKS['max depth'])
    print('independent verification OK',dict(CHECKS))


if __name__=='__main__':
    audit()
