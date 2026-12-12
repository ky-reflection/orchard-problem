"""Separate allocation checker and uncompressed comparison for the long route."""
from audit_282 import CHECKS, combine, data, lean_profile, positive, profiles, require, table
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow


def cost(rows,p):
    """Split supplies from (colour, entry) to rows and audit all positive flows.

    Reverse the orientation used by the first implementation. A proposed flow
    with any out-of-model transfer, overflow or unbalanced node is rejected.
    """
    CHECKS['allocations']+=1
    m=len(rows)
    if not m:return 0
    require(all(w==6 for w,*_ in rows))
    names=sorted({(c,k) for row in rows for c,k in enumerate(row[1:])})
    ids={name:i+1 for i,name in enumerate(names)}
    raw=len(names)
    sink=1+raw+m
    arcs={(0,i):p for i in range(1,raw+1)}
    for i,row in enumerate(rows,1+raw):
        arcs[i,sink]=3000
        for c,k in enumerate(row[1:]):
            arcs[ids[c,k],i]=3000
    u,v=zip(*arcs)
    g=csr_matrix((list(arcs.values()),(u,v)),shape=(sink+1,sink+1),dtype=np.int64)
    sol=maximum_flow(g,0,sink).flow.tocoo()
    net=[0]*(sink+1)
    for x,y,f in zip(sol.row.tolist(),sol.col.tolist(),sol.data.tolist()):
        require(type(f) is int)
        if f<=0:continue
        require(f<=arcs.get((x,y),0),x,y,f)
        net[x]-=f
        net[y]+=f
    require(net[0]==-net[-1] and not any(net[1:-1]) and 0<=net[-1]<=3000*m)
    return 3000*m-net[-1]


def audit():
    from check_318 import read_csv
    rows=table('orchard_range.lean')
    require(rows==data('bands_all.csv')==read_csv('bands_all.csv'))
    d=lean_profile("orchard_range.lean")
    require(d==data('curves282.csv'))
    print('Lean tables match',len(rows),'bands and',len(d),'profile records',flush=True)
    P=sorted(set(r[8] for r in rows))
    values=defaultdict(dict)
    for a,g,model in profiles(cost):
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
        require(K>0 and 500000*n-11250000-23750*p>0)
        comparisons=0
        for (a,g),w in values[p].items():
            if not w or a>top: continue
            x=s*(1000*a-9000*bool(u))
            D=s*w*2500*(a-9)
            require(x>up and 9*cnum*(500000*n-11250000-23750*p)*(x-up)**2>=9000000*f*D)
            def part(t,h):
                return K*(x-t)*(x-h)-D*(e-t*h)
            # Compare at three points with the original expression including
            # the largest-curve subtraction. A quadratic is determined there.
            for t in (l,r,Q(l+r,2)):
                z=s*(t-9000*bool(u))
                height=Q(t,1000)
                free=n-height*height/9
                if u:free-=(u-height)**2/(u-9)
                price=Q(p,100)
                target=n*(n-1)-(n-4)*(44+Q(19,2)*price)+90+33*price-R
                raw=target*(a-height)**2-(a-9)*Q(w,100)*free
                require(part(z,z)==2250000000000*cnum*s*s*raw,n,u,a,p,t)
            comparisons+=1
            depth=positive(part(lo,lo),part(lo,up),part(up,up))
            CHECKS['Bernstein comparisons']+=1
            CHECKS['max depth']=max(depth,CHECKS['max depth'])
        if not comparisons:
            require(max(w for (a,_),w in values[p].items() if a<=top)==0)
            print('demand strictly positive, every allowed excess zero',n,hi,u,v,p,K,flush=True)
    print('independent verification OK',dict(CHECKS))


if __name__=='__main__':
    audit()
