"""Classwise bounds, with independent integer checks on every allocation.

Uses the allocation checker of check_labels.py. No incidence configurations
or orders are generated. Only sizes, integer labels and affine prices occur.
"""
from pathlib import Path
import csv
import check_labels as L
from functools import cache
from collections import Counter

S=L.S
A=132
SPECIAL=range(55,60)
RECORDS=Path(__file__).with_name('curves318.csv')
COUNTS=Counter()
require=L.require

@cache
def cuts(a):
    k=L.rate(a)
    ks={k,max(9000,293*a-3635),max(9000,293*a-3700)}
    for p in [9000,9500,9800,10000,10250,10500,10750,11000,11250,11500,11750,12000,12125,12250,12375,12500,12625,12750,12875,13000,13250,13500,13750,14000,14250,14500,15000,16000]:
        if p<k and a<=80:ks.add(p)
    for p in [9000,10500,12000,13500,15000,17000,20000,24000,28000,32000]:
        if p<k and a>80:ks.add(p)
    return sorted(ks)


def incomplete(a,sigma):
    # Cut a circular class at a gap, now retaining the literal sum.
    for i in range(1,a-1):
        for j in range(i+4,a-1):
            k=sigma-i-j
            if j+4<=k<=a-2 and a+i-k>=4:
                w=2*((k-j>4 and k<a-2)+(j-i>4 and i>1)
                     +(a+i-k>4 and i>1 and k<a-2))
                yield min(2,w) if min(j-i,k-j,a+i-k)==4 else w,i,j,k


def other(b,special):
    for t in range(6,(b+1)//2):
        n=b-t
        if n>=12:
            for i in range(2):
                yield 'split',list(L.split_orbit(n,t,i))
    if b%2 and b>=25:
        yield 'same',list(L.one_run(b//2))
    for y in range((b-4+2)//3,(b-4-6)//2+1):
        x=b-4-2*y
        if x>=6 and x<=y:
            yield 'separate',list(L.two_runs(x,y))
    if special:
        for sigma in range(15,3*b-5):
            yield 'gap',list(incomplete(b,sigma))


def cost(kind,rows,p):
    COUNTS[kind]+=1
    budget=sum(w*S for w,*_ in rows)
    return budget-L.allocate(rows,p,budget,(kind,p))


def model(b,ordinary,regular,lines,limit):
    # Show a proposed upper bound at every j. If the other models require
    # more, take their verified upper envelope explicitly.
    caps=list(ordinary)
    for name,rows in other(b,regular):
        COUNTS['models']+=1
        total=sum(w for w,*_ in rows)
        if total<=18:continue
        base=min(L.rate(b),L.rate(b-1)) if regular else L.rate(b)
        # Previously checked slope L.rate(b) is available for these four
        # models. For a smaller slope or the gap model verify it anew.
        surplus=cost(name,rows,base) if regular else 0
        bound=[min(total,(j*j+3)//2,(base*j+surplus)//S) for j in range(limit+1)]
        todo=set(p for p,_ in lines)
        while todo:
            bad=[j for j in range(1,limit+1) if bound[j]>caps[j] and bound[j]>18*j]
            if not bad:break
            # Use the most relevant supporting line first.
            j=bad[len(bad)//2]
            _,p=min((e+p*j,p) for p,e in lines if p in todo)
            e=cost(name,rows,p)
            todo.remove(p)
            bound=[min(x,(p*j+e)//S) for j,x in enumerate(bound)]
        for j,x in enumerate(bound):
            if x>caps[j] and x>18*j:
                caps[j]=x
    return caps


def arc_four(a,sig):
    for w,i,j,k in L.arc(a,sig):
        yield 2 if w==4 else w,i,j,k


# At a complete double cycle the graph on single Q users has two colours.
# Distance at least four always holds, and distance four now costs at most
# two. In each colour deduct the forced boundary of its set on a cycle.
@cache
def cycles(n):
    result = Counter()
    require(n>=12)
    def ext(u,k):
        v=min(u,n-u)
        return (2*k+1-v)*v if v<k else k*(k+1)
    for s in range(1,n+1):
        for w in range(s+1):
            t=s-w
            def z(k):
                return max([s*s-u*u-(t-u)**2-(2*k+1)*w+min((n-s)*s,2*k*(n-s))-ext(u,k)-ext(t-u,k) for u in range(0,t//2+1)])
            def z1(k):
                return s*s-(t*t+1)//2-w-w*max(0,2*k-(n-s))-max(0,ext(w,k)-w*(n-s))
            c=min(z(3),z1(3))
            f=min(z(4),z1(4))
            for r in range(1,n+1):
                a=r*(n-9) if n%2 else min(r*(n-8),r*(n-10)+n)
                b=r*(n-7) if n%2 else min(r*(n-6),r*(n-8)+n)
                d=min(f,a)
                e=min(c,b)+d
                m=r+s+w
                result[m]=max(result[m],d+e)
    return result

def families(special=SPECIAL):
    limit=(A*A-3*A+6)//24
    prior=[0]*(limit+1)
    full=Counter()
    for b in range(24,43,2):
        full |= cycles(b//2)
    oldlines=[]
    for a in range(43,A+1):
        if a%2==0: full |= cycles(a//2)
        arc=[list(arc_four(a,i)) for i in range(3)]
        lines=[(p,max(cost('circle',r,p) for r in arc)) for p in cuts(a)]
        require(lines[-1]==(L.rate(a),0),a)
        circular=[min(min((e+p*j)//S for p,e in lines),(j*j+3)//2)
                  for j in range(limit+1)]
        regular=a in special
        initial=[max(x,y) for x,y in zip(prior,circular)]
        other_caps=model(a,prior if regular else initial,regular,
                         oldlines if regular else lines,limit)
        merged=[max(x,y) for x,y in zip(initial,other_caps)]
        if any(t>u and t>18*j for j,(t,u) in enumerate(zip(other_caps,prior if regular else initial))):
            print('extra envelope',a,max(t-u for t,u in zip(other_caps,prior if regular else initial)),flush=True)
        if regular:
            yield a,0,other_caps,full
        yield a,int(regular),merged,full
        prior=merged
        oldlines=lines
        if a%10==0: print('completed size',a,dict(COUNTS),flush=True)


def combine(a,bound,cycles):
    # Only retain classes with M>18j, so m<(a(a-3)+6)/24.
    aa=a*a-3*a+6
    cap=min(aa-54,aa*(a-3)//(a-1))
    last=cap//24
    best=[0]*(last+1)
    active=[]
    top=0
    for j in range(1,last+1):
        top=max(top,cycles[j])
        y=2*(max(top,bound[j])//2)
        if y>18*j: active.append((j,y))
        best[j]=max([best[j-1]]+[v+best[j-i] for i,v in active])
    return [2*(min(w,cap-6*m)//2) for m,w in enumerate(best)]


def prune(V):
    # Keep the upper convex hull, then verify every omitted line is below
    # a chord of two kept lines. Only nonnegative prices at least 18 matter.
    out=[]
    for j,v in enumerate(V):
        if j and v<=18*j: continue
        while len(out)>=2:
            (i,x),(l,y)=out[-2:]
            if (y-x)*(j-i)>(v-x)*(l-i):break
            out.pop()
        out.append((j,v))
    for (i,x),(j,y) in zip(out,out[1:]):
        for m in range(i+1,j):
            require((V[m]-x)*(j-i)<=(y-x)*(m-i),m)
    for m in range(out[-1][0]+1,len(V)):
        require(V[m]<=18*m)
    return out


def main():
    data=[]
    for a,cyc,bound,full in families():
        v=combine(a,bound,full)
        for m,w in prune(v):
            data.append((a,cyc,m,w))
    with RECORDS.open('w',newline='',encoding='ascii') as f:
        z=csv.writer(f,lineterminator='\n')
        z.writerow(['size','closed','occurrences','directions'])
        z.writerows(data)
    print('checked',dict(COUNTS),'hull records',len(data))
    print('class profiles OK')


if __name__=='__main__':
    main()
