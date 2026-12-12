"""Pointwise check for every finite n, in the original, unshifted coordinates.

This file imports no project code. It works over rational numbers and checks
the complete scalar interval by comparing the ends and the exact vertex.
Infinite n are handled by the separate tail theorem in orchard_all.lean.
"""
from fractions import Fraction as F
from functools import cache
from collections import Counter,defaultdict
from pathlib import Path
import csv

ROOT=Path(__file__).resolve().parent


def verify(test,*msg):
    if not test:
        raise ArithmeticError(msg)


def records(file):
    with (ROOT/file).open(encoding='ascii') as stream:
        for row in list(csv.reader(stream))[1:]:yield tuple(map(int,row))


hulls=defaultdict(list)
for a,g,m,w in records('curves282.csv'):
    verify(g==0 and m>=0 and w%6==0 and w>=0)
    hulls[a].append((m,w))
rows=list(records('bands_all.csv'))
verify(sorted(hulls)==list(range(42,166)))
verify(all(pts[0]==(0,0) for pts in hulls.values()))


@cache
def value(a,P):
    return max(F(100*w-P*m,100) for m,w in hulls[a])


def zone(n):
    if n<294:return (283,293,98,165,18)
    if n<306:return (294,305,110,145,18)
    if n<334:return (306,333,106,135,20)
    if n<384:return (334,383,114,129,23)
    if n<481:return (384,480,129,129,26)
    if n<701:return (481,700,129,129,34)
    return (701,1399,129,129,50)


def area(n,u,t):
    y=F(n)-t*t/9
    if u:y-=(u-t)**2/(u-9)
    return y


def lower(n,p,delta):
    H=2+p/2
    R=F(11*H-7,4)
    alpha=19*H+6
    return n*(n-1)-(n-4-delta)*alpha+24*R


def all_sizes():
    seen=set()
    count=Counter()
    smallest=(10**12,)
    output=[]
    for n in range(282,1400):
        N=max(283,n)
        delta=2 if n%3==0 else 0
        ref,high,small,cap,pmin=zone(n)
        ends={}
        duels=0
        sums=0
        gaps=[]
        demands=[]
        eligible=0
        relevant=[row for row in rows if row[0]<=N<=row[1]]
        for row in relevant:
            first,last,u,v,mode,top,l,r,P,R=row
            seen.add(row)
            p=F(P,100)
            lo,hi=F(l,1000),F(r,1000)
            verify(first==ref and last==high and pmin<=p<=(30 if n<=383 else 70))
            verify(0<=lo<hi and R>=0 and 0<=top<=165)
            if u:
                verify(small<u<=v<=cap and u*u>9*N and mode==0)
                possible=range(u,v+1)
            else:
                verify(mode==1 and v==0 and top==small and R==0)
                possible=range(0,small+1)
            for largest in possible:
                verify(ends.get(largest,(0,0))[0]==lo,'join',n,largest)
                ends[largest]=(hi,u)
                if not u:continue
                if largest>top:
                    # Test the first forbidden second size at the actual n.
                    verify(2*(largest*(n-largest)+(largest-9)*(top+1)+162)>
                           193*(n-delta)-1402,'second',n,largest,top)
                if value(largest,P)>R:
                    verify(largest>=130,'reserve',n,largest,R)
                    twice=193*(n-delta)-1402-2*largest*(n-largest+36)+612
                    pairs=max(0,twice//9)
                    verify(pairs*max(0,60*largest-460-P)<=200*R,'mean',n,largest,P,R)
            G=lower(N,p,0)-R
            verify(0<G<=lower(n,p,delta)-R,'demand',n,row,G)
            demands.append(G)
            eligible+=1
            contributions=0
            for a in range(42,top+1):
                z=value(a,P)*(a-9)
                if z==0:continue
                verify(z>0 and hi<a,'active',n,row,a)
                def q(t):return G*(a-t)**2-z*area(N,u,t)
                # Find the stationary point from three exact evaluations.
                v0,v1,v2=q(F(0)),q(F(1)),q(F(-1))
                curvature=v1+v2-2*v0
                verify(curvature>0)
                pivot=(v2-v1)/(2*curvature)
                tests=[q(lo),q(hi)]
                if lo<pivot<hi:tests.append(q(pivot))
                slack=min(tests)
                verify(slack>0,'quadratic',n,row,a,slack)
                gaps.append(slack)
                duels+=1
                contributions+=1
            if not contributions:
                verify(all(value(a,P)==0 for a in range(42,top+1)))
                sums+=1
        verify(sorted(ends)==list(range(cap+1)),'missing curve size',n)
        for A,(right,u) in ends.items():
            verify(right>=(9 if u else 0) and area(N,u,right)<=0,'terminal',n,A)
        if gaps:smallest=min(smallest,(min(gaps),n))
        count['integers']+=1
        count['size cases']+=len(ends)
        count['rows']+=eligible
        count['all zero']+=sums
        count['positive comparisons']+=duels
        output.append([n,N,ref,high,cap,len(ends),eligible,sums,duels,
                       str(min(demands)),str(min(gaps)) if gaps else '', 'PASS'])
    verify(seen==set(rows) and len(seen)==len(rows)==76)
    with (ROOT/'every-n.csv').open('w',encoding='ascii',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow('n,N,first,last,cap,largest_size_cases,rows,zero_rows,comparisons,min_demand,min_positive_slack,result'.split(','))
        writer.writerows(output)
    print('282 through 1399 pointwise checks',dict(count))
    print('least quadratic slack and n',*smallest)
    print('minimum demand and n',*min((F(row[-3]),row[0]) for row in output))


if __name__=='__main__':
    all_sizes()
