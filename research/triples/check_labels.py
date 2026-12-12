"""Exact allocations on integer labels. No search over configurations or orders.

SciPy only proposes integer allocations. The checker recomputes every load
from the proposed shares in Python integers. Run with python -B check_labels.py.
"""
from collections import Counter
from functools import cache
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np
from scipy.sparse import csr_array
from scipy.sparse.csgraph import maximum_flow

S = 500
A = 140


def require(test, *info):
    if not test:
        raise ArithmeticError(info)


def rate(b):
    return max(18*S, 293*b-3350)


def slope(a):
    return 585*a if a <= 65 else 600*a


def arc(b, sig):
    for x in range(4, b-7):
        for y in range(4, b-3-x):
            z = b-x-y
            if (x-z-sig) % 3 == 0:
                yield 2*((x>4)+(y>4)+(z>4)), x-z, y-x, z-y


def split_orbit(n, length, parity):
    for i in range(1, length-1):
        for d in range(4, n-3):
            if (i+d-parity) % 2 == 0:
                yield 2*(5 <= d <= n-5)+4*(2 <= i <= length-3), i, i+d, i+n-d


def one_run(t):
    for i in range(1, t-5):
        for j in range(i+4, t-1):
            yield 2*((j-i > 4)+(j < t-2)+(i > 1)), i+j, i, j


def two_runs(x, y):
    for i in range(1, x-1):
        for j in range(1, y-1):
            yield 2*(1+(1 < i < x-2)+(1 < j < y-2)), i+j, i, j


def allocate(rows, price, allowance, info):
    # Each row can distribute its demand to its three entries. A remainder
    # (not distributed) may only be used once for the whole class.
    entries = {}
    edges = []
    for w, *labels in rows:
        if w:
            edges.append((w*S, [entries.setdefault((j, d), len(entries))
                                for j,d in enumerate(labels)]))
    if not edges:
        return allowance
    src, sink, offset = 0, 1, 2+len(edges)
    n = offset+len(entries)
    il, ir, cap = [], [], []
    for i,(w,labs) in enumerate(edges,2):
        il.extend([src,i,i,i])
        ir.extend([i]+[offset+j for j in labs])
        cap.extend([w]*4)
    il.extend(range(offset,n))
    ir.extend([sink]*len(entries))
    cap.extend([price]*len(entries))
    g = csr_array((np.asarray(cap,dtype=np.int32),
                   (np.asarray(il,dtype=np.int32),np.asarray(ir,dtype=np.int32))),shape=(n,n))
    flow = maximum_flow(g,src,sink).flow.tocsr()
    # Extract three proposed shares per row. Do not trust the optimum,
    # totals, source/sink or integrality of any claimed objective.
    load = [0]*len(entries)
    left = allowance
    idx = flow.indices.tolist()
    val = flow.data.tolist()
    ptr = flow.indptr.tolist()
    for i,(w,labs) in enumerate(edges,2):
        proposed = {idx[t]-offset:val[t] for t in range(ptr[i],ptr[i+1])}
        for j in labs:
            z = proposed.get(j,0)
            require(type(z) is int and 0 <= z <= w, info)
            load[j] += z
            w -= z
        left -= w
    require(max(load) <= price and left >= 0, info, price, allowance, left)
    return left


def allocations():
    count = Counter()
    smallest = (10**9,)
    def check(b, gen, *args):
        nonlocal smallest
        rows = list(gen(*args))
        info = (gen.__name__, b, *args)
        allocate(rows, rate(b), 0, info)
        count[gen.__name__] += 1
        if 44 <= b <= 54:
            a = max(49,b)
            if rate(b) > rate(a)-1250:
                d = allocate(rows, rate(a)-1250, 1425*a, info)
                smallest = min(smallest,(d,info))
                count['additional low'] += 1
        if 50 <= b <= 74:
            a = max(55,b)
            if rate(b) > rate(a)-3*S:
                d = allocate(rows, rate(a)-3*S, 3*slope(a), info)
                smallest = min(smallest,(d,info))
                count['additional'] += 1
    require(rate(49) <= rate(55)-3*S and rate(43) <= rate(49)-1250)
    for b in range(13,A+1):
        for s in range(3):
            check(b,arc,b,s)
        for length in range(6,(b+1)//2):
            n = b-length
            if n >= 12:
                for s in range(2):
                    check(b,split_orbit,n,length,s)
    for t in range(12,(A+1)//2):
        check(2*t+1,one_run,t)
    for x in range(6,A//3+1):
        for y in range(x,(A-x)//2+1):
            check(x+2*y,two_runs,x,y)
    print('checked allocations',dict(count),'minimum extra slack /500',smallest,flush=True)


@cache
def cycles(n):
    # Map the minimum number of occurrences to an upper bound in whole units.
    result = Counter()
    for s in range(1,n+1):
        for w in range(s+1):
            z = s*s-((s-w)**2+1)//2-w-w*max(0,6-(n-s))
            for r in range(1,n+1):
                d = min(z,r*(n-9) if n%2 else min(r*(n-8),r*(n-10)+n))
                e = min(z,r*(n-7) if n%2 else min(r*(n-6),r*(n-8)+n))
                m = r+s+w
                result[m] = max(result[m],d+2*e)
    return result


def repeat():
    full = Counter()
    slacks = []
    for a in range(24,A+1):
        if a%2 == 0:
            full |= cycles(a//2)
        k = rate(a)
        require(all(y*S <= j*k for j,y in full.items()),a)
        if not 49 <= a <= 74:
            continue
        p = k-(1250 if a<55 else 3*S)
        limit = 1425*a if a<55 else 3*slope(a)
        require(all(y*S-p*j <= limit for j,y in full.items()),a)
        # Only classes of positive excess can help. Discard all others.
        cap = S*(a*a-3*a+6)
        vals = []
        best = 0
        for j in range(1,2*a+1):
            best = max(best,full[j])
            w = min(k*j, max(best*S,(j*j+3)*S//2))
            if w > p*j:
                vals.append((j,w))
        require((p+6*S)*2*a > cap and 3*vals[0][0]*(p+6*S) > cap,a)
        maximum = max(min(cap-6*S*(i+j),x+y)-p*(i+j)
                      for i,x in vals for j,y in vals)
        require(maximum <= limit,a,maximum,limit)
        slacks.append((limit-maximum,a))
    print('complete pairs and multiple classes OK, minimum slack /500',min(slacks),flush=True)


if __name__ == '__main__':
    repeat()
    allocations()
    print('All individual demands and all load caps verified.')
