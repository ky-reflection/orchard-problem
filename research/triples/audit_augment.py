"""Independent finite check of the augmented coset proof for 258..266.

The proof in Lean can use only the worst s and the two end values of r.
Here we solve the price by rational arithmetic and try each admissible
integer s,r directly. No search for geometric configurations is used.
"""
from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise ValueError('verification requires assertions')


def check(n, k, count, minima):
    m = n-k
    extra = 2 if n % 3 == 0 else 0
    if m >= 204 and Q(k+4,m-4) <= Q(15,64):
        count['uniform'] += 1
        return
    price = 86*(n-extra)-626 if n<264 else 87*(n-extra)-630
    if n<=260:
        J9=Q(191*(n-extra),2)-697
        # ceil((8 J9 + 2(n-4-delta))/9). Rounding down would be unsafe.
        price=-((-8*J9-2*(n-4-extra))//9)
        assert price==(766*(n-extra)-5576)//9
    if m > 220:
        rate = Q(2*m,3)
    elif m > 165:
        rate = Q(3*m-33,5)
    else:
        rate = Q(3*m-23,5)
    assert Q(24,rate+8) <= Q(4,5)
    lower = max(0, k*m-k*(k-1))
    cost = lambda x: Q(8*m*k,9)+x+Q(8,rate+8)*(m*(m-1)-x)
    if cost(lower) > price:
        count['price'] += 1
        minima['price'] = min(minima['price'],(cost(lower)-price,n,k))
        return
    # Maximize the number of missing pairs by binary search. Record the
    # internal nontriple allowance separately from the overall slack.
    count['remaining'] += 1
    all_bad = 2*(n-4-extra)
    low, high = lower, k*m+all_bad+1
    while high-low > 1:
        z = (low+high)//2
        if cost(z) <= price:
            low = z
        else:
            high = z
    d = m+low
    g = min(low-lower,all_bad)
    M = (132 if n<=260 else 133)-k
    assert 2*M < m-8 and m >= 196 and 45 <= k <= 64
    for x in range(m+1):
        one = x*(m-x)
        two = one-(2*k+2)*(m-x)
        count['translations'] += 1
        if M < x < m-8:
            result = max(one-d,two-g)
            assert result > 0,(n,k,x,d,g)
            minima['gap'] = min(minima['gap'], (result,n,k,x))
    per = m-8-d//m-k-1
    assert per > 0 and g//per <= 5
    assert d < (m-5)*(m-10)
    for s in range(6):
        u = m-s
        ell = k+s
        for r in range(u*M//(u-M)+1):
            count['outliers and holes'] += 1
            # Independent elimination. T(B) may lose D_B. Triple lines
            # involving the outsiders pay through t_2 and t_4 of the
            # augmented set. Drop the nonpositive -(3z-f)/2.
            six = u*u-r*(u-r)+Q(3,2)*((u+r)*(1+ell)+ell*(ell-1)-3)
            diff = 2*(n*(n-3)+2-six)
            assert diff > 0,(n,k,s,r,diff)
            minima['reinsertion'] = min(minima['reinsertion'],(diff,n,k,s,r))
            assert r <= (m-5)*M//(m-5-M)
    R = (m-5)*M//(m-5-M)
    base = m*k-k*k-9*m-3*k+13
    assert n-4*k+6-10 >= 0
    end = min(base, base+R*(2*m-3*k-28-2*R))
    assert end > 0
    minima['endpoint'] = min(minima['endpoint'],(end,n,k,R))


if __name__ == '__main__':
    minima = {key:(10**30,) for key in ('price','gap','reinsertion','endpoint')}
    counts = Counter()
    for n in range(258,267):
        for k in range(4,n-160):
            check(n,k,counts,minima)
    print('PASS',dict(counts))
    for key, result in minima.items():
        print('least',key,*result)
