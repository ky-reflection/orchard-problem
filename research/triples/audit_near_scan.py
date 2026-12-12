"""Direct integer check of the near-cubic lemma, without project imports.

For the extra trial n=267..269 the price up to m=220 is checked separately.
All variables here are cardinalities. No curves or point sets are sampled.
"""
from collections import Counter


def require(test, *values):
    if not test:
        raise ArithmeticError(values)


def verify(lo, hi):
    stats = Counter()
    best = {}

    def margin(key, value, *place):
        require(value > 0, key, value, place)
        best[key] = min(best.get(key, (value+1,)), (value,)+place)

    for n in range(lo, hi+1):
        price = 87*n-630-(174 if n % 3 == 0 else 0)
        e = 2*n-8-(4 if n % 3 == 0 else 0)
        for k in range(4, n-160 if n < 282 else 103):
            m = n-k
            if m >= 204 and 15*(m-4) >= 64*(k+4):
                stats['uniform'] += 1
                continue
            w = 10*m+120
            if m <= 165 or (n < 270 and m <= 220):
                w = 9*m+51
            require(m >= 161 and w >= 450)
            # Derive the greatest integral S allowed by the unfloored inequality.
            floor = max(k*(m-k+1), 0)

            def left(s):
                return (8*m*k+9*s)*w + 1080*(m*(m-1)-s)

            if left(floor) > 9*price*w:
                stats['payment'] += 1
                margin('payment', left(floor)-9*price*w, n, k)
                continue
            top = m*k+e+1
            while floor+1 < top:
                mid = (floor+top)//2
                if left(mid) > 9*price*w:
                    top = mid
                else:
                    floor = mid
            d = m+floor
            stats['coset'] += 1
            require(m >= 200)
            margin('outliers', 7*(m-8-k-d//m)-e, n, k)
            margin('closure', (m-6)*(m-12)-d, n, k)
            for x in range(m+1):
                stats['parameters'] += 1
                z = x*(m-x)
                if 3*m < 8*x < 5*m:
                    margin('middle', z-d, n, k, x)
                if 3*m < 8*x and x < m-7:
                    margin('translation', max(z-d, z-(2*k+2)*(m-x)-e), n, k, x)
                if 8*x <= 3*m and z <= d:
                    margin('profit', 2*(m*k-k*k-3*m+1)+z-6*k*x, n, k, x)
            # Independently use the actual two parameters s and r.
            for s in range(e//(m-8-k-d//m)+1):
                u = m-s
                for r in range(1+3*m*u//(8*u-3*m)):
                    if r*(u-r)+2*s*(u-s) > d:
                        continue
                    stats['admissible pairs'] += 1
                    ell = k+s
                    slack = 2*u*ell-2*ell**2-6*u+2+r*(u-r)-6*k*r
                    x = r+2*s
                    require(8*x <= 3*m and x*(m-x) <= d)
                    gain = 2*m*k-2*k*k-6*m+2+x*(m-x)-6*k*x
                    require(slack == gain+s*(6*k+6+3*r))
                    margin('reinsertion', slack, n, k, s, r)
    print('near', lo, hi, dict(stats))
    print('least positive differences', best)


if __name__ == '__main__':
    verify(270, 281)
    verify(282, 558)
    verify(267, 269)
