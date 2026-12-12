"""Exact interval certificate for the whole-triple descent. Standard library only."""
from fractions import Fraction as Q
from math import comb

# (reference lower n, last n, list of (100 t0, 100 t1, 20 price)).
# At t <= 43 in the first block, see the two special rows in windows().
TABLE = [
    (385, 400, [
        (4300, 4648, 442),
        (4648, 4804, 464),
        (4804, 4908, 475),
        (4908, 5018, 484),
        (5018, 5145, 494),
        (5145, 5238, 506),
        (5238, 5308, 515),
        (5308, 5370, 523),
        (5370, 5422, 529),
        (5422, 5444, 532),
        (5444, 5461, 534),
        (5461, 5478, 536),
        (5478, 5488, 537),
        (5488, 5497, 538),
        (5497, 5507, 539),
        (5507, 5529, 541),
        (5529, 5550, 543),
        (5550, 5584, 546),
        (5584, 5680, 551),
        (5680, 5817, 564),
        (5817, 5974, 584),
        (5974, 6000, 595),
    ]),
    (401, 424, [
        (0, 4707, 444),
        (4707, 5203, 496),
        (5203, 5544, 535),
        (5544, 5878, 570),
        (5878, 6184, 609),
        (6184, 6200, 628),
    ]),
    (425, 468, [
        (0, 5277, 501),
        (5277, 5954, 578),
        (5954, 6500, 647),
    ]),
    (469, 485, [(0, 6213, 607), (6213, 6700, 732)]),
    (486, 573, [(0, 6544, 648), (6544, 7200, 791)]),
]


def verify(ok,*details):
    if not ok:
        raise ArithmeticError(details)


def cap():
    n = 384
    j = 106*n-784
    verify(176*(n+20-176)>j and comb(35,2)>573-4)
    verify(n-1-2*(174-10)>=30 and n-1-(174-10)>=177)
    for lo,hi,inside,loss in ((149,175,30,0),(126,148,30,0),(126,148,60,510)):
        z = min((a+2)*(n-a)+a*inside-j-loss for a in (lo,hi))
        print('cap',lo,hi,inside,loss,z)
        verify(z>0 if inside==60 or lo==149 else z+87*36>0)
    verify(384-148>147+39 and 384-148-58-14>9*4*4)
    verify(max((1+8*m)*(50-10*m) for m in (2,3,4))==510)
    verify(min((a+2)*(n-a)+(a-9)*98+9*30-j for a in (109,125))==675)
    print('two largest curves, margin 675')


def deduction():
    for n,p,z in [(424,22,308),(468,25,340),(485,28,345),(573,31,384)]:
        verify(max(min(m*(116-p),n-4-(6+p)*m) for m in range(1,100))<=z)
        y = 1260 + Q(369,10)*(p-22)
        x = 261+8*(p-22)
        verify(4*z<=y and z<=2*x)
        for l in range(16,35):
            b = comb(l,2)
            verify(z*l+max(0,2*l-8-p)*(10*n-76-8*b)<=x*b)
        print('reducible',n,p,z,'allowances',y,x)


def residual(a,p):
    k = Q(293*a-3350,500)
    if k<=p:
        return Q(0)
    cap = a*a-3*a+6-66
    raw = cap*(k-p)/(k+6)
    if not 55<=a<=74:
        return raw
    l = Q(117 if a<=65 else 120,100)*a
    m2 = (cap-3*l)/(k+3)
    verify(m2>=l)
    return max((k-p)*l,(k-3-p)*m2+3*l)


def windows():
    yield (385,400,0,4300,440,108,0)
    yield (385,400,0,4300,440,125,2500)
    last = 384
    for n,hi,rows in TABLE:
        verify(n==last+1)
        pos = 4300 if n==385 else 0
        for lo,up,d in rows:
            minprice = 440 if hi<=424 else 500 if hi<=468 else 560 if hi<=485 else 620
            verify(pos==lo<up and minprice<=d<=1640)
            yield (n,hi,lo,up,d,125,0)
            pos = up
        verify(pos**2 >= 90000*hi)
        last = hi
    verify(last==573)


def demand(n,p,delta=0):
    return n*n-Q(961,10)*n+Q(3342,5)+Q(951,10)*delta-p*(Q(199,20)*(n-delta)-Q(379,5))


def cover():
    count = 0
    worst = None
    for n,hi,l,r,d,top,bonus in windows():
        p = Q(d,20)
        lo,up = Q(l,100),Q(r,100)
        if n==385:
            verify(demand(384,p,2)>demand(385,p))
        H = demand(n,p)-bonus
        Hp = 2*n-Q(961,10)-Q(199,20)*p
        verify(H>0 and Hp>0)
        for a in range(49,top+1):
            E = residual(a,p)-(bonus if a>95 else 0)
            if E<=0:
                continue
            D = E*(a-9)
            verify(up<a and Hp*(a-up)**2>=D,n,a,p,lo,up,'slope')
            t = max(lo,min(up,H*a/(H+D/9)))
            z = H*(a-t)**2-D*(n-t*t/9)
            verify(z>0,n,a,p,lo,up,'quadratic',z)
            row = (z,n,p,a,lo,up,t)
            worst = min(worst,row) if worst else row
            count += 1
    print('windows',len(list(windows())),'positive residual comparisons',count)
    print('minimum polynomial, n,p,a,lo,hi,t',*worst)


if __name__ == '__main__':
    cap()
    deduction()
    cover()
    print('384..573 exact comparisons OK')
