"""Arithmetic hypotheses of the small-complement and component lemmas.

No configurations are generated. All variables in the loops are cardinalities.
"""
from collections import Counter
from math import comb

def require(test,*why):
    if not test:
        raise ArithmeticError(why)


def compare_near(n,k,sing,counts,mins):
    a=n-k
    K=k+sing
    m=n-K
    delta=2 if n%3==0 else 0
    J=193*(n-delta)//2-701
    if 31*K<=6*(n-32):
        counts['old coset']+=1
        return
    require(k>=2)
    base=a*(k+min(a-1,k+9))-k*(k-1)
    if base>J:
        counts['outside pairs']+=1
        return
    require(k<80 and a-1>=k+9,n,k)
    t=max(0,(a*(2*k+9)+sing*(a-10-k)-J+1)//2)
    E=2*(n-4-delta)-sing*(m-k)
    W=2*m+24
    require(W>54 and 54*10<=9*W)
    initial=m*(m-1-k-sing)-E
    extra=(2*a*k+sing*(a-1-k)-J)*W+27*initial
    t=max(t,(extra+2*W-55)//(2*W-54))
    if 2*t>k*(k-1):
        counts['directions and pairs']+=1
        return
    D=m*(k+1)+E-2*t
    require(m>2*K+2 and D>=0)
    def subset(r):return min(E,n-4-delta+r*(r-1)//2)
    gap=[l for l in range(m+1) if (m-l)*(l-2*k-2)>2*subset(m-l)]
    require(gap,n,k,sing)
    M=min(gap)-1
    L=m-max(gap)-1
    require(len(gap)==m-M-L-1 and M<m-L<=m)
    lo=m-L-M
    if lo<=M:
        s0=M*(m-M)+lo*(m-lo)-2*(D+L*(k+1)+subset(L))
        require(s0>0,'closure',n,k,sing,M,L,s0)
        mins['closure']=min(mins['closure'],(s0,n,k,sing))
        counts['overlap needed']+=1
    d=D//m
    h=m-L-d-k-1
    require(h>0)
    smax=E//h
    require(m>2*smax and (m-smax)*(m-2*smax)>D,n,k,sing)
    # Loss in the coset is bounded by loss on the full set.
    # The union of the two rectangles of failed completions costs at most D.
    tight=max(i for i in range(M+1) if i*(m-i)<=D)
    for s in range(smax+1):
        u=m-s
        B=D-2*s*(u-s)
        if B<0: continue
        require(B<u*u)
        slack=u**3*(u-M)-2*B*u*u+B**2
        require(slack>0,'holes',n,k,sing,s,slack)
        mins['holes']=min(mins['holes'],(slack,n,k,sing,s))
        for r in range(u):
            if r>0 and (u+r)*B<=u*u*r and 2*r*u*u*B-(u+r)*B*B < u*u*r*r*(u-M):
                counts['complement energy']+=1
                continue
            if r*(u-r)>B or u*r>(u+r)*tight:
                continue
            ell=K+s
            slack=(2*ell+r)*u-2*ell*ell-r*r-6*K*r-36*K-12*r-4
            require(slack>0,'reinsert',n,k,sing,s,r)
            mins['reinsert']=min(mins['reinsert'],(slack,n,k,sing,s,r))
            counts['hole inequalities']+=1
    counts['translation']+=1


def big(n,k,counts,mins):
    a=n-k
    J=193*(n-2*(n%3==0))//2-701
    if a*(k+min(a-1,k+9))-k*(k-1)>J:
        counts['large, pair test']+=1
        return
    x=(J-a*k-18*a)//75
    if x<0:
        counts['large, price 18']+=1
        return
    for price in range(36,55):
        last=(price-1)//9-1
        slack=min(k-2*(price-10-9*h)-x//2-9*h*last
                  for h in range(1,last+1))
        if slack<=0:
            continue
        limit=max((1+8*h)*(price-9-9*h) for h in range(1,last+1))
        z=a*k+price*a-J-limit
        require(4*(price-18)<=400 and 2*75>price-18)
        if z>0:
            mins['last price']=min(mins['last price'],(z,n,k,price))
            counts['large, price %d'%price]+=1
            return
        x=min(x,(-2*z)//(150-(price-18)))
    raise ArithmeticError(('large',n,k,x))


def second(n,a):
    return (193*n//2-701-a*(n-a)-243)//(a-9)


def main():
    counts=Counter()
    mins={i:(10**10,) for i in ['closure','holes','reinsert','last price']}
    for n in range(294,318):
        for k in range(102):
            for sing in (0,1):
                compare_near(n,k,sing,counts,mins)
        for k in range(102,n-127):
            big(n,k,counts,mins)
        require(comb(27,2)>n-4)
        require(n//2+4+26<n-9 and 3*26<n-9)
        require(133*n-23597>0 and 14*n*n-2555*n+267050>0)
        # Under the factor tests a strip has at most 126 partners.
        require(n-1-2*(126-9)>=27)
        for a in range(99,128):
            J=193*(n-2*(n%3==0))//2-701
            require((J-a*(n-a)-243)//(a-9)<=second(max(295,n),a))
    print('sizes 294..317, components',dict(counts))
    print('positive slack with parameters',mins)
    print('integral cubic cap 127, conic cap 124, line cap 26')


if __name__=='__main__':
    main()
