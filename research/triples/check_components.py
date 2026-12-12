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
    J=87*(n-delta)-630
    if 31*K<=6*(n-32):
        counts['old coset']+=1
        return
    require(k>=2)
    base=8*a*k+9*a*min(a-1,k+8)-9*k*(k-1)
    if base>9*J:
        counts['outside pairs']+=1
        return
    require(a-1>=k+8,n,k)
    t=max(0,(a*(17*k+72)+9*sing*(a-9-k)-9*J+17)//18)
    E=2*(n-4-delta)-sing*(m-k)
    W=2*m+24
    require(W>24 and 48*10<=8*W)
    initial=m*(m-1-k-sing)-E
    extra=(17*a*k+9*sing*(a-1-k)-9*J)*W+216*initial
    t=max(t,(extra+18*W-433)//(18*W-432))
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
        require(B<u*u and u>M)
        for r in range(1+u*M//(u-M)):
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



def ref(n):
    return 193*n//2-701


def second(n,a):
    return (ref(n)-a*(n-a)-162)//(a-9)


def count9twice(n,a):
    return 193*n-1402-2*a*(n-a+36)+612


GROUPS=((283,293,98,165,18),(294,305,110,145,18),
        (306,333,106,135,20),(334,383,114,129,23),
        (384,480,129,129,26),(481,700,129,129,34),(701,1399,129,129,50))


def big(n,k,counts,mins):
    a=n-k
    J=ref(n-2*(n%3==0))
    if a*(k+min(a-1,k+9))-k*(k-1)>J:
        counts['pair test']+=1
        return False
    x=(J-a*k-18*a)//75
    if x<0:
        counts['price 18']+=1
        return False
    for price in (27,36):
        last=(price-1)//9
        slack=min(k-2*(price-1-9*h)-x//2-9*h*last
                  for h in range(1,last+1))
        require(slack>0,n,k,x,price,slack)
        mins['overlap']=min(mins['overlap'],(slack,n,k,price,x))
        limit=max((1+8*h)*(price-9*h) for h in range(1,last+1))
        require(limit=={27:162,36:306}[price])
        require(a-1>=9+price and k>=price and 4*price<=400)
        z=a*k+(price+9)*a-J-limit
        if z>0:
            counts['residual %d'%price]+=1
            return False
        x=min(x,(-2*z)//(150-price))
    counts['remaining pairs']+=1
    for A in (a,a-1):
        if A<130:continue
        bound=2*J+n%2-2*A*(n-A+36)+612
        require(0<=bound<=count9twice(max(n,283),A))
    return True


def main():
    counts=Counter()
    mins={i:(10**10,) for i in ['closure','overlap','reinsert']}
    for first,last,small,cap,pmin in GROUPS:
        pairs=[]
        for n in range(282 if first==283 else first,min(558,last)+1):
            for k in range(102):
                for sing in (0,1):
                    compare_near(n,k,sing,counts,mins)
            for k in range(102,n-129):
                if big(n,k,counts,mins):pairs.append((n-k,n))
            require(max(cap-1,86,2*34)<=164 and n-1-(164-9)>=18)
            for a in range(small+1,cap+1):
                J=ref(n-2*(n%3==0))
                require((J-a*(n-a)-162)//(a-9)<=second(first,a))
                if a>=130:
                    require(2*J+n%2-2*a*(n-a+36)+612<=count9twice(first,a))
        actual=max([129]+[a for a,_ in pairs])
        require(actual<=cap,first,last,cap,actual)
        print('reference, last, cap, maximum left',first,last,cap,actual)
    # The slopes of both differences are nonnegative.
    n=559
    require(31*102<=6*(n-32))
    require(120*(n-102)>ref(n) and 130*(n-112)>ref(n) and 2*120>=193)
    print('cubic cap through 558 and two endpoints from 559',dict(counts))
    print('positive slack with parameters',mins)
    print('conic cap 86, strip partners <=164 up to 1399')


if __name__=='__main__':
    main()
