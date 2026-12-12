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
    J=106*(n-delta)-784
    if 31*K<=6*(n-32):
        counts['old coset']+=1
        return
    # All subsequent cases have k>=2. Exterior total at least k*(a+1).
    require(k>=2)
    base=(a+1)*k+a*min(a-1,k+10)-k*(k-1)
    if base>J:
        counts['outside pairs']+=1
        return
    require(k<80 and a-1>=k+10,n,k)
    t=max(0,((a+1)*k+a*(k+10)+sing*(a-11-k)-J+1)//2)
    E=2*(n-4-delta)-sing*(m-k)
    D=m*(k+1)+E-2*t
    require(m>2*K+2 and D>=0)
    gap=[l for l in range(m+1) if (m-l)*(l-2*k-2)>2*E]
    require(gap,n,k,sing)
    M=min(gap)-1
    L=m-max(gap)-1
    require(len(gap)==m-M-L-1 and M<m-L<=m)
    lo=m-L-M
    if lo<=M:
        s0=2*min(M*(m-M),lo*(m-lo))-2*(D+L*(k+1)+E)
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
        slack=u*(u-M)-2*B
        require(slack>0,'holes',n,k,sing,s,slack)
        mins['holes']=min(mins['holes'],(slack,n,k,sing,s))
        for r in range(u):
            if r*(u-r)>B or u*r>(u+r)*tight:
                continue
            ell=K+s
            slack=(2*ell+r)*u-2*ell*ell-r*r-6*K*r-36*K-12*r-4
            require(slack>0,'reinsert',n,k,sing,s,r)
            mins['reinsert']=min(mins['reinsert'],(slack,n,k,sing,s,r))
            counts['hole inequalities']+=1
    counts['translation']+=1


def big(n,k,mins):
    a=n-k
    J=106*n-784-212*(n%3==0)
    z20=(a+1)*k+20*a-J
    x=max(0,(-z20)//87)
    require(x<=55,n,k,x)
    for price,limit in [(50,340),(60,510)]:
        if price==60:
            require(k>=171 and x<=16,n,k,x)
        last=price//10-2
        for m in range(1,last+1):
            slack=5*(k-2*(price-11-10*m)-9*m*last)-2*x
            require(slack>0,'share',n,k,price,m,x)
            mins['overlap x5']=min(mins['overlap x5'],(slack,n,k,price,m))
            require((1+8*m)*(price-10-10*m)<=limit)
        z=(a+1)*k+price*a-J-limit
        # A dirty pivot loses at most price-20.
        require(4*(price-20)<420 and 2*87>price-20)
        if price==50:
            if z>0:
                return
            x=(-2*z)//(174-(price-20))
        else:
            mins['60 margin']=min(mins['60 margin'],(z,n,k))
            require(z>0,n,k,z)


def second(n,a):
    return (106*n-784-(a+2)*(n-a)-270)//(a-9)-2


def main():
    counts=Counter()
    mins={i:(10**9,) for i in ['closure','holes','reinsert','overlap x5','60 margin']}
    for n in range(330,384):
        for k in range(148):
            for sing in (0,1):
                compare_near(n,k,sing,counts,mins)
        for k in range(148,n-135):
            big(n,k,mins)
        require(comb(29,2)>n-4)
        require(n//2+4+28<n-9 and 3*28<n-9)
        require(133*n-23597>0 and 14*n*n-2555*n+267050>0)
        require(n-1-2*(134-10)>=30 and n-1-(134-10)>=137)
        for a in range(109,136):
            bound=(106*n-784-212*(n%3==0)-(a+2)*(n-a)-270)//(a-9)-2
            require(bound<=second(331,a))
            if a>109: require(second(331,a)<=second(331,a-1))
    print('sizes 330..383, near comparison',dict(counts))
    print('positive slack with parameters',mins)
    print('full cubic cap 135, conic cap 124, largest line 28')
    print('second cap at 109,120,130,135',*[second(331,a) for a in (109,120,130,135)])


if __name__=='__main__':
    main()
