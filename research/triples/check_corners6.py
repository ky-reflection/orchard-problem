"""Endpoint arithmetic for the five-column cover and for the full six directions.

The binary masks describe only one six-ray star and allow extra requests.
"""
from fractions import Fraction as Q
from math import comb

from check_282_cap import require


def bit(w,i):
    return (w>>(i%6))&1


def corners(H,cover,complement=False,pentagon=False):
    s=(H-3)/4
    if cover:
        q=H/2
        r=q-s
        bonus=s+Q(1,2) if pentagon else s
        R=3+2*(H-2)+1+q+r
        U=3+(H-2)/2+r
        require(H in (Q(4),Q(9,2)) and q>=2 and H>=4 and 2*s<=q)
        require(3+3*(H-2)/2+1+q+r/2<=R-bonus)
        require(H+2+2*r<=R-bonus and H+1+r<=H+1+q)
        T=H+1+q
    else:
        q=(H-2)/2
        s=(H-5)/4
        r=q-s
        bonus=r if pentagon else s if complement else s-Q(3,2)
        R=3+2*(H-2)+q+r
        U=3+(H-2)/2+r
        T=H+1+(q if pentagon else max(r+3,q))
        require(11<=H and s>=Q(3,2) and r>=3 and r-Q(3,2)>=(s if pentagon else bonus)>=0)
        require(H-2>=9 and 2*(H-2)-9>=H-2)
        if pentagon:
            require(3+r/2<=q and 8*s-4*s>=6)
        elif complement:
            # A parity bonus at a double uses two incident flags for a
            # single primary. The second flag has no primary of its own.
            for mutual in range(3):
                require(8*s-(4-mutual)*s-mutual*bonus>=6)
        else:
            require(8*s-4*(s+bonus)>=6)
        require(q>=Q(9,2) and H+1+q<=T)
        require(3+3*(H-2)/2+q+r/2+Q(3,2)<=R-bonus)
        require(H+1+2*r<=R-bonus and U<=T)
    G=3+3*(H-2)/2+r
    P=R-G
    B=P+bonus/2
    D=(3*P+bonus)/4
    F=1+4*G-3*R-bonus
    Q0=1-R+G+T/2-bonus-F
    d=2*Q0+T-R
    unused=bonus/2
    A=1+G+T-F
    B1=1-R+2*G-F
    require(3<=U<=T<=G-bonus and G<=R-bonus)
    require(B>=D>=unused and B>=Q0>=unused and d>=0)
    require(A>=max(B1,G) and A+T/2>=2*max(B1,G))
    single=Q(3,2) if cover else D
    double=2*D-single
    require(double>=single>=unused and 2*single+2*double==4*D)
    minslack=(10**9,)
    for f in range(1,64):
        if f.bit_count()<2: continue
        for x in range(64):
            mark=[any(bit(f,j) for j in (i-1,i)) or any(bit(x,j) for j in (i-1,i,i+1)) for i in range(6)]
            g=6-sum(mark)
            c=R if not x else [3,U,T,G][g]
            total=c
            for i in range(6):
                if not bit(f,i): continue
                for ray,sign in [(i,-1),(i+1,1)]:
                    if bit(x,ray) and not bit(f,i+sign):
                        total+=B
                    elif not bit(x,ray) and bit(x,ray+sign) and not (bit(f,i+sign) or bit(f,i+2*sign)):
                        total+=double if bit(f,i+3*sign) else single
                    else:
                        total+=unused
            minslack=min(minslack,(R*f.bit_count()-total,f,x,g))
            require(total<=R*f.bit_count(),H,f,x,g,total,R*f.bit_count())
            if not cover and not x and any(bit(f,i) and bit(f,i+3) for i in range(3)):
                # If two G rays face each other, the only remaining sectors
                # are opposite. An unjoined end costs at most six directions.
                require(total+3<=R*f.bit_count(),H,f,'common end')
    print('H, R, G, F, minimum mask slack',H,R,G,F,minslack[0])
    for f in range(2,5): require(1-f*R+G+4*bonus+f*d<=F,H,f)
    require(1-R+2*G-2*B==F and 1-R+G+T/2-Q0-bonus==F and 1-R+T-bonus<=F)
    require(1+G-4*D==F and P-single>=bonus/2 and 3+2*single<=R and U+B+single<=R)
    require(T+B+bonus/2<=R and G+B==R+bonus/2 and G+Q0<=R)
    require(2*B+T-R<=3*R/5 and 2*B+T-R<=G)
    alpha=8*R+2*F

    if pentagon:
        require(bonus==G-T)
        if cover:require(alpha==19*H+10 and 4*alpha+24*R==142*H+58)
        else:require(alpha==19*H and 4*alpha+24*R==142*H-42)
    elif cover:
        require(alpha==19*H+11 and 4*alpha+24*R==142*H+62)
    elif complement:
        require(alpha==19*H+3 and 4*alpha+24*R==142*H-30)
    else:
        require(alpha==19*H+6 and 4*alpha+24*R==142*H-18)

    if cover:
        # For every i at least 4, the deduction is
        # (alpha-2)*binom(i,2) + lin*i - 24*R.
        lin=8*R-2*(A+max(G,B1))
        def deduction(i):return (alpha-2)*comb(i,2)+lin*i-24*R
        rate=(74 if pentagon else 76) if H==4 else 75
        require(deduction(4)>=((370 if pentagon else 384) if H==4 else 400))
        require(lin>=0 and alpha-2>=rate and deduction(5)>=10*rate)
        print('deduction',alpha-2,lin,-24*R,'at 4 and 5',deduction(4),deduction(5))
        return
    for high,p in [(305,18),(333,20),(383,23),(480,26),(700,34),(1399,50)]:
        if pentagon and high>305:continue
        if 2*H<p+4:continue
        z=max(0,max(min((82-p)*m,high-4-p*m) for m in range(1,high)))
        low=(10**10,)
        for i in range(4,54):
            d=alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
            extra=z+(2*high if 2*(i-2)>p else 0)
            low=min(low,(d-i*extra,i))
            require(d>=i*extra,H,high,i,z,d)
        if H==2+Q(p,2):
            print('high, p, z, minimum slack, line',high,p,z,*low)


if __name__=='__main__':
    for h in (Q(4),Q(9,2)):corners(h,True)
    for p in (18,20,23,26,30,34,50,70):corners(2+Q(p,2),False)
    require(comb(54,2)>1399-4)
    print('Complementary cuts')
    for p in (18,20,23,26,30,34,50,70):corners(2+Q(p,2),False,True)
    print('Excluding the extremal pentagon, n=258..263')
    for h in (Q(4),Q(9,2)):corners(h,True,True,True)
    for p in (18,27):corners(2+Q(p,2),False,True,True)
    print('local costs, ray masks and line deductions OK')
