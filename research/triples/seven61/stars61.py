"""Exact local certificate for the 61-point, 591-triple, no-high-point case.

Run python -I -B stars61.py from any directory. Only prices.tsv is read.
Rows use 2 * (price sum) >= charge, with common denominator DEN.
The geometric implications giving the local alphabet are mathematical inputs.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, combinations_with_replacement
from pathlib import Path

DEN = 2728
PAIR = ("00", "02", "20", "04", "40", "13", "31", "22", "24", "42", "55")
FLAGS = {"00": "03", "01": "145", "02": "2", "11": "14", "12": "14", "22": "2"}
I = range(6)
SIGNS = (-1, 1)


def two(a, b):
    return min(a, b) + max(a, b)


def key(k, a, b):
    return "|".join((k, min(a, b), max(a, b)))


def corner(kind, left, right, tag=""):
    return key("fq|" + kind, left, right) + "|" + tag


def g_rows():
    for word in product("GR", repeat=6):
        w = "".join(word)
        if "R" not in w:
            continue  # all six G: zero charge and no transfers
        r = max(map(len, (w+w).split("R")))

        def look(i, d):
            if w[(i+d) % 6] == "R":
                return "3" if r == 3 else "0"
            if w[(i+2*d) % 6] == "R":
                return "2"
            return {4: "5", 3: "1"}.get(r, "4")

        row = Counter()
        for i, v in enumerate(w):
            if v == "R" and w[(i+1) % 6] == "R":
                row["g"+two(look(i, -1), look(i+1, 1))] += 1
            if v == "R" and w[i-1] == w[(i+1) % 6] == "G":
                sides = ("2" if w[(i+2*d) % 6] == "R" else "1" if r > 2 else "4" for d in SIGNS)
                row["m"+two(*sides)] += 1
        yield "G", row, (12,12,12,14,25,36)[r]


def x_rows():
    # Q = failed sector, F = triangle with a failed base, D/J = third vertex R/X.
    for w in product("RX", repeat=4):
        menu = [("Q","F","D","J")+PAIR if w[i] == w[(i+1)%4] == "R" else "QT"
                for i in range(4)]
        for raw in product(*menu):
            s = "".join("G" if len(t)==2 else t for t in raw)
            n = s.count("Q")
            if any(x == "X" and s[i-1] != "Q" and s[i] != "Q" for i,x in enumerate(w)):
                continue
            if n == 0 and ("F" not in s[::2] or "F" not in s[1::2]):
                continue
            row = Counter(X=1,E=n)

            def end(i, d):
                j = (i-(d<0)) % 4
                if s[j] == "G":
                    return "g" + raw[j][int(d<0)] + str(int(s[(j+d)%4]=="Q"))
                return w[(i+d)%4] if s[j] == "T" else s[j]

            def base(k):
                return {"G":"0", "Q":"Q", "F":"1"}.get(k, "D")

            singles = doubles = 0
            for i, x in enumerate(w):
                j = (i+1)%4
                if x == "X" and (s[i-1]=="Q") != (s[i]=="Q"):
                    row["owe"] += 1 if n==1 else -1
                if x == "R":
                    row[key("joint",end(i,-1),end(i,1))] += 1
                if s[i] == "J":
                    row["+jflip"] += (s[i-1]=="Q") != (s[j]=="Q")
                if s[i] == "G":
                    row[key("Together", raw[i][0]+base(s[i-1]), raw[i][1]+base(s[j]))] += 1
                    for d in SIGNS:
                        if raw[i][int(d<0)]=="3" and s[(i+d)%4] in "GD" and s[i-2]=="Q":
                            doubles += s[(i-d)%4]=="Q"
                            singles += s[(i-d)%4]=="J"
                if s[i] != "Q":
                    continue
                if n>=2 and x != w[j]:
                    row["+arctic"] -= 1
                tag = "n"
                if n==1 and w.count("R")==4 and s[i-2]!="F":
                    tag = "y"
                    if s[i-2]=="G":
                        pair = raw[i-2]
                        tag = "o" if pair in ("00","02","20","04","40") else "m"
                        if s[i-1] in "GD" and s[j] in "GD" and "G" in (s[i-1],s[j]):
                            row["+m13"] += tag=="m"
                            if s[i-1]==s[j]:
                                row["+bend"] += 1
                                if pair in ("02","20","04","40"):
                                    other = raw[i-1][1] if pair[0] in "24" else raw[j][0]
                                    tag = "u" if other in "1245" else "p"
                            elif pair!="00":
                                tag = "k" if tag=="m" else "j"
                    if s[i-2]=="D" and s[j]==s[i-1]=="G" and raw[j][1] in "1245" and raw[i-1][0] in "1245":
                        row["+solo"] += 1
                row[corner("X",x+":"+end(i,-1),w[j]+":"+end(j,1),tag)] += 1
            row["+wing"] -= 2*int(doubles>0)+singles
            yield "X", row, 0


def r_stars():
    for w in map("".join, product("GRX",repeat=6)):
        if "GX" in w+w or "XG" in w+w:
            continue
        menu = [(2,3) if w[i]==w[(i+1)%6]=="G" else
                (0,) if "G" in (w[i],w[(i+1)%6]) else (0,1) for i in I]
        for a in product(*menu):
            f = tuple(int(k==1) for k in a)
            if not any(f) and "X" not in w:
                continue
            flag = tuple(max(0,k-1) for k in a)

            def marks(i):
                if w[i]!="G":
                    return "-"
                pair = two(str(flag[i-1]),str(flag[i]))
                if pair=="11" and f[(i+2)%6]!=f[(i+3)%6]:
                    return "4"
                return FLAGS[pair]

            far = [i for i in I if w[i]=="R" and
                   ((w[i-1]=="G" and w[(i+1)%6]=="X" and not f[i]) or
                    (w[i-1]=="X" and w[(i+1)%6]=="G" and not f[i-1]))]
            for bits in product("01", repeat=len(far)):
                for m in product(*map(marks,I)):
                    yield w, f, flag, "".join(m), dict(zip(far,bits))


def r_row(w, f, a, m, far):
    row = Counter(E=sum(f))
    cost = 12

    def code(i,d):
        z = (i+d)%6
        if f[(i-(d<0))%6]:
            return "Q"
        if w[i]=="R" and w[z]=="G" and m[z]=="5":
            return "5"
        if w[i]=="R" and w[z]=="X" and (i+2*d)%6 in far and w[(i+3*d)%6]=="G":
            return "s"+far[(i+2*d)%6]
        if w[i]!="X" or w[z]!="R":
            return w[z]
        if f[(z-(d<0))%6]:
            return "F"
        h = (i+2*d)%6
        return "g"+m[h]+far[z] if w[h]=="G" else "J" if w[h]=="X" else "D"

    def refined(i):
        ear = (a[i-1]==1 and m[i-1]!="4") or (a[i]==1 and m[(i+1)%6]!="4")
        return "6" if m[i]=="4" and ear else m[i]

    def triangle(i,d):
        if f[(i-(d<0))%6]:
            return "Q"
        z=(i+d)%6
        if w[z]=="G":
            return "g"+m[z]
        return "x"+str(f[(z-(d<0))%6]) if w[z]=="X" else "R"

    def visible(i):
        z=(i+3)%6
        return w[z]=="X" and not f[z-1] and not f[z]

    for i,x in enumerate(w):
        j = (i+1)%6
        if f[i]:
            l,r = x+":"+code(i,-1), w[j]+":"+code(j,1)
            tag = ""
            if l in ("R:G","R:5") and r in ("R:G","R:5"):
                if w.count("G")==4:
                    tag="r"
                elif w.count("G")==3 and "X" not in w:
                    tag="h"
            row[corner("R",l,r,tag)] += 1
        elif x==w[j]=="R":
            row[key("ts",triangle(i,-1),triangle(j,1))] += 1
        if a[i]==1 and (m[i]=="4") != (m[j]=="4"):
            u = j if m[i]=="4" else i
            if a[u-1]==a[u]==1:
                cost -= 11 if visible(u) else 2
            else:
                cost -= 4 if m[u]=="5" and visible(u) else 1
        if x=="G":
            if a[i-1]*a[i]:
                p=two(*("4" if k==1 and m[i]=="4" else str(k) for k in (a[i-1],a[i])))
                row["m"+p] -= 1
                row["live24"] -= p=="24" and refined(i)=="6"
            if m[i]=="1" and a[i-1]==a[i]==1 and visible(i):
                if "0" in (far[(i-2)%6],far[(i+2)%6]):
                    ears = (m[i-1]=="4") + (m[j]=="4")
                    cost -= (7,9,6)[ears]
            if m[i] in "03" and not f[j] and not f[i-2]:
                if m[i]=="3" and w[(i+2)%6]+w[(i-2)%6] in ("RX","XR"):
                    row["heat"] += 1
                if (w+w)[i:i+6]=="GRXRXR":
                    l,r=far[j],far[(i-1)%6]
                    row["+arctic"] += sum(f)==1 and l==r=="0"
                    if m[i]=="3":
                        row["+wing"] += int(l!=r)+2*int(l==r=="0" and sum(f)<2)
            for d in SIGNS:
                typ="".join(w[(i+d*k)%6] for k in I)
                fail=[f[(i+d*k-(d<0))%6] for k in I]
                if typ=="GRRRXR":
                    row["+solo"] -= fail[1]+fail[4]
                if typ=="GRRGRR" and d==1:
                    row["+solo"] -= fail[4]
                if typ[:3]=="GRR" and typ[-1]=="R" and m[i]=="0" and fail[4] and not fail[1] and "G" not in typ[3:5]:
                    row["+solo"] -= 1
        if x=="X":
            if f[i-1] and f[i]:
                row["+arctic"] -= (w[i-1]=="R")+(w[j]=="R")
            row[key("joint",code(i,-1),code(i,1))] -= 1
            for d in SIGNS:
                r,u,v,p,z=((i+k*d)%6 for k in range(1,6))
                fail=[f[(i+d*k-(d<0))%6] for k in I]
                if fail[0] or w[r]!="R" or fail[1]:
                    continue
                if fail[5]:
                    row["+m13"] -= int(w[u]==w[z]=="R" and fail[2])
                elif w[z]=="R" and w[u]=="G" and not fail[4] and far[r]=="0" and far.get(z,"1")=="1":
                    row["+m13"] -= int(w[p]=="R" and fail[3] and m[u] in "35")
        if x!="R":
            continue
        if w[i-1]==w[j]=="X" and not f[i-1] and not f[i] and f[i-2] and f[j]:
            row["+jflip"] -= 2
        if "G" not in (w[i-1],w[j]):
            continue
        d = 1 if w[j]=="G" else -1
        g,k = (i+d)%6,(i-d)%6
        side=w[k]
        edge,first,second=(f[(i-z*d-(d>0))%6] for z in range(3))
        if edge:
            side="Q"+str(second)
        elif side=="G":
            side="G"+refined(k)
        elif side=="X":
            side="X"+str(first)
        if m[g]=="5" and side=="R":
            row["+sg55"] += -1 if second else first
        if m[g]=="1":
            row["heat"] -= int(side=="X1" or (side=="R" and second))
            if side[0]=="X":
                row["+wing"] -= second
        sig="a"+two("G"+refined(g),side)+str(int(any(f)))
        if side[0]=="X":
            c=code(k,-d)
            sig+="@"+far[i]+("Q" if c=="Q" else "0" if c.startswith("g") else "1" if c=="F" else "D")
        row[sig]+=1
        if w[i-1]==w[j]=="G":
            l,r=m[i-1]+str(f[i-3]),m[j]+str(f[(i+2)%6])
            if w[(i+3)%6]=="X" and l[1]==r[1]=="0" and far[(i-2)%6]!=far[(i+2)%6]:
                sign="a"+(l+r if far[(i-2)%6]=="0" else r+l)
            else:
                sign="t"+two(l,r)
            row["match"+sign]+=1
    # Both claims on a doubly failed X may use the same R. Pay twice here.
    t=(m+m).find("141---")
    if t in I and (w+w)[t:t+6]=="GGGRXR" and a[t]==a[(t+1)%6]==1 and not any(f):
        if far[(t+3)%6]==far[(t+5)%6]=="1":
            row["+wing"] -= 2
    return row,cost

def matches(edges, bends):
    clean=lambda x: x.replace("6","4")
    for x,y in combinations_with_replacement(sorted(edges),2):
        typ=x[3]
        if typ != y[3]:
            continue
        if typ=="X" and x[-2]+y[-2]!=y[4]+x[4]:
            continue
        a,b=x[2],y[2]
        for swap in range(1+(typ=="G")):
            c=y[4] if swap else b
            if a+c=="55" and ((typ=="Q" and x[4]==y[4]=="0") or
                              (typ=="X" and "0" in (x[5],y[5]))):
                continue
            pairs=[a+c]
            if typ=="G":
                pairs.append(x[4]+(b if swap else y[4]))
            if all(clean(p) in PAIR for p in pairs):
                row=Counter()
                row.subtract((x,y))
                for p in pairs:
                    row["g"+two(*clean(p))] -= 1
                    row["live24"] += two(*p)=="26"
                if typ=="X":
                    row[key("Together",clean(a)+x[-1],clean(b)+y[-1])] -= 1
                    if x[5]==y[5]=="1":
                        row["+arctic"] -= int(a in "03" and y[4]=="0")+int(b in "03" and x[4]=="0")
                yield "RR",row,0
    for x,y in combinations_with_replacement(sorted(bends),2):
        for z in sorted({y,y[0]+y[3:]+y[1:3]}):
            if x[1]+z[1] in PAIR and x[3]+z[3] in PAIR:
                row=Counter()
                row.subtract(("match"+x,"match"+y))
                if (x[0]=="a" and z[2]=="1") or (z[0]=="a" and x[2]=="1"):
                    row["+bend"]-=1
                yield "bend",row,0
    # The three outer descriptions at an RRR triangle.
    def name(x):
        return "g"+x if x.isdigit() else "x"+str(int(x=="x")) if x in "ox" else x
    for a,b,c in product(("QQ","RR","oo","ox","xo","xx")+PAIR,repeat=3):
        row=Counter()
        row.subtract(key("ts",name(x[1]),name(y[0])) for x,y in ((a,b),(b,c),(c,a)))
        yield "RRR",row,0


def extras(k):
    _,v,x,y,tag=k.split("|")
    if v=="R":
        return ["+arctic"] if x=="R:s0" and y in ("X:g00","X:g30") else []
    sides=x[2]+y[2]
    if tag in ("n","y") or sides not in ("gg","Dg","gD"):
        return []
    return ["+m13"]*(tag in ("m","k")) + ["+bend"]*(sides=="gg")


def faces(angles):
    # Generate from actual star corner codes, with both choices of incoming side.
    step=defaultdict(set)
    bonus={k:extras(k) for k in angles}
    for k in angles:
        _,v,a,b,tag=k.split("|")
        for pre,post in ((a,b),(b,a)):
            u=post[0]
            t=post[2:]
            if v==u=="R":
                ends={"X":("X","s0","s1"),"s0":("X",),"s1":("X","s1"),"G":("G","5"),"5":("G","5")}.get(t,(t,))
            else:
                ends=(t,)
            for out in ends:
                step[v,pre].add(((u,v+":"+out),k))
        row=Counter(E=3)
        row.subtract(([k]+bonus[k])*5)
        yield "long",row,0

    def visit(start,state,path):
        if len(path)==4:
            if state!=start or path[1]>path[-1]:
                return
            # Tag 5 is attached to the opposite G at an RR edge. It occurs twice
            # there. Require only parity, without matching these two ends.
            if sum(k.count("R:5") for k in path) % 2:
                return
            row=Counter()
            row.subtract(path)
            for i,k in enumerate(path):
                opp=path[i-2]
                if k.endswith("|m") and k.count(":g")==2 and opp[3]!="X":
                    return
                if k.endswith("|u") and opp.endswith(("|r","|h")):
                    return
                if k[3]==opp[3]=="X":
                    if k[-1]!="n" and opp[-1]!="n":
                        return
                    row.subtract(bonus[k])
            if any(k.endswith(("|j","|k")) and path[i-2].endswith(("|r","|h"))
                   for i,k in enumerate(path)):
                row["+solo"]+=1
            yield "quad",row,0
            return
        for nxt,k in step.get(state,()):
            if path and path[0]>k:
                continue
            if len(path)==3 and nxt!=start:
                continue
            yield from visit(start,nxt,path+(k,))

    for start in step:
        yield from visit(start,start,())


def rows():
    yield from g_rows()
    angles,edges,bends=set(),set(),set()
    for t,row,b in x_rows():
        angles.update(k for k in row if k.startswith("fq|"))
        yield t,row,b
    for state in r_stars():
        row,b=r_row(*state)
        for k in row:
            if k.startswith("fq|"):
                angles.add(k)
            if k.startswith("aG"):
                edges.add(k)
                if k[3:5]=="X0":
                    edges.update(k[:-1]+c for c in "01D")
            if k.startswith("match"):
                bends.add(k[5:])
        yield "R",row,b
    yield from matches(edges,bends)
    yield from faces(angles)


def read_prices(path):
    p=Counter()
    for line in path.read_text(encoding="ascii").splitlines():
        k,v=line.split("\t")
        if k in p or not int(v):
            raise ValueError("Invalid or repeated entry "+k)
        p[k]=int(v)
        if k.startswith("+") or k in ("owe","heat","E"):
            assert p[k]>0
    assert p["E"]>=16*DEN
    return p


def demand(n,t,price):
    """Global bound when the original star hypotheses hold, no higher lines."""
    f=n*(n-1)//2-3*t
    return 12*t-Fraction(2*f*price["X"]+8*(f-3)*price["E"],DEN)


def verify(path=None):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    price=read_prices(path or Path(__file__).with_name("prices.tsv"))
    counts=Counter()
    used=set()
    seen=set()
    for kind,row,b in rows():
        used.update(k for k,v in row.items() if v)
        gap=2*sum(price[k]*v for k,v in row.items())-b*DEN
        assert gap>=0, (kind, row, b, gap)
        counts[kind]+=1
        seen.add((kind,b,tuple(sorted((k,v) for k,v in row.items() if v))))
    assert not (set(price)-used), set(price)-used
    assert counts == dict(G=63, X=15995, R=12339, RR=459, bend=44, RRR=4913,
                          long=503, quad=20927) and len(seen)==24156
    rhs=demand(61,591,price)
    assert rhs==Fraction(292284,341)>857
    print("Local inequalities",dict(counts),len(seen),"distinct")
    print("Certificate",len(price),"prices, RHS",rhs)
    return rhs


if __name__=="__main__":
    verify()
