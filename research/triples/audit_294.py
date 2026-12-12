"""Recompute profile bounds and test the new Lean rows by Bernstein subdivision."""
import re
from collections import defaultdict
from audit_318 import CHECKS,ROOT,profiles,combine,data,require,table,positive


def lean_profile():
    src=(ROOT/'orchard_294.lean').read_text(encoding='utf-8')
    block=src.split('def profiles : List Profile := [',1)[1].split('def factor',1)[0]
    result=[]
    for a,g,pairs in re.findall(r'⟨(\d+), (\d+), \[(.*?)\]⟩',block):
        result.append((int(a),int(g),0,0))
        for m,w in re.findall(r'\((\d+),(\d+)\)',pairs):
            result.append((int(a),int(g),int(m),int(w)))
    return result


def audit():
    from check_318 import read_csv
    rows=table('orchard_294.lean')
    require(rows==data('bands294.csv')==read_csv('bands294.csv'))
    d=lean_profile()
    require(d==data('curves294.csv'))
    print('Lean tables match',len(rows),'bands and',len(d),'profile records',flush=True)
    P=sorted(set(r[8] for r in rows))
    values=defaultdict(dict)
    for a,g,model in profiles(53):
        profile=combine(a,model)
        claimed=[(j,w) for t,c,j,w in d if (a,g)==(t,c)]
        for p in P:
            answer=max(100*w-p*m for m,w in profile)
            require(answer==max(100*w-p*m for m,w in claimed),a,g,p)
            values[p][a,g]=answer
            CHECKS['profile values']+=1
        if a%20==0:print('recomputed through',a,dict(CHECKS),flush=True)
    for n,hi,u,v,mode,top,l,r,p,R,lam in rows:
        s=u or 1
        cnum=(u-9) if u else 1
        f=u*(u-9) if u else 1
        lo=s*(l-9000*bool(u))
        up=s*(r-9000*bool(u))
        K=9*cnum*(4000000*(n*n-70*n+438-R-81*lam+140*(mode==2))-20000*p*(19*n-142))
        e=9000000*f*(n-u+2*(mode==1))
        for (a,g),w in values[p].items():
            w-=100*lam*max(0,a-71)
            if w<=0 or a>top: continue
            special=int(mode==1 and g==1)
            weights=([199]*18+[198]*9 if a==54 else [199]*11 if a==55 else [])*special
            x=s*(1000*a+400*special-5*sum(200-h for h in weights)-9000*bool(u))
            D=s*w*(40000*(a-9)+3200*special-sum(40000-h*h for h in weights))
            require(x>up and 9*cnum*(8000000*n-280000000-380000*p)*(x-up)**2>=9000000*f*D)
            def part(t,h):
                return K*(x-t)*(x-h)-D*(e-t*h)
            depth=positive(part(lo,lo),part(lo,up),part(up,up))
            CHECKS['Bernstein comparisons']+=1
            CHECKS['max depth']=max(depth,CHECKS['max depth'])
    print('independent verification OK',dict(CHECKS))


if __name__=='__main__':
    audit()
