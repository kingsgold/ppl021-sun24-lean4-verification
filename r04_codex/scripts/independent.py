"""Independent integer checks. No Lean evaluator, no generated mask or r03 verifier."""
import json, re
from math import isqrt
from pathlib import Path
here = Path(__file__).resolve().parents[1]

def require(test, tag):
    if not test:
        raise ValueError(tag)

def tables(path):
    text = path.read_text()
    return {k: json.loads(re.search(r'def miss'+k+r' : List Nat := (\[.*\])', text)[1])
            for k in "PGBC"}

def small(with_sets=False):
    # Index by y in the original equation. For positive y the alternative
    # chart test factors y completely, without assuming a box for u,v.
    N=4096
    tail = {z*z+w*w:(z,w) for w in range(65) for z in range(w+1) if z*z+w*w<=N}
    yes = {k:set() for k in "APGBC"}
    direct = {}
    for y in range(65):
        for p in range(9):
            x=p*p
            q=isqrt(x+24*y)
            if q*q != x+24*y or x*x+y*y>N:
                continue
            positive=any(y%u==0 and (y//u-6*u)**2==x for u in range(1,y+1))
            for t,(z,w) in tail.items():
                n=x*x+y*y+t
                if n>N: continue
                yes['A'].add(n)
                direct[n]=(x,y,z,w,p,q)
                if y:
                    yes['B'].add(n)
                    if t%3: yes['C'].add(n)
                if positive:
                    yes['P'].add(n)
                    if t%3: yes['G'].add(n)
    require(len(yes["A"])==N+1,"Sun small")
    out={k:[m for m in range(1,N+1) if m%16 and m not in yes[k]] for k in "PGBC"}
    require([len(out[k]) for k in 'PGBC']==[33,54,7,29],"cardinality")
    audited=json.loads((here.parent/'r03_pi/lead_audit/audit_r03_pi.json').read_text())
    require(audited['all_passed'] is True and audited['results']['small_primitive_misses']==out,
            "r03 regression")
    require(tables(here/'lean/Closed.lean')==out,"Lean lists")
    require(set(out['B'])<=set(out['C']) and set(out['C'])<=set(out['G']),"tower inclusion")
    if with_sets: return yes
    return out, {str(m):direct[m] for m in out["C"]}

def check_entries(entries, out):
    require([int(m) for m in entries]==out['C'],"missing entry")
    for m,(x,y,z,w,p,q) in entries.items():
        require(all(type(t)==int and t>=0 for t in (x,y,z,w,p,q)) and
                x==p*p and x+24*y==q*q and x*x+y*y+z*z+w*w==int(m),"bad Sun witness")
        require((y==0)==(int(m) in out['B']),"wrong positive status")
        require(not y or (z*z+w*w)%3==0,"unexpected guard")

if __name__=="__main__":
    out,entries=small()
    check_entries(entries,out)
    print('direct small', {k:len(v) for k,v in out.items()})
