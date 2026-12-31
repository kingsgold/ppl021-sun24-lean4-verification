"""Independent checks on representations, including a small constructive CRT test."""
from independent import require, check_entries, small
from math import isqrt, prod

def planes(out):
    # One absolute coordinate system. Use y=uv and loop over v first.
    # Tail guard is applied to the SUM, never to a distinguished coordinate.
    limit = 1<<23
    width = 896
    sq = sum(1 << (w*w) for w in range(width))
    sums = 0
    for n in range(width-1,-1,-1):
        sums |= sq << (n*n)
    div3 = ((1<<(3*((2*width*width+2)//3)))-1)//7
    sums &= ~div3
    support = set()
    for v in range(1,181):
        for u in range(1,22):
            q = 6*u+v
            y = u*v
            x = q*q-24*y
            f = x*x+y*y
            if f<limit:
                support.add(f)
    hit = 0
    for f in sorted(support,reverse=True):
        hit |= sums<<f
    allbits=(1<<limit)-1
    primitive=allbits ^ (allbits//65535)
    need=primitive & ~hit
    require(need == sum(1<<n for n in out["G"]),"absolute plane")
    return dict(inclusive_limit=limit,primitive=primitive.bit_count(),primitive_G=(hit&primitive).bit_count(),
                primitive_P=primitive.bit_count()-len(out['P']),positive_weights=len(support),
                beyond_4096_new_exceptions=0)

def crt_samples():
    # Independently choose small primes by direct primality and residue
    # tests. Exhaust every shift 0..12, across all 48 target classes.
    seeds={}
    for u in range(1,4):
        for v in range(1,12):
            for z in range(9):
                for w in range(9):
                    if (z*z+w*w)%3:
                        n=(v-6*u)**4+(u*v)**2+z*z+w*w
                        seeds.setdefault(n%48,(u,v,z,w))
    require(len(seeds)==48,"CRT seeds")
    primes = [7]
    targets = [(1,6,10,2)]
    for f in range(1,13):
        for p in range(11,500,4):
            if p in primes or f%p==0 or any(p%d==0 for d in range(2,isqrt(p)+1)):
                continue
            t=next((a for a in range(p*p) if (a*a-f)%(p*p)==0),None)
            if t is not None:
                primes.append(p)
                targets.append((0,0,(1+2*p)*t,0))
                break
    require(len(primes)==13,"prime count")
    moduli=[48]+[p*p for p in primes]
    d=prod(moduli)
    def solve(items):
        return sum(x*(d//m)*pow(d//m,-1,m) for x,m in zip(items,moduli,strict=True))%d
    result=[]
    for residue in range(48):
        u,v,z,w = (solve(coords) for coords in zip(seeds[residue],*targets,strict=True))
        n=(v-6*u)**4+(u*v)**2+z*z+w*w
        require(n%48==residue and u*v>0 and (z*z+w*w)%3!=0,"CRT witness")
        result.append(n)
    return result,primes

def verify_gap(ns,ps):
    for n in ns:
        for f,p in enumerate(ps):
            require((n-f)%p==0 and (n-f)%(p*p)!=0,"wrong valuation")

def checks():
    out,entries=small()
    check_entries(entries,out)
    plane=planes(out)
    ns,ps=crt_samples()
    verify_gap(ns,ps)
    controls=[]
    def reject(name,func,expected):
        try:
            func()
        except ValueError as e:
            require(str(e)==expected,"unexpected failure")
            controls.append(dict(name=name,diagnosis=str(e)))
        else:
            raise RuntimeError("control accepted "+name)
    missing=entries.copy()
    del missing["1784"]
    reject("omit 1784",lambda:check_entries(missing,out),"missing entry")
    changed=entries.copy()
    x,y,z,w,p,q=changed["1724"]
    changed["1724"]=(x,y,z,w+1,p,q)
    reject("alter tail 1724",lambda:check_entries(changed,out),"bad Sun witness")
    wrong={**out,"B":out["B"]+[1724]}
    reject("erase positive-y 1724",lambda:check_entries(entries,wrong),"wrong positive status")
    reject("shift CRT endpoint",lambda:verify_gap([ns[0]+48],ps),"wrong valuation")
    rows=[dict(m=int(m),P_high=int(m) not in out['B'],G_high=False,
               witness=dict(zip(('x','y','z','w','p','q'),e,strict=True))) for m,e in entries.items()]
    return {"plane":plane,"exceptions":out,"CRT":{"classes":len(ns),"offsets":len(ps)}},rows,controls

if __name__=='__main__':
    a,r,n=checks()
    print(a["plane"],a["CRT"],len(r),len(n))
