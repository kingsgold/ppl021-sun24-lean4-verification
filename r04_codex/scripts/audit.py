"""Cold, fail-closed audit. Run via scripts/local.sh heavy from this round."""
import datetime, json, os, re, resource, shutil, subprocess, sys, time
from pathlib import Path
from independent import here, require, small
from repcheck import checks
from lock import check

modules="Sun24 Primitive Bridge Inert Bounds Board Closed Avoid Windows Masks Range AllPairs".split()
old = {m: here.parent/f"{r}/lean/{m}.lean" for m,r in
       (("Sun24","r01"),("Primitive","r02"),*((m,"r03_pi") for m in "Bridge Inert Bounds Board Closed".split()))}
allowed={"propext","Classical.choice","Quot.sound"}
def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")

def write(p,data):
    p.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')

def sources():
    result={}
    for directory in ('lean','checks','scripts'):
        for p in (here/directory).iterdir():
            if p.is_file():
                result[p.relative_to(here)]=p.read_bytes()
    for m,p in old.items():
        require(p.read_bytes()==result[Path('lean',m+'.lean')],m+' upstream mismatch')
    require({p.stem for p in (here/'lean').glob('*.lean')}==set(modules),'unlisted module')
    return result

def prepare(src,root):
    seen={'Init'}
    declarations={}
    for m in modules:
        code=src[Path('lean',m+'.lean')].decode()
        imports=re.findall(r'^import (\S+)\s*$',code,re.M)
        require(imports and set(imports)<=seen,m+' import graph')
        require(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|run_tac|run_cmd|extern|meta|partial)\b',code),
                m+" unapproved source")
        seen.add(m)
        ns,=re.findall(r'^namespace (\S+)$',code,re.M)
        decls=re.findall(r"^(?:private )?theorem ([\w']+)\b",code,re.M)
        require(decls and len(set(decls))==len(decls),m+' declaration list')
        declarations[m]=[ns+'.'+n for n in decls]
        # The original bytes are an exact prefix. Append observation commands only.
        extra=[n for n in decls if '#print axioms '+n+'\n' not in code]
        if extra:
            code+='\nnamespace '+ns+'\n'+''.join('#print axioms '+n+'\n' for n in extra)+'end '+ns+'\n'
        (root/(m+'.lean')).write_text(code)
    for f in ('lakefile.toml','lean-toolchain'):
        (root/f).write_bytes(src[Path('lean',f)])
    return declarations

def verify_axioms(log,decls):
    found={}
    for line in log.splitlines():
        hit=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
        if not hit: continue
        name=re.sub(r'^_private\.[^.]+\.\d+\.','',hit[1])
        deps=set(hit[2].split(', ')) if hit[2] else set()
        require(deps<=allowed and name not in found,'unapproved/duplicate '+name)
        found[name]=sorted(deps)
    require(set(found)==set(decls),'axiom coverage '+str(set(found)^set(decls))[:150])
    return found

def audit(root):
    require(len(os.sched_getaffinity(0))==1 and os.nice(0)>=10,'single core nice')
    require(os.environ.get('OMP_NUM_THREADS')=='1' and 'LEAN_NUM_THREADS' not in os.environ,'thread environment')
    require(resource.getrlimit(resource.RLIMIT_AS)[0] in range(1,3221225473),'memory limit')
    require(Path(os.environ["R730XD_SLOT_DIR"],'heavy.lock.holder').is_file(),'slot')
    require('LEAN_PATH' not in os.environ,'external LEAN_PATH')
    started=now()
    protected=check()
    src=sources()
    logs=root/'logs'
    logs.mkdir()
    lib=root/'.lake/build/lib/lean'
    require(not lib.exists(),"not cold")
    lib.mkdir(parents=True)
    declarations=prepare(src,root)
    env=dict(os.environ,LEAN_PATH=str(lib))
    def run(label,cmd,expected=0,lean=False,limit=420):
        path=logs/(label+'.log')
        with path.open("xb") as out:
            cp=subprocess.run(cmd,cwd=root,env=env if lean else None,
                              stdout=out,stderr=subprocess.STDOUT,timeout=limit)
        require(cp.returncode==expected,f'{label}: exit {cp.returncode}')
        return path.read_text()
    require("version 4.36.0," in run("version",["lean","--version"]),"Lean version")
    require("4.36.0" in run("lake",["lake","--version"]),"Lake version")
    print("integer replay", flush=True)
    rep,rows,controls=checks()
    write(root/'exceptions.json',rows)
    # Two different C++ traversals of all positive charts through 16*4096.
    outputs=[]
    for name in ('factors','roots'):
        (root/(name+'.cpp')).write_bytes(src[Path('checks',name+'.cpp')])
        run(name,['g++','-std=c++17','-Wall','-Wextra','-Werror','-O1',name+'.cpp','-o',name])
        result=subprocess.run(['./'+name],cwd=root,capture_output=True,check=True,timeout=30)
        outputs.append((result.stdout,list(map(int,result.stderr.split()))))
    bits,stats=outputs[0]
    require(outputs[0]==outputs[1] and len(bits)==65537 and stats[-1]==4 and len(stats)==6,'C++ agreement')
    raw=small(with_sets=True)
    for n in range(4097):
        require(bits[n]==(n in raw["P"])+2*(n in raw["G"]),'chart replay')
        require(bits[n*16]==(n in raw["B"])+2*(n in raw["C"]),'lift replay')
    rep['cpp']={'through':65536,'nodes':stats[:-1],'depth':stats[-1],'both_levels_compared':4097}
    write(root/'integers.json',rep)
    axioms={}
    compile_time={}
    replay_time={}
    for m in modules:
        print('compile',m,flush=True)
        start=time.monotonic()
        log=run('compile_'+m,['lean','-j1','-DElab.async=false','-o',str(lib/(m+'.olean')),m+'.lean'],lean=True)
        compile_time[m]=round(time.monotonic()-start,2)
        require("warning:" not in log and "error:" not in log,'diagnostic '+m)
        axioms[m]=verify_axioms(log,declarations[m])
    write(root/'axioms.json',axioms)
    for name,key in [('Contract',None),('FailP','1784 ∈'),('FailG','1724 ∈'),('FailGuard','% 3 ≠ 0'),('FailWindow','cover 1 0 92')]:
        (root/(name+'.lean')).write_bytes(src[Path('checks',name+'.lean')])
        log=run(name,['lean','-j1','-DElab.async=false',name+'.lean'],int(bool(key)),lean=True)
        if key:
            require(key in log and log.count("error:")==1 and 'Tactic `decide` proved' in log and
                    'is false' in log and 'warning:' not in log,'wrong rejection '+name)
            controls.append(dict(name=name,diagnosis='decide proved false',needle=key))
        else:
            require(not log.strip(),'contract diagnostic')
    require(len(controls)==8,'negative controls')
    for m in modules:
        print('kernel',m,flush=True)
        start=time.monotonic()
        log=run('check_'+m,['taskset','-c','0','lake','env','leanchecker','-v',m],limit=900)
        replay_time[m]=round(time.monotonic()-start,2)
        require(('replaying '+m) in log.splitlines() and 'error' not in log.lower(),'replay '+m)
    require(check()==protected and src==sources(),'changed during replay')
    require(not Path('/proc/self/task/'+str(os.getpid())+'/children').read_text().strip(),'live child')
    peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    require(peak<3*1024*1024,'peak RSS')
    report=dict(round='r04_codex',started_utc=started,finished_utc=now(),auto_submit=False,
        all_passed=True,cold_directory=str(root.relative_to(here)),protected_files=protected,
        baseline_rechecked=True,upstream_source_copies=sorted(old),integer_checks=rep,
        lean=dict(version="4.36.0",imports="Init only",modules=modules,cold_from_source=True,
            proof_instrumentation="append #print axioms only",explicit_theorems=sum(map(len,axioms.values())),
            standard_axioms=sorted({a for group in axioms.values() for deps in group.values() for a in deps}),
            sorry=0,native_decide=0,leanchecker_command="taskset -c 0 lake env leanchecker -v <module>",
            compile_seconds=compile_time,kernel_seconds=replay_time,contract=True),
        certified=['Sun24.R04.sun23 (inclusive 0..8388608)','Sun24.R04.towers23 (arbitrary height, primitive base through 8388608)',
          'Sun24.R04.persistent29, rigidity29, counts (7 P, 29 G, overlapping)','Sun24.R04.gap48, all_pairs, sun_weight (all 48 classes)'],
        scope="bounded bases plus all tower heights and existential gap families; no universal Sun claim",
        negative_controls=controls,negative_control_count=len(controls),
        compute=dict(local_cpu=True,active_cores_per_step=1,cloud_jobs=0,children_remaining=0,
                     child_peak_rss_KiB=peak,virtual_limit_bytes=3221225472))
    write(root/'audit.json',report)
    for f in ['axioms.json','exceptions.json']:
        shutil.copyfile(root/f,here/'lead_audit'/f)
    write(here/'lead_audit/audit_r04_codex.json',report)
    print('passed',len(modules),'modules',report['lean']['explicit_theorems'],'theorems',flush=True)

if __name__=="__main__":
    root=here/'work'/('cold_'+now())
    root.mkdir()
    print(root.name,flush=True)
    try:
        audit(root)
    except Exception as error:
        write(root/'failure.json',dict(all_passed=False,error=str(error)))
        raise
