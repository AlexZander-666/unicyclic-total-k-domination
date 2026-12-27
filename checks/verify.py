"""Build just the original Lean modules serially, then audit and replay them."""
from pathlib import Path
import os, subprocess as sp, re, json, sys, time
from hashlib import sha256
base=Path(__file__).resolve().parents[1]
os.chdir(base/'lean')
os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
modules='Core61 GSpec Reduce61 Graph61 Cycle61 Bridge61 Orbit61 Lift61 Finish61 Final61 Original61 Cover61 Probe61'.split()
assert set(modules)=={f.stem for f in Path().glob('*.lean')}
lib=Path('.lake/build/lib/lean')
assert not lib.exists(), "Start in a fresh project checkout with the dependencies ready."
def call(cmd,stdin=None,show=True):
    print('$',' '.join(map(str,cmd)),flush=True)
    t=time.monotonic()
    p=sp.run(cmd,text=True,input=stdin,stdout=sp.PIPE,stderr=sp.STDOUT)
    if show or p.returncode: print(p.stdout,end='',flush=True)
    print('exit',p.returncode,'seconds',round(time.monotonic()-t,3),flush=True)
    p.check_returncode()
    return p.stdout
def audit(text,names):
    reports=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",text,re.M)
    assert len(names)==len(reports) and set(names)=={a for a,b in reports}, (names,reports)
    for a,b in reports:
        assert {v.strip() for v in b.split(',') if v.strip()} <= {'propext','Classical.choice','Quot.sound'}, a
def main():
    if not __debug__: raise RuntimeError('Enable assertions.')
    for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
        git=['git','--no-optional-locks','-C','.lake/packages/'+p['name']]
        assert call(git+['rev-parse','HEAD']).strip()==p['rev']
        assert call(git+['status','--porcelain','-uno']).strip()==''
    lib.mkdir(parents=True)
    lake=call(['lake','env','printenv','LEAN_PATH'],show=False).strip().splitlines()[-1]
    os.environ['LEAN_PATH']=str(lib.resolve())+os.pathsep+lake
    call(['lean','--version'])
    call(['lake','--version'])
    out=Path('../evidence')
    out.mkdir(exist_ok=True)
    for module in modules:
        f=Path(module+'.lean')
        print(sha256(f.read_bytes()).hexdigest(),f,flush=True)
        call(['lean','-j1','-DwarningAsError=true','-o',str(lib/(module+'.olean')),str(f)])
        # Check private helpers inside the same module context without changing source files.
        src=f.read_text()
        priv=['Uni61.'+s for s in re.findall(r'^private (?:theorem|def|structure) (\w+)',src,re.M)]
        if priv:
            checks=''.join(f'#check @{n}\n#print axioms {n}\n' for n in priv)
            audit(call(['lean','-j1','-DwarningAsError=true','--stdin'],src+'\n'+checks),['_private._stdin.0.'+n for n in priv])
    checks=Path('../checks/audit.txt').read_text()
    report=call(['lean','-j1','-DwarningAsError=true','--stdin'],checks)
    names=re.findall(r'^#print axioms (\S+)',checks,re.M)
    audit(report,names)
    assert 'Uni61.unicyclic' in names
    (out/'types.log').write_text(report)
    with (out/'kernel.log').open('w') as log:
        for m in modules:
            text=call(['leanchecker','--verbose',m],show=False)
            assert m in text, text
            log.write('leanchecker --verbose '+m+'\n'+text+'\nexit 0\n')
    print('PASS',len(modules),'modules,',len(names),'public declarations')
if __name__=='__main__':main()
