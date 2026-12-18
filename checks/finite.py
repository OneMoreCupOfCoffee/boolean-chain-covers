"""Check the finite endpoints and the explicit family formulation from a retained build."""
import argparse, hashlib, json, os, re, shutil, subprocess
from pathlib import Path

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('work',type=Path,help='dependency directory made by reproduce.py')
ap.add_argument('lean',type=Path,help='pinned Lean executable')
ap.add_argument('build',type=Path,help='successful output of checks/rebuild.py')
ap.add_argument('out',type=Path,help='new directory')
ap.add_argument('--rust',action='store_true',help='also use the checkers built by checks/prepare.py')
a=ap.parse_args()
work,lean,build,out=map(lambda p:p.resolve(),(a.work,a.lean,a.build,a.out))
out.mkdir(parents=True)
lib=work/'mathlib'
objects=build/'objects'
target=out/'standalone'
linked=out/'linked'
target.mkdir()
linked.mkdir()
def need(ok,message):
    if not ok: raise ValueError(message)
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):return json.loads(p.read_text('utf8'))
def write(p,v):p.write_text(json.dumps(v,sort_keys=True,indent=2)+'\n',encoding='utf8')
def verify_objects():
    need({p.stem:digest(p) for p in objects.glob('*.olean')}==read(build/'objects.json'),
         'changed object set')
    need(len(read(build/'objects.json'))==369,'wrong module count')
receipt=here.parent/'proof'/'audit.json'
need(digest(receipt)=='4697d2c502139c340825730fb193a885ea1cd22d6eac672240189defbb9be15c','wrong source receipt')
for k,rec in read(receipt)['modules'].items():
    p=k+'.lean'
    need(digest(receipt.parent/p)==digest(build/'review'/'proof'/p)==rec['sha256'],'wrong Lean source '+p)
verify_objects()
need((build/'rebuild.log').read_text('utf8').splitlines()[-2:]==[
    'Kernel replay passed including Dasef.FlagLimit.explicit_ratio',
    '369 modules, 1384 public declarations. Axiom audit passed.'],'required release checks absent')
env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_'))}
env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
env['LEAN_NUM_THREADS']='4'
need('293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' in
     subprocess.check_output([lean,'--version'],env=env,encoding='utf8'),'Lean version')
libs=[lib/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in sorted((lib/'.lake/packages').iterdir()))]
def environment(*dirs):
    return dict(env,LEAN_PATH=os.pathsep.join(map(str,[*dirs,*libs])))
permitted=['propext','Classical.choice','Quot.sound']
records={}
def check(name,solo):
    cwd=target if solo else linked
    paths=environment(target) if solo else environment(linked,target,objects)
    src=name+'.lean'
    shutil.copyfile(here/src,cwd/src)
    text=(cwd/src).read_text('utf8')
    expected=[x if x.startswith('Review.') else 'Review.'+x
              for x in re.findall(r'^#print axioms (\S+)',text,re.M)]
    heads=re.findall(r'^theorem\s+([^\s({]+)',text,re.M)
    need([x.split('.')[-1] for x in heads]==[x.split('.')[-1] for x in expected],'missing audits '+src)
    need(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b',text),
         'review source manually '+src)
    proc=subprocess.run([lean,'-j4','-DwarningAsError=true','-o',name+'.olean',src],cwd=cwd,
        env=paths,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(name+'.txt')).write_text(proc.stdout,encoding='utf8')
    if proc.returncode: print(proc.stdout)
    proc.check_returncode()
    got={}
    for line in proc.stdout.splitlines():
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
        need(m is not None and sorted(m[2].split(', '))==sorted(permitted),line)
        got[m[1]]=m[2].split(', ')
    need(expected==list(got),'declaration list mismatch '+src)
    records[name]=dict(source=digest(cwd/src),theorems=got,solution_on_search_path=not solo)
    print('Checked',src,len(got),flush=True)

for name in ('Question','Unindexed','FiniteCover','FiniteRange'):check(name,True)
for name in ('Seal','FiniteBounds','WeakFlags'):check(name,False)
write(out/'audit.json',records)
names=[k for rec in records.values() for k in rec['theorems']]
need(len(set(names))==len(names)==22,'expected 18 finite and 4 earlier review theorems')
if a.rust:
    exporter=work/'exporter'/'.lake/build/bin'/('lean4export'+lean.suffix)
    checker=work/'nanoda'/'target'/'release'/('nanoda_bin'+lean.suffix)
    joined=environment(linked,target,objects)
    data=out/'review.ndjson'
    with data.open('wb') as f:
        subprocess.run([exporter,'WeakFlags','--',*names],cwd=linked,env=joined,stdout=f,check=True)
    cfg=dict(export_file_path=data.name,use_stdin=False,num_threads=6,stack_size_bytes=67108864,
             permitted_axioms=permitted,unpermitted_axiom_hard_error=True,
             nat_extension=True,string_extension=True,pp_declars=names,
             pp_to_stdout=False,pp_output_path='statements.txt',pp_options=dict(proofs=False,width=110),
             print_success_message=True)
    write(out/'nanoda.json',cfg)
    (out/'statements.txt').touch()
    result=subprocess.check_output([checker,'nanoda.json'],cwd=out,env=joined,encoding='utf8')
    need(re.fullmatch(r'Checked [1-9][0-9]+ declarations with no errors',result.strip()),result)
    printed=(out/'statements.txt').read_text('utf8')
    need(all(('theorem '+x) in printed for x in names),'missing theorem in external readback')
    write(out/'export.json',dict(result=result.strip(),bytes=data.stat().st_size,
          sha256=digest(data),exporter=digest(exporter),checker=digest(checker),declarations=names))
    print(result.strip(),flush=True)
verify_objects()
print('Supplement passed. 22 audited theorems, including the 18 additional checks.',flush=True)
