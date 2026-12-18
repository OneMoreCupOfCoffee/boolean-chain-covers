"""Check a standalone target, then its proof via two additional implementations."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ap=argparse.ArgumentParser()
ap.add_argument('work',type=Path,help='provisioned Mathlib and checker checkouts')
ap.add_argument('lean',type=Path)
ap.add_argument('build',type=Path,help='successful rebuild.py output')
ap.add_argument('out',type=Path,help='new directory')
ap.add_argument('--tools',type=Path,help='separate directory containing checker checkouts')
args=ap.parse_args()
here=Path(__file__).resolve().parent
work,lean,build,out=[p.resolve() for p in (args.work,args.lean,args.build,args.out)]
tools=(args.tools or work).resolve()
exe='.exe' if os.name=='nt' else ''
nanoda=tools/'nanoda'/'target'/'release'/('nanoda_bin'+exe)
exporter=tools/'exporter'/'.lake'/'build'/'bin'/('lean4export'+exe)
driver=tools/'lean4lean'/'.lake'/'build'/'bin'/('sealcheck'+exe)
ml=work/'mathlib'
objs=build/'objects'
out.mkdir(parents=True)
question=out/'target'
question.mkdir()
proof=out/'linked'
proof.mkdir()
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def require(b,msg):
    if not b: raise ValueError(msg)
def dump(name,v):
    (out/name).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n',encoding='utf8')
def checked_run(cmd,env,cwd,log):
    with (out/log).open('wb') as f:
        result=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
    output=(out/log).read_text(encoding='utf8')
    print(output[:1500],flush=True)
    result.check_returncode()
    return output
versions={'lean4lean':'0048ed71e784ecb5344de3c056cc415e8564f016',
          'exporter':'076e8e57707e813375e8f9da8bf989799ace9680',
          'nanoda':'7aa17cf6d5aca6a298db935f5a317076db2d1e25'}
for name,rev in versions.items():
    def git(*cmd):
        return subprocess.check_output(['git',*cmd],cwd=tools/name,encoding='utf8').strip()
    require(git('rev-parse','HEAD')==rev and not git('status','--porcelain','--untracked-files=no'),name)
require(sha(tools/'lean4lean'/'Driver.lean')==sha(here/'Driver.lean'),'driver mismatch')
dump('tools.json',{'revisions':versions,'binaries':{p.name:sha(p) for p in (lean,exporter,driver,nanoda)},
    'source':{p.name:sha(p) for p in (here/'Question.lean',here/'Unindexed.lean',here/'Seal.lean',here/'Driver.lean')}})
manifest=json.loads((build/'objects.json').read_text('utf8'))
audit=build/'review'/'proof'/'audit.json'
require(sha(audit)=='4697d2c502139c340825730fb193a885ea1cd22d6eac672240189defbb9be15c','unexpected review version')
report=(build/'rebuild.log').read_text('utf8').splitlines()
require(report[-2:]==['Kernel replay passed including Dasef.FlagLimit.explicit_ratio',
                     '369 modules, 1384 public declarations. Axiom audit passed.'],'missing audit results')
expected=json.loads(audit.read_text('utf8'))['modules']
require(all(sha(audit.parent/(n+'.lean'))==entry['sha256'] for n,entry in expected.items()),
        'source hash mismatch')
require(len(manifest)==369 and manifest.keys()==expected.keys(),'object list')
def check_objects():
    require({p.stem:sha(p) for p in objs.glob('*.olean')}==manifest,'object hash mismatch')
check_objects()
base={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_'))}
base['PATH']=str(lean.parent)+os.pathsep+base['PATH']
base['LEAN_NUM_THREADS']='6'
lib=[ml/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in sorted((ml/'.lake/packages').iterdir()))]
def env(*roots):
    return dict(base,LEAN_PATH=os.pathsep.join(map(str,[*roots,*lib])))
def compile_one(name,cwd,environment):
    shutil.copyfile(here/(name+'.lean'),cwd/(name+'.lean'))
    return checked_run([lean,'-j4','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                        environment,cwd,name+'.log')
compile_one('Question',question,env(question))
unindexed=compile_one('Unindexed',question,env(question))
require(len(unindexed.splitlines())==3 and all(
    line.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]')
    for line in unindexed.splitlines()),'unexpected equivalence axioms')
print('Question and Unindexed compiled against Mathlib alone.',flush=True)
joined=env(proof,question,objs)
seal=compile_one('Seal',proof,joined)
axs=['propext','Classical.choice','Quot.sound']
m=re.fullmatch(r"'Review.certified' depends on axioms: \[([^\]]+)\]",seal.strip())
require(m and sorted(m[1].split(', '))==sorted(axs),'unexpected axiom list')
def fresh():
    result=checked_run([driver],joined,proof,'lean4lean.log')
    require(re.fullmatch(r'Review.certified, fresh replay, [1-9][0-9]+ additions',result.strip()),'fresh replay')
def rust():
    with (out/'proof.ndjson').open('wb') as f, (out/'export.log').open('wb') as log:
        subprocess.run([exporter,'Seal','--','Review.certified'],stdout=f,stderr=log,
                       cwd=proof,env=joined,check=True)
    print('Exported', (out/'proof.ndjson').stat().st_size,'bytes.',flush=True)
    names=['Review.coverSize','Review.largestLayer','Review.question',
           'Review.unindexedSize','Review.unindexedQuestion','Review.coverage_iff',
           'Dasef.FlagLimit.explicit_ratio','Review.certified']
    cfg=dict(export_file_path='proof.ndjson',use_stdin=False,num_threads=6,
             stack_size_bytes=67108864,permitted_axioms=axs,unpermitted_axiom_hard_error=True,
             nat_extension=True,string_extension=True,pp_declars=names,
             pp_to_stdout=False,pp_output_path='readback.txt',
             pp_options=dict(proofs=False,width=110),print_success_message=True)
    dump('nanoda.json',cfg)
    (out/'readback.txt').touch()
    result=checked_run([nanoda,'nanoda.json'],joined,out,'nanoda.log')
    require(re.fullmatch(r'Checked [1-9][0-9]+ declarations with no errors',result.strip()),'nanoda report')
    readback=(out/'readback.txt').read_text('utf8')
    require(all(name in readback for name in names),'missing target in external readback')
with ThreadPoolExecutor(2) as pool:
    results=[pool.submit(f) for f in (rust,fresh)]
    for result in results: result.result()
check_objects()
dump('hashes.json',{p.name:sha(p) for p in out.iterdir() if p.is_file()})
print('Cross-check passed.',flush=True)
