"""Rebuild from a pinned Lean installation and a new, isolated Mathlib checkout."""
import argparse, os, sys, subprocess, re, json, shutil, hashlib
from pathlib import Path

repo=Path(__file__).resolve().parent
proof=repo/'proof'
receipt=json.loads((proof/'audit.json').read_text(encoding='utf-8'))
deps=receipt['dependencies']
base='https://github.com/leanprover-community/mathlib4.git'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,required=True,help='New directory outside the source tree')
    parser.add_argument('--lean',type=Path,default=shutil.which('lean'),help='Path to the official Lean 4.34.0 binary')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--resume',action='store_true',help='Use existing checkouts in --work, e.g. after an interrupted transfer')
    parser.add_argument('--offline',action='store_true',help='Skip downloads and use already provisioned Mathlib in --work')
    args=parser.parse_args()
    if not args.lean: parser.error('Set --lean to the Lean executable')
    work=args.work.resolve()
    if work.is_relative_to(repo): parser.error('Use a separate directory for downloads')
    if not args.resume and not args.offline and work.exists(): parser.error('--work already exists')
    work.mkdir(parents=True,exist_ok=True)
    ml=work/'mathlib'
    lean=args.lean.resolve()
    lake=lean.with_name('lake'+lean.suffix)
    env=dict(os.environ)
    for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_TOOLCHAIN','LAKE_HOME','LAKE_PACKAGES_DIR','LEAN_OPTS','LEAN_CC','LEAN_AR']:
        env.pop(key,None)
    env.update(PATH=str(lean.parent)+os.pathsep+env['PATH'],DASEF_LEAN=str(lean),DASEF_MATHLIB=str(ml),
               MATHLIB_CACHE_DIR=str(work/'newcache'),PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1',
               LEAN_NUM_THREADS='8',GIT_TERMINAL_PROMPT='0')
    def run(*cmd,cwd=work):
        subprocess.run(cmd,cwd=cwd,env=env,check=True)
    def read(*cmd,cwd=work):
        return subprocess.check_output(cmd,cwd=cwd,env=env,encoding='utf8').strip()
    version=read(lean,'--version')
    print(version,flush=True)
    if 'version 4.34.0,' not in version or '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' not in version:
        raise ValueError('Unexpected Lean build')
    for mod,record in receipt['modules'].items():
        if hashlib.sha256((proof/(mod+'.lean')).read_bytes()).hexdigest()!=record['sha256']:
            raise ValueError('Source differs from receipt: '+mod)
    print('Source hashes matched.',flush=True)
    def fetch(folder,url,rev):
        if not (folder/'.git').exists() and not args.offline:
            folder.mkdir(parents=True,exist_ok=True)
            run('git','init','-q',cwd=folder)
            run('git','config','core.autocrlf','false',cwd=folder)
            run('git','remote','add','origin',url,cwd=folder)
        if not args.offline and subprocess.run(['git','cat-file','-e',rev+'^{commit}'],cwd=folder,env=env,stderr=subprocess.DEVNULL).returncode:
            run('git','fetch','--depth','1','origin',rev,cwd=folder)
            run('git','-c','core.autocrlf=false','checkout','-q','--detach',rev,cwd=folder)
        if read('git','rev-parse','HEAD',cwd=folder)!=rev or read('git','status','--porcelain','--untracked-files=no',cwd=folder):
            raise ValueError('Unexpected source in '+folder.name)
        print(folder.name,rev,flush=True)
    fetch(ml,base,deps['mathlib'])
    for dep in json.loads((ml/'lake-manifest.json').read_text(encoding='utf8'))['packages']:
        name=dep['name']
        if deps[name]!=dep['rev']: raise ValueError('Manifest mismatch '+name)
        fetch(ml/'.lake'/'packages'/name,dep['url'],deps[name])
    imports=sorted({m for p in proof.glob('*.lean') for m in re.findall(r'^import\s+(Mathlib\.\S+)',p.read_text(encoding='utf8'),re.M)})
    if not args.offline:
        run(lake,'exe','cache','get',*imports,cwd=ml)
    print('Checking project in a fresh temporary directory.',flush=True)
    run(sys.executable,'-B','verify.py','--replay','--jobs',str(args.jobs),cwd=proof)

if __name__=='__main__': main()
