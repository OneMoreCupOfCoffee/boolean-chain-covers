"""Build pinned external checkers in dedicated directories. Review before running."""
from pathlib import Path
import argparse, os, subprocess, shutil
ap=argparse.ArgumentParser()
ap.add_argument('tools',type=Path)
ap.add_argument('lean',type=Path)
a=ap.parse_args()
here=Path(__file__).resolve().parent
tools=a.tools.resolve()
lean=a.lean.resolve()
tools.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,LEAN_NUM_THREADS='6',PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],
         GIT_TERMINAL_PROMPT='0',CARGO_HOME=str(tools/'cargo-home'))
for var in ('LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_TOOLCHAIN','LAKE_HOME','LAKE_PACKAGES_DIR'):
    env.pop(var,None)
lake=lean.with_name('lake'+lean.suffix)
def run(cwd,*cmd):
    subprocess.run(cmd,cwd=cwd,check=True,env=env)
def read(cwd,*cmd):
    return subprocess.check_output(cmd,cwd=cwd,env=env,encoding='utf8').strip()
if '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' not in read(tools,lean,'--version'):
    raise ValueError('Use the Lean 4.34.0 release')
repos={'lean4lean':('digama0/lean4lean','0048ed71e784ecb5344de3c056cc415e8564f016'),
       'exporter':('leanprover/lean4export','076e8e57707e813375e8f9da8bf989799ace9680'),
       'nanoda':('ammkrn/nanoda_lib','7aa17cf6d5aca6a298db935f5a317076db2d1e25')}
for name,(repo,rev) in repos.items():
    p=tools/name
    if not p.exists():
        p.mkdir()
        run(p,'git','init','-q')
        run(p,'git','config','core.autocrlf','false')
        run(p,'git','remote','add','origin','https://github.com/'+repo+'.git')
        run(p,'git','fetch','--depth=1','origin',rev)
        run(p,'git','checkout','--detach',rev)
    if read(p,'git','rev-parse','HEAD')!=rev or read(p,'git','status','--porcelain','--untracked-files=no'):
        raise ValueError('Unexpected tracked source in '+name)
    print(repo,rev,flush=True)
def extra(p,data):
    if p.exists() and p.read_bytes().replace(b'\r\n',b'\n')!=data.replace(b'\r\n',b'\n'):
        raise ValueError('Refusing to overwrite '+str(p))
    if not p.exists(): p.write_bytes(data)
l4=tools/'lean4lean'
extra(l4/'Driver.lean',(here/'Driver.lean').read_bytes())
extra(l4/'driver.toml',(l4/'lakefile.toml').read_bytes()+
      b'\n[[lean_exe]]\nname = "sealcheck"\nroot = "Driver"\nsupportInterpreter = true')
run(l4,lake,'-f','driver.toml','build','sealcheck')
run(tools/'exporter',lake,'build','lean4export')
run(tools/'nanoda','cargo','build','--locked','--release')
print('Checkers built.')
