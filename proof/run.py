"""Lean compiler wrapper. Requires the pinned mathlib checkout and Lean release."""
from pathlib import Path
import sys, os, subprocess, hashlib, argparse

here = Path(__file__).resolve().parent
ml = Path(os.environ['DASEF_MATHLIB']).resolve()
binary = Path(os.environ['DASEF_LEAN']).resolve()
build = ml.parent / 'ratio-olean'
revision = '5ed2965256430c3649e86755f9576b54eca72435'

def env(out):
    deps = sorted((ml/'.lake/packages').iterdir())
    return {**os.environ, 'PATH': os.pathsep.join([str(binary.parent),os.environ['PATH']]),
        'LEAN_PATH': os.pathsep.join(map(str,[out,ml/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in deps)])),
        'LEAN_NUM_THREADS':'4'}

def compile_file(source,out,strict=False,extra=()):
    source=Path(source).resolve()
    out.mkdir(exist_ok=True,parents=True)
    cmd=[str(binary),'-j4','-DwarningAsError='+('true' if strict else 'false'),*extra,
        '-o',str(out/(source.stem+'.olean')),source.name]
    return subprocess.run(cmd,cwd=source.parent,env=env(out),encoding='utf8',
         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('file',nargs='+')
    parser.add_argument('--strict',action='store_true')
    opts=parser.parse_args()
    for file in opts.file:
        src=Path(file)
        if not src.is_file(): src=here/src
        res=compile_file(src,build,opts.strict)
        print(res.stdout,end='',flush=True)
        if res.returncode: sys.exit(res.returncode)
