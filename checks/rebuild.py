"""Rerun release verification in a new tree, retaining .oleans for cross-checking."""
import argparse, hashlib, json, os, shutil, subprocess, sys
from pathlib import Path
ap = argparse.ArgumentParser()
ap.add_argument('source', type=Path, help='source directory containing reproduce.py and proof/')
ap.add_argument('work', type=Path, help='provisioned with reproduce.py')
ap.add_argument('lean', type=Path)
ap.add_argument('dest', type=Path, help='nonexistent directory for the new build')
ap.add_argument('--jobs',type=int,default=6)
args = ap.parse_args()
dest = args.dest.resolve()
dest.mkdir(parents=True)
copy = dest / 'review'
src = args.source.resolve()
shutil.copytree(src/'proof',copy/'proof',ignore=shutil.ignore_patterns('__pycache__','*.olean*'))
shutil.copyfile(src/'reproduce.py',copy/'reproduce.py')
p = copy/'proof'/'verify.py'
raw = p.read_text('utf8')
needle = '            replay(root)\n'
if raw.count(needle)!=1:
    raise ValueError('Unexpected review release')
p.write_text(raw.replace(needle, needle +
    "            saved_objects = here.parent.parent / 'objects'\n"
    "            saved_objects.mkdir()\n"
    "            for obj in root.glob('*.olean'):\n"
    "                shutil.copyfile(obj, saved_objects / obj.name)\n"),encoding='utf8')
cmd=[sys.executable,'-B',str(copy/'reproduce.py'),'--lean',str(args.lean.resolve()),
    '--work',str(args.work.resolve()),'--offline','--jobs',str(args.jobs)]
with (dest/'rebuild.log').open('wb') as f:
    subprocess.run(cmd,cwd=copy,stdout=f,stderr=subprocess.STDOUT,check=True,
                   env=dict(os.environ,PYTHONUTF8='1'))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
mods=json.loads((src/'proof'/'audit.json').read_text('utf8'))['modules']
objects={k:sha(dest/'objects'/(k+'.olean')) for k in sorted(mods)}
if set(objects)!={p.stem for p in (dest/'objects').glob('*.olean')}:
    raise ValueError('Unexpected saved objects')
(dest/'objects.json').write_text(json.dumps(objects,indent=2)+'\n',encoding='utf8')
print('Retained',len(objects),'checked modules after successful audit and replay.')
