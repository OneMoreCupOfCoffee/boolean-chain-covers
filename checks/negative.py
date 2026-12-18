"""Test the Rust checker against a well-formed export with an invalid last proof."""
import argparse, json, subprocess, tempfile, hashlib
from pathlib import Path
ap=argparse.ArgumentParser()
ap.add_argument('out',type=Path,help='successful cross-check output')
ap.add_argument('nanoda',type=Path)
args=ap.parse_args()
out=args.out.resolve()
path=out/'proof.ndjson'
def sha(file):
    with file.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
hashes=json.loads((out/'hashes.json').read_text('utf8'))
if sha(path)!=hashes[path.name]: raise ValueError('Input export changed')
with tempfile.TemporaryDirectory(dir=out) as tmp:
    bad=Path(tmp)/'bad.ndjson'
    # lean4export places the selected theorem last in a single-root export.
    with path.open('rb') as src,bad.open('wb') as dst:
        rest=max(0,path.stat().st_size-8192)
        while rest:
            block=src.read(min(rest,1024**2))
            if not block: raise EOFError
            dst.write(block)
            rest-=len(block)
        prefix,final=src.read().rstrip(b'\r\n').rsplit(b'\n',1)
        last=json.loads(final)
        thm=last['thm']
        if thm['type']==thm['value']: raise ValueError('No mutation')
        thm['value']=thm['type']
        dst.write(prefix+b'\n'+json.dumps(last,separators=(',',':')).encode('utf8')+b'\n')
    cfg=json.loads((out/'nanoda.json').read_text('utf8'))
    cfg.update(export_file_path='bad.ndjson')
    config=Path(tmp)/'invalid.json'
    config.write_text(json.dumps(cfg,indent=2),encoding='utf8')
    (Path(tmp)/cfg['pp_output_path']).touch()
    r=subprocess.run([args.nanoda.resolve(),'invalid.json'],cwd=tmp,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,encoding='utf8')
    print('Mutated last declaration, proof field replaced by the proposition. Exit',r.returncode)
    print(r.stdout[:1600])
    if r.returncode==0: raise ValueError('Invalid proof accepted')
    if 'assertion failed: self.def_eq(u, v)' not in r.stdout: raise ValueError('Unexpected failure mode')
    (out/'negative.log').write_text('Substitution of the proposition for the final proof.\n'
        +'Invalid export SHA256 '+sha(bad)+'\nExit '+str(r.returncode)+'\n'+r.stdout,encoding='utf8')
if sha(path)!=hashes[path.name]: raise ValueError('Original export changed')
print('Read the failure diagnostic for the reason for rejection.')
