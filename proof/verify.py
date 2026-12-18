"""Clean proof audit. Run from any folder with Python 3.11 and the pinned dependencies."""
from pathlib import Path
from run import binary, ml, here, revision, compile_file
import re,os,subprocess,hashlib,argparse,tempfile,json,shutil,sys
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

def command(*args, cwd=None):
    return subprocess.check_output(args,cwd=cwd,encoding="utf8").strip()

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def proof_info(p):
    src=p.read_text('utf8')
    # Conservative text guard alongside compiler axiom reports.
    code=re.sub(r'/\-.*?\-/|--[^\n]*','',src,flags=re.S)
    if re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd)\b|set_option\s+(?:debug|autoImplicit|warningAsError|linter\.)',code):
        raise ValueError('Review disallowed code in '+str(p))
    public=re.findall(r"^(?:@\[.*?\]\s+)?(?:theorem|lemma)\s+([^\s({:]+)",code,re.M)
    audited=re.findall(r'^#print axioms\s+(\S+)',code,re.M)
    if not public or sorted(x.split('.')[-1] for x in audited)!=sorted(x.split('.')[-1] for x in public):
        raise ValueError(f'{p.name}: declarations {public} vs axiom list {audited}')
    return public, set(re.findall(r'^import\s+(\S+)',code,re.M))

allowed={'propext','Classical.choice','Quot.sound'}

def check(p,out,expected):
    reply=compile_file(p,out,strict=True)
    if reply.returncode:
        raise ValueError(p.name+'\n'+reply.stdout[:6000])
    actual={}
    for s in reply.stdout.splitlines():
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",s)
        if not m:
            if s.strip(): raise ValueError(p.name+': unexpected compiler output '+s)
            continue
        name=m[1]
        axs=sorted((m[2] or '').split(', ')) if m[2] else []
        if set(axs)-allowed: raise ValueError(name+' depends on '+str(axs))
        if name in actual: raise ValueError('Duplicate '+name)
        actual[name]=axs
    if sorted(n.split('.')[-1] for n in actual)!=sorted(n.split('.')[-1] for n in expected):
        raise ValueError(p.name+': compiler theorem list inconsistent with source')
    print('Checked',p.name,len(actual),flush=True)
    return dict(sha256=digest(p),declarations=actual)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true',help='Write a new receipt after all checks pass.')
    ap.add_argument('--jobs',type=int,default=4)
    ap.add_argument('--list',action='store_true',help='Check the declaration lists and print the import graph only.')
    ap.add_argument('--queue',type=Path,help='Allow a rolling build while other sources are in progress. '
        'List ready module names one per line. A line containing FINISH schedules all remaining sources. '
        'The final receipt always requires an exact hash match against the entire source folder.')
    ap.add_argument('--replay',action='store_true',help='Additionally replay all local constants into an environment containing only library imports.')
    opts=ap.parse_args()
    if opts.queue and opts.list: ap.error('Use --list without --queue.')
    lean=command(binary,'--version')
    if 'version 4.34.0,' not in lean or '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' not in lean:
        raise ValueError(lean)
    deps={}
    for dep in [{'name':'mathlib','rev':revision},*json.loads((ml/'lake-manifest.json').read_text('utf8'))['packages']]:
        name=dep['name']
        path=ml if name=='mathlib' else ml/'.lake/packages'/name
        deps[name]=command('git','rev-parse','HEAD',cwd=path)
        if dep['rev']!=deps[name] or command('git','status','--porcelain','--untracked-files=no',cwd=path):
            raise ValueError('Dependency has wrong revision or tracked edits: '+name)
    receipt=dict(lean=lean,dependencies=deps,modules={})
    with tempfile.TemporaryDirectory(prefix='ratio-lean-') as tmp:
        root=Path(tmp)
        done=receipt['modules']
        source={}
        info={}
        needs={}
        def add_sources():
            new=set()
            if opts.queue:
                import time
                while True:
                    queued=set(opts.queue.read_text('utf8').splitlines())
                    if 'FINISH' in queued or queued-source.keys(): break
                    time.sleep(2)
            for p in here.glob('*.lean'):
                if p.stem in source: continue
                if opts.queue and 'FINISH' not in queued and p.stem not in queued: continue
                k=p.stem
                source[k]=Path(shutil.copyfile(p,root/p.name))
                info[k]=proof_info(source[k])
                needs[k]={i for i in info[k][1] if not i.startswith('Mathlib.')}
                new.add(k)
            return new
        pending=add_sources()
        if opts.list:
            for k in sorted(needs): print(k,len(info[k][0]),sorted(needs[k]))
            return
        with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
            active={}
            while active or pending:
                ready=sorted({k for k in pending if needs[k]<=done.keys()},key=lambda k:(-sum(k in v for v in needs.values()),k))
                for k in ready[:opts.jobs-len(active)]:
                    pending.remove(k)
                    active[pool.submit(check,source[k],root,info[k][0])]=k
                if not active: raise ValueError('Missing or cyclic dependencies '+str(pending))
                completed,_=wait(active,return_when=FIRST_COMPLETED)
                for f in completed:
                    done[active.pop(f)]=f.result()
                if not active and not pending: pending.update(add_sources())
        if opts.queue and 'FINISH' not in opts.queue.read_text('utf8').splitlines():
            raise ValueError('Rolling check ended before the final pass.')
        if {p.stem:digest(p) for p in here.glob('*.lean')}!={k:v['sha256'] for k,v in done.items()}:
            raise ValueError('Sources changed during audit. Repeat.')
        if opts.replay:
            from replay import replay
            replay(root)
    checkfile=here/'audit.json'
    if opts.write:
        stage=here/'audit.json.tmp'
        stage.write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n',encoding='utf8',newline='\n')
        stage.replace(checkfile)
    else:
        saved=json.loads(checkfile.read_text('utf8'))
        if saved['modules']!=done or saved['dependencies']!=deps:
            raise ValueError('Source or declaration evidence differs from the stored receipt.')
    print(len(done),'modules,',sum(len(v['declarations']) for v in done.values()),'public declarations. Axiom audit passed.')
if __name__=='__main__': main()
