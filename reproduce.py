"""Run from the root of one extracted source release, with Python 3.10+."""
from pathlib import Path
import hashlib,sys,os,json,subprocess as sp,uuid,re
if not __debug__:raise SystemExit("Use Python without optimization")
base=Path(__file__).resolve().parent
os.chdir(base)
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def integrity():
 files={}
 for line in Path('SHA256SUMS.txt').read_text('utf8').splitlines():
  h,f=line.split('  ',1)
  assert (base/f).resolve().is_relative_to(base) and f not in files and sha(f)==h,f
  files[f]=h
 print("PASS SHA-256",len(files),flush=True)
def finite():
 for name in ['Background','CheckA','CheckB','ET','Finite']:
  path=Path(name)
  if not path.is_dir():continue
  args=[sys.executable,'-I','verify.py']
  if name=='Finite':
   # Generate in a new directory so the supplied CSV files remain untouched.
   path=base/'.replay'/str(uuid.uuid4())
   path.mkdir(parents=True)
   for f in ['verify.py','centers.json']:(path/f).write_bytes((base/name/f).read_bytes())
   args.append('--csv')
  result=sp.check_output(args,cwd=path)
  assert result.splitlines()==(base/name/'verification.log').read_bytes().splitlines(),name
  if name=='Finite':
   for f in ['top50.csv','both50.csv']:
    assert (path/f).read_bytes()==(base/name/f).read_bytes(),f
  print('PASS',name,flush=True)
 for f in ['enclose','refine']:
  script=Path('experiments',f+'.py')
  if script.exists():sp.run([sys.executable,'-I',script],check=True)
def formal(fresh):
 d=json.loads(Path('audit/inventory.json').read_bytes())
 info=sp.check_output(['lean','--version'],text=True)
 assert '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in info
 out=base/'.replay'/str(uuid.uuid4())
 out.mkdir(parents=True)
 deps=[str(Path(s).resolve()) for s in os.environ.get('LEAN_PATH','').split(os.pathsep) if s]
 os.environ['LEAN_PATH']=os.pathsep.join([str(out)]+deps)
 os.environ['LEAN_NUM_THREADS']='1'
 flags=['lean','-j1','-DwarningAsError=true','-DautoImplicit=false']
 for m in d['order']:
  f=Path('lean',m+'.lean')
  assert sha(f)==d['modules'][m]['sha256']
  sp.run(flags+['-o',out/(m+'.olean'),f.name],cwd='lean',check=True)
  sp.run(['leanchecker','-v',m],cwd='lean',check=True)
 raw=sp.check_output(flags+['Audit.lean'],cwd='lean')
 (out/'audit.txt').write_bytes(raw)
 text=raw.decode('utf8')
 for n,allowed in d['axioms'].items():
  term=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",text)
  if term:actual=[v.strip() for v in term[1].split(',')]
  else:
   assert "'"+n+"' does not depend on any axioms" in text,n
   actual=[]
  assert set(actual)==set(allowed)<={'propext','Quot.sound','Classical.choice'},n
 if fresh:
  for m in re.findall(r'^import (\S+)',Path('lean/Audit.lean').read_text('utf8'),re.M):
   sp.run(['leanchecker','--fresh','-v',m],cwd='lean',check=True)
 print("PASS formal",len(d['axioms']),"recorded declarations")
if __name__=='__main__':
 integrity()
 choice=sys.argv[1:] or ['check']
 assert choice in [['check'],['finite'],['lean'],['fresh']]
 if choice==['finite']:finite()
 if choice[0] in ['lean','fresh']:formal(choice==['fresh'])
