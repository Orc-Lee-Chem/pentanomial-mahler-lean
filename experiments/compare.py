"""Local read-only cross-reference. The database is external, never needed for the proofs."""
from pathlib import Path
import hashlib
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
root=Path(__file__).resolve().parents[1]
import re,sys
from fractions import Fraction as Q
assert __debug__
if len(sys.argv)!=2: raise SystemExit("Supply the local path of AllSmallMeasures_200.txt")
db=Path(sys.argv[1])
link='https://raw.githubusercontent.com/mossinghoff/Mahler-Measure-Database/main/AllSmallMeasures_200.txt'
def div(f,g):
 assert g[-1]==1
 if len(f)<len(g):return None
 a=f.copy();b=[0]*(len(f)-len(g)+1)
 for i in reversed(range(len(b))):
  b[i]=a[i+len(g)-1]
  if b[i]:
   for k,x in enumerate(g):
    a[i+k]-=b[i]*x
 if any(a):return None
 return b
def mul(f,g):
 h=[0]*(len(f)+len(g)-1)
 for i,x in enumerate(f):
  if x:
   for j,y in enumerate(g):h[i+j]+=x*y
 return h
phi={}
for m in range(1,301):
 g=[-1]+[0]*(m-1)+[1]
 for k,p in phi.items():
  if m%k==0:g=div(g,p)
 assert g
 phi[m]=g
lookup={}
for i,line in enumerate(db.read_text('utf8').splitlines(),1):
 if not re.match(r'^\s*\d+\s+1\.\d+\s+\d+\s+',line):continue
 d,t,v,*l=line.split();d=int(d);v=int(v);l=list(map(int,l))
 assert len(l)==d//2+1
 f=l+l[-2::-1]
 for sign in (-1,1):
  key=tuple(a*sign**j for j,a in enumerate(f))
  lookup[key]=(i,d,t,v,sign)

import csv
assert sha(db)=='797a2b294bd36403bf5fd814922ec9b3e3f20c24096b2ae1281b416029470b9b'
def match(r):
 n=int(r['N']);c=int(r['chi'])
 f=[int(i in (0,2*n))+(2*c-1)*int(abs(i-n)<=1) for i in range(2*n+1)]
 h=f.copy();fac=[]
 for m,g in phi.items():
  while True:
   a=div(h,g)
   if a is None:break
   h=a;fac.append(m)
 z=h.copy()
 for m in fac:z=mul(z,phi[m])
 assert z==f
 item=dict(chi=c,n=n,rank=int(r['position']),removed=fac,degree=len(h)-1)
 if tuple(h) in lookup:
  i,d,t,v,sign=lookup[tuple(h)]
  e=Q(1,10**len(t.split('.')[1]))
  assert Q(r['M_lower'])-e<Q(t)<Q(r['M_upper'])+e
  assert v==(2*((n+2)//6) if c else 1+2*((n-1)//6))
  item.update(line=i,argument_sign=sign,outer=v,status='coefficient_match')
 elif h==[1]:
  assert Q(r['M_lower'])==Q(r['M_upper'])==1
  item.update(status='cyclotomic')
 elif len(h)>201:item.update(status='residual_above_200')
 else:item.update(status='unmatched')
 return item
import collections
data={}
for csvfile in ('top50','both50'):
 rows=list(csv.DictReader((root/'Finite'/(csvfile+'.csv')).open()))
 for g in ([0,1] if csvfile=='top50' else ['joint']):
  records=[match(x) for x in rows if g=='joint' or int(x['chi'])==g]
  assert len(records)==50
  counts=dict(collections.Counter(r['status'] for r in records))
  print(g,counts,[(r['n'],r['degree']) for r in records if r['status']=='unmatched'])
  data[g]=dict(summary=counts,records=records)
assert data[0]['summary']==dict(coefficient_match=34,residual_above_200=16)
assert data[1]['summary']==dict(coefficient_match=34,residual_above_200=14,cyclotomic=2)
assert data['joint']['summary']==dict(coefficient_match=48,cyclotomic=2)
