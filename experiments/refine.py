"""A second checker. The second pass uses the logarithmic derivative, no Taylor bound."""
from pathlib import Path
from math import isqrt,prod
from fractions import Fraction as Q
import csv,json
assert __debug__
base=Path(__file__).resolve().parent
if (base.parent/'input').is_dir(): base=base.parent/'input'/'Finite'
else: base=base.parent/'Finite'
S=10**19
D=10**8
r=1024
W=10**21
def ml(p,q):
 x,y=p
 a,b=q
 return x*a-y*b,x*b+y*a
def power(z,n):
 x=(1,0)
 for k in bin(n)[2:]:
  x=ml(x,x)
  if k=='1':x=ml(x,z)
 return x
def plus(*z):return tuple(map(sum,zip(*z)))
def sc(a,z):return a*z[0],a*z[1]
def sq(z):return z[0]**2+z[1]**2
def ev(n,c,z,s):
 # Five sparse monomials, and derivative times z. Homogeneous scale s^(2n).
 v=power(z,n-1)
 u=ml(z,v)
 w=ml(z,u)
 y=ml(u,u)
 p=sc((2*c-1)*s**(n+1),v)
 q=sc((2*c-1)*s**n,u)
 b=sc((2*c-1)*s**(n-1),w)
 return plus((s**(2*n),0),p,q,b,y),plus(sc(n-1,p),sc(n,q),sc(n+1,b),sc(2*n,y))
def inside(n,c,z):
 f,g=ev(n,c,z,S)
 shift=tuple(D*u//sq(g) for u in ml(ml(z,f),(g[0],-g[1])))
 z1=plus(sc(D,z),sc(-1,shift))
 assert sq(shift)<(100*D-r)**2 and sq(z1)>(S*D+r)**2
 a,b=ev(n,c,z1,S*D)
 assert (2*n)**2*sq(z1)*sq(a)<r*r*sq(b)
 m=isqrt(sq(z))
 assert m-100>S
 return m-100,m+101
M={}
count=0
for c,n,data in json.loads((base/'centers.json').read_text()):
 assert type(c)==type(n)==int and c in (0,1) and 2<=n<=320 and (n,c) not in M
 disks=[]
 limits=[]
 for a,b in data:
  assert type(a)==type(b)==int and b>=0
  l=inside(n,c,(a,b))
  for j in [b,-b] if b else [b]:
   assert all((u-a)**2+(v-j)**2>40000 for u,v in disks)
   disks.append((a,j))
   limits.append(l)
 assert len(disks)==len([k for k in range(-n,n+1) if (k-c)%2==0 and 3*abs(k)<n])
 count+=len(disks)
 den=S**len(disks)
 M[n,c]=tuple((W*prod(v[i] for v in limits)+i*(den-1))//den for i in [0,1])
assert count==34133 and len(M)==638
print("PASS Newton refinement strictly inside every original disk, log derivative, exterior, disjoint, cardinality",count,flush=True)
ph=lambda k:(k[0]+3*k[1])%6
order=[0,5,4,3,1,2]
def gap(a,b):return M[b][0]-M[a][1]
def sort(L):
 a=sorted(L,key=lambda k:(M[k][1],k))
 for i,j in zip(a,a[1:]):
  assert gap(i,j)>0 or (i==(2,1) and j==(3,1) and M[i]==M[j]==(W,W))
 return a
for h in (3,6):
 g=[]
 for n,c in M:
  if n+h>320:continue
  i,j=(n,c),(n+h,c^(h%2))
  assert ph(i)==ph(j)
  g.append((gap(i,j) if ph(i) in [0,4,5] else gap(j,i),i))
 assert min(g)[0]>0
 print("PASS step",h,len(g),"minimum gap *10^21",min(g))
for cs,w,start,fail in [([0,1],3,10,'054132'),([0,1],6,40,'005544313122'),([0],6,40,'054132'),([1],6,37,'054132')]:
 for n in range(start-1,322-w):
  a=sort((j,c) for j in range(n,n+w) for c in cs)
  code=''.join(str(ph(k)) for k in a)
  assert code==(fail if n<start else ''.join(str(v)*(len(a)//6) for v in order))
 print("PASS window",cs,w,start,"predecessor",fail)
seq=sort(M)
for name in ['top50','both50']:
 rows=list(csv.DictReader((base/(name+'.csv')).open()))
 assert len(rows)==(50 if name=='both50' else 100)
 for cs in ([[0],[1]] if name=='top50' else [[0,1]]):
  ks=[k for k in seq if k[1] in cs][:50]
  sub=[row for row in rows if int(row['chi']) in cs]
  assert len(sub)==50
  for i,(k,row) in enumerate(zip(ks,sub),1):
   assert (i,k[1],k[0],ph(k))==tuple(int(row[t]) for t in ['position','chi','N','phase'])
   assert tuple(Q(row[t])*W for t in ['M_lower','M_upper'])==M[k]
   assert k[0]<315 and ph(k) in [0,4,5]
  assert min(gap(ks[-1],(n,c)) for n in range(315,321) for c in cs)>0
  print("PASS top 50 and six tail anchors",cs,ks[-1])
p=0
for x in M:
 for y in M:
  if ph(x)==ph(y) or order.index(ph(x))>order.index(ph(y)):continue
  i,j=sorted([x[0],y[0]])
  if i<=209 and 1000*j<=1097*i:
   assert gap(x,y)>0
   p+=1
assert p==7090
print("PASS all distinct-phase pairs",p)
i,j=300000,329098
assert ph((i,1))==3 and ph((j,1))==1 and i<j and 1000*j<1097*i
v=Q('0.40173')-2*(Q('0.57')/i+Q(19,i*i))-Q('0.00002')
assert v>0 and (v/Q('0.461535'))**2>Q(i,j)**3
print("PASS 1.097 failure, conditional on the stated analytic bounds")
