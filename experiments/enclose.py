"""Independent enclosure: rational arithmetic with 48 shifts and B_16.
All endpoints are Fractions. Only the decimal printer rounds."""
from fractions import Fraction as F
from math import comb,factorial as fac,isqrt
from pathlib import Path
import re
assert __debug__
def iv(x):return x if isinstance(x,tuple) else (F(x),F(x))
def add(*args):return tuple(sum(v) for v in zip(*(iv(x) for x in args)))
def prod(*args):
 a=b=F(1)
 for z in args:
  x,y=iv(z);p=[a*x,a*y,b*x,b*y];a,b=min(p),max(p)
 return a,b
def inv(x):
 a,b=iv(x)
 assert a*b>0
 return 1/b,1/a
def root(x):
 a,b=iv(x);D=10**40
 assert a>=0
 return F(isqrt((a*D*D)//1),D),F(isqrt((b*D*D)//1)+1,D)
def atan(n):
 s=sum(F((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(80))
 return s,s+F(1,161*n**161)
pi=prod(4,add(atan(2),atan(3)))
assert F('3.14159')<pi[0]<pi[1]<F('3.14160')
B=[F(1)]
for n in range(1,17):
 B.append(-sum(comb(n+1,k)*B[k] for k in range(n))/(n+1))
assert B[16]==F(-3617,510)
bmax=sum(comb(16,k)*abs(B[k]) for k in range(17))
def rising(s,m):
 y=F(1)
 for j in range(m):y*=s+j
 return y
def zeta(s,u):
 X=48+u
 def power(x,d=0):
  a=-s+d-F(1,2)
  assert a.denominator==1
  return prod(root(x),x**int(a))
 v=add(*(power(u+j) for j in range(48)),prod(power(X,1),1/(s-1)),prod(power(X),F(1,2)))
 for j in range(2,17,2):
  v=add(v,prod(B[j]/fac(j),rising(s,j-1),power(X,1-j)))
 err=prod(bmax*abs(rising(s,16))/fac(16)/(s+15),power(X,-15))[1]
 return add(v,(-err,err))
def out(x):
 a,b=x;d=10**19
 def dec(k):return ('-' if k<0 else '')+str(abs(k)//d)+'.'+str(abs(k)%d).zfill(19)
 return '['+dec((a*d)//1)+','+dec(-((-b*d)//1))+']'
alpha=root(root(3))
t=root(prod(8,pi))
vals=[]
base=Path(__file__).resolve().parents[1]
incoming=((base/'input' if (base/'input').is_dir() else base)/'Background'/'verification.log').read_text('utf8').splitlines()[1:7]
for r in range(1,7):
 u=F(r,6)
 z1,z2,z3=[zeta(F(i,2),u) for i in (-1,1,-3)]
 C=prod(t,alpha,z1)
 D=prod(t,add(prod(-1,alpha,root(3),inv(prod(16,pi)),z2),prod(-3,pi,inv(prod(4,alpha)),z3)))
 vals.append((C,D))
 print(r,out(C),out(D))
 a,b,c,d=map(F,re.findall(r'-?\d+\.\d+',incoming[r-1]))
 assert a<C[0]<C[1]<b and c<D[0]<D[1]<d
 assert C[1]-C[0]<F(1,10**18) and D[1]-D[0]<F(1,10**18)
 assert C[0]*C[1]>0 and D[0]*D[1]>0
 assert min(map(abs,C))>F('.03') and max(map(abs,D))<F('.561')
for i,j in zip([6,5,4,3,1],[5,4,3,1,2]):assert vals[i-1][0][1]<vals[j-1][0][0]
print('PASS independent intervals and all twelve signs, strict order, common bounds')
C1,D1=vals[0]
C3,D3=vals[2]
v=prod(C1,inv(C3))
low,high=F('1.09693097685'),F('1.09693097686')
assert low**3<v[0]**2<v[1]**2<high**3
offset=prod(F(2,3),add(prod(D1,inv(C1)),prod(-1,(low,high),D3,inv(C3))))
assert F('.09016482')<offset[0]<offset[1]<F('.09016483')
print("PASS lambda",low,high,"beta",out(offset))
assert D1[0]>F('.049') and D3[1]<F('-.010')
assert F(20,23)**2*F('1.097')**3<1 and F('.79')**2*F('1.097')**5<1
for i in [6,5,4,3,1,2]:
 for j in [6,5,4,3,1,2]:
  c,e=vals[i-1][0],vals[j-1][0]
  if c[1]>=e[0] or (i,j)==(3,1):continue
  assert prod(e,(F(20,23),F(1)))[0]-prod(c,(F(20,23),F(1)))[1]>F('.06')
assert F('.06')*210>2*(F('.57')+F('5.5')/210)
assert (F('.049')-F('5.5')/210)*F('.79')>F('-.010')+F('5.5')/210
print("PASS all 14 noncritical gaps, inclusive endpoint and critical correction")

# Independent recurrence from (1+2z d/dz) H, squared.
def conv(x,y):
 return [sum(x[k]*y[n-k] for k in range(n+1)) for n in range(len(x))]
m=70
d=[F((-1)**(j//2)*3**((j+1)//2),2*fac(j)) for j in range(1,m+1)]
dp=[(j+1)*v for j,v in enumerate(d)]
den=conv(d,[F(2)]+d[:-1])
num=[F(4,3)*v for v in conv(dp,dp)]
K2=[];K=[]
for j in range(m):
 K2.append((num[j]-sum(den[i]*K2[j-i] for i in range(1,j+1)))/den[0])
 K.append((K2[j]-sum(K[i]*K[j-i] for i in range(1,j)))/2 if j else F(1))
assert K2[0]==K[0]==1
H=[K[j]/(2*j+1) for j in range(m)]
assert H[0]==1 and H[1]==-F(3,8)
H2=conv(H,H)
H3=conv(H2,H)
H5=conv(H2,H3)
def major(p,L):
 return [abs(v)*F('1.31608' if p>=2*j else '1.31607')**(p-2*j) for j,v in enumerate(L)]
a,b,g=major(1,H),major(3,H3),major(5,H5)
def fall(x,k):
 v=F(1)
 for i in range(k):v*=x-i
 return abs(v)
tail=lambda p: F(5,2)*3**p*(m+3)**4*F('.525')**m
A=sum(z*fall(F(1,2)+j,3)*F('1.05')**max(j-2,0) for j,z in enumerate(a))+tail(1)
B=sum(z*fall(F(3,2)+j,3)*F('1.05')**max(j-1,0)/6 for j,z in enumerate(b))+tail(3)
C=sum(z*fall(F(5,2)+j,4)*F('1.05')**(j-1)/120 for j,z in enumerate(g) if j)+tail(5)
slope=sum(a[j]*F('1.8')**(j-1) for j in range(1,m))+3*F('.9')**m/F('.18')
assert A<F('1.5') and B<F('3.1') and C<5 and slope<F('.5')
assert a[2]<F('.064') and b[1]*F(15,24)<F('.93') and g[0]*fall(F(5,2),4)/120<F('.032')
ceil6=lambda v: -((-v*10**6)//1)
print("PASS derivative recurrence. Slope, A, B, C rounded up x10^6",*map(ceil6,(slope,A,B,C)))
for n,S,V,R,goal in [(70,'.12','.90','1.61','7.2'),(100,'.10','.86','.95','5.4'),(210,'.07','.80','.36','3.6')]:
 S,V,R,goal=map(F,[S,V,R,goal])
 assert S*S*n>=1 and (47*n+1600)<7*F('.7')**6*R*n*(n-F('2.9')**2/F('.7')**2)
 bound=F('2.3')*(F('.032')+R)+5*V*S+(F('.064')*F(15,4)*F('1.4')+F('.93')*3)/F('1.77')+S*(16*F(22,7)**3*F('1.5')/360+2*F(22,7)*F('3.1')/3)
 assert bound<goal
 print("PASS B",n,ceil6(bound),"/ 1000000")
# Rebuild the A error using rational enclosures for gamma and the spectral sum.
exp20=sum(F(20**j,fac(j)) for j in range(65))
a0=F('.32')*F(15,8)/root(pi)[0]*F('1.15')+9*10**7/pi[0]/(exp20-1)
a1=10*F(105,16)/root(pi)[0]*F('1.07')
assert a0<F('.451') and a1<40
assert a0+F('1.2')+F('1.32')*(F('6.3')*F('.02')/100+13*F('.07')**2)+F('.29')*F('14.2')*F('.07')<F('2.03')
assert F('2.03')+F(688,210)<F('5.5')
print("PASS A Fourier remainder and rational endpoint bounds")
