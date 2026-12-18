"""Outward rational intervals for the first two asymptotic coefficients.
Only Python's standard library. See PROOF.md for the analytic steps.
No use of floating point in any decision.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")

class I:
    def __init__(self, lo, hi=None):
        self.lo=Q(lo)
        self.hi=Q(lo if hi is None else hi)
        assert self.lo<=self.hi
    def __add__(self,other):
        b=as_i(other)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,other):
        return self+(-as_i(other))
    def __rsub__(self,other):
        return as_i(other)+(-self)
    def __mul__(self,other):
        b=as_i(other)
        ab=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return I(min(ab),max(ab))
    __rmul__=__mul__
    def inv(self):
        assert self.lo*self.hi>0
        return I(1/self.hi,1/self.lo)
    def __truediv__(self,other):
        return self*as_i(other).inv()
    def __rtruediv__(self,other):
        return as_i(other)*self.inv()
    def sqrt(self):
        assert self.lo>=0
        M=10**33
        def lower(x):
            return isqrt(x.numerator*M*M//x.denominator)
        l=Q(lower(self.lo),M)
        u=Q(lower(self.hi)+1,M)
        assert l*l<=self.lo<=self.hi<u*u
        return I(l,u)
    def decimal_box(self,n):
        scale=10**n
        a=self.lo*scale
        b=self.hi*scale
        l=a.numerator//a.denominator
        u=-((-b.numerator)//b.denominator)
        def fmt(x):
            return ('-' if x<0 else '')+str(abs(x)//scale)+'.'+str(abs(x)%scale).zfill(n)
        assert u-l<=1
        return '['+fmt(l)+', '+fmt(u)+']'

def as_i(x):
    return x if isinstance(x,I) else I(x)

def atan(x):
    assert 0<x<1
    s=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(24))
    return I(s,s+x**49/49)

pi=16*atan(Q(1,5))-4*atan(Q(1,239))
assert 3<pi.lo<pi.hi<Q(22,7)
rt3=I(3).sqrt()
alpha=rt3.sqrt()

def half_power(x,v):
    """x^v where v is an odd multiple of 1/2."""
    assert isinstance(x,Q) and x>0 and v.denominator==2
    return I(x).sqrt() * x**(v.numerator//2)

def rising(s,n):
    r=Q(1)
    for k in range(n):
        r*=s+k
    return r

def hz(s,u):
    """Euler-Maclaurin for Hurwitz zeta(s,u), explicit B_8 remainder."""
    assert s in (Q(-3,2),Q(-1,2),Q(1,2)) and 0<u<=1
    K=256
    X=K+u
    S=sum(half_power(j+u,-s) for j in range(K))
    S+=half_power(X,1-s)/(s-1)+half_power(X,-s)/2
    for m,b in enumerate((Q(1,6),Q(-1,30),Q(1,42),Q(-1,30)),1):
        S+=b*rising(s,2*m-1)*half_power(X,1-s-2*m)/factorial(2*m)
    # |B8(t)| < 13 on [0,1] by summing absolute coefficients.
    assert 1+4+Q(14,3)+Q(7,3)+Q(2,3)+Q(1,30)<13
    err=13*abs(rising(s,8))*half_power(X,-s-7)/(factorial(8)*(s+7))
    return S+I(-err.hi,err.hi)

def verify():
    Cs={}
    Ds={}
    print('r C_r D_r (closed outward intervals)')
    for r in range(1,7):
        u=Q(r,6)
        c=2*(2*pi).sqrt()*alpha*hz(Q(-1,2),u)
        d=2*(2*pi).sqrt()*(-alpha*rt3/(16*pi)*hz(Q(1,2),u)
                           -3*pi/(4*alpha)*hz(Q(-3,2),u))
        assert c.lo*c.hi>0 and d.lo*d.hi>0
        Cs[r]=c
        Ds[r]=d
        print(r,c.decimal_box(10),d.decimal_box(10))
    order=[6,5,4,3,1,2]
    for i,j in zip(order,order[1:]):
        assert Cs[i].hi<Cs[j].lo
    assert Cs[4].hi<0<Cs[3].lo
    assert all(Ds[i].lo>0 for i in [1,2,5,6])
    assert all(Ds[i].hi<0 for i in [3,4])
    print('PASS literal coefficient signs, strict ordering and nonzero next terms.')
    low,high=Q('1.09693097685'),Q('1.09693097686')
    assert low**3<(Cs[1].lo/Cs[3].hi)**2<(Cs[1].hi/Cs[3].lo)**2<high**3
    beta=Q(2,3)*(Ds[1]/Cs[1]-I(low,high)*Ds[3]/Cs[3])
    assert Q('.09016482')<beta.lo<=beta.hi<Q('.09016483')
    print('PASS 1.09693097685 < lambda < 1.09693097686 and .09016482 < beta < .09016483.')
    print('No finite lower cutoff on N is asserted by this coefficient check.')

if __name__=='__main__':
    verify()
