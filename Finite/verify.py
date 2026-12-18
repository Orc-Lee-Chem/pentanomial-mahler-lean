"""Independent integer-disk proof. No floating arithmetic and no external packages.
Requires the elementary count in ../Background/ROOTS.md.
Tests concerning infinite tails are conditional on the explicit error estimate.
"""
import json
from pathlib import Path
from math import isqrt
from fractions import Fraction as Q
import csv
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
BASE=Path(__file__).resolve().parent
S=10**19
R=100
@lru_cache(maxsize=None)
def scale(n):
    return S**n
def mul(p,q):
    a,b=p
    c,d=q
    return (a*c-b*d,a*d+b*c)
def power(p,n):
    if n==0: return (1,0)
    if n==1: return p
    if n%2==1: return mul(p,power(p,n-1))
    v=power(p,n//2)
    return ((v[0]+v[1])*(v[0]-v[1]),2*v[0]*v[1])

def disk(n,chi,a,b):
    # A=P(a+ib), B=P'(a+ib), where P(w)=S^(2n) F(w/S).
    z=(a,b)
    sign=1-2*chi
    u=power(z,n-2)
    v=mul(u,z)
    t=mul(v,z)
    x=mul(t,v)
    w=mul(x,z)
    zz=mul(z,z)
    c=mul(v,(zz[0]+a*S+S*S,zz[1]+b*S))
    d=mul(u,((n+1)*zz[0]+n*a*S+(n-1)*S*S,(n+1)*zz[1]+n*b*S))
    f=sign*scale(n-1)
    A=(w[0]-f*c[0]+scale(2*n), w[1]-f*c[1])
    B=(2*n*x[0]-f*d[0],2*n*x[1]-f*d[1])
    m=isqrt(a*a+b*b)
    assert m-R>S
    assert (m+1+R)*n<=(n+2)*S
    lhs=abs(A[0])+abs(A[1])+512*n*n*scale(2*n-2)*R*R
    rhs=R*max(abs(B[0]),abs(B[1]))
    assert lhs<rhs,(n,chi,a,b)
    return m-R,m+1+R,(10**6*lhs)//rhs+1

def read_disks():
    data=json.loads((BASE/'centers.json').read_text())
    numbers={}
    count=0
    count219=0
    worst=0
    for chi,n,pairs in data:
        assert type(n) is int and type(chi) is int and chi in (0,1) and 2<=n<=320 and (n,chi) not in numbers
        lo=hi=1
        used=[]
        for a,b in pairs:
            assert type(a) is int and type(b) is int and b>=0
            low,high,ratio=disk(n,chi,a,b)
            worst=max(worst,ratio)
            for y in ([b,-b] if b else [b]):
                assert all((a-c)**2+(y-d)**2>(2*R)**2 for c,d in used)
                used.append((a,y))
                lo*=low
                hi*=high
        length=2*((n-1)//6)+1 if not chi else 2*((n+2)//6)
        assert len(used)==length
        count+=length
        count219+=length*(n<=219)
        # Direct floor/ceil to a common denominator; skip large gcd operations.
        d=scale(length)
        numbers[n,chi]=(lo*10**21//d,(hi*10**21+d-1)//d)
    assert len(numbers)==638 and count219==15986 and count==34133
    print('PASS 2..219: %d disks including conjugates.' % count219)
    print('PASS 2..320: %d disks including conjugates, 638 polynomials.' % count)
    print('Worst Rouche ratio strictly below %d/1000000.' % worst)
    return numbers

def phase(key):
    n,c=key
    return (n-3*c)%6
def direction(key):
    return 1 if phase(key) in (0,4,5) else -1

def check_steps(M):
    def compare(h,limit):
        gaps=[]
        for n in range(2,limit+1):
            for chi in (0,1):
                k=(n,chi)
                j=(n+h,chi^(h==3))
                assert phase(k)==phase(j)
                if direction(k)==1:
                    delta=M[j][0]-M[k][1]
                else:
                    delta=M[k][0]-M[j][1]
                assert delta>0,(k,j)
                gaps.append((delta,n,chi))
        g,n,c=min(gaps)
        print('PASS %d strict step-%d comparisons with starts 2..%d.'%(len(gaps),h,limit))
        print('Smallest certified difference of multiplicative measures: >= %d/10^21 at n=%d chi=%d.'%(g,n,c))
    compare(6,213)
    compare(6,314)
    compare(3,317)

def check_blocks(M):
    order=[0,5,4,3,1,2]
    for width,start in [(3,10),(6,40)]:
        def good(n):
            keys=sorted([(j,c) for j in range(n,n+width) for c in (0,1)],key=lambda k:M[k][0])
            assert all(M[a][1]<M[b][0] for a,b in zip(keys,keys[1:]))
            phases=[phase(k) for k in keys]
            if n==start-1:
                assert phases==([0,5,4,1,3,2] if width==3 else [0,0,5,5,4,4,3,1,3,1,2,2])
                print('Boundary n=%d:'%n,phases)
            return phases==[p for p in order for _ in range(width//3)]
        assert all(good(n) for n in range(start,322-width))
        assert not good(start-1)
        print('PASS both families, width %d: order holds at all starts %d..%d and fails at %d.'%(width,start,321-width,start-1))
    for c,start in [(0,40),(1,37)]:
        def single(n):
            keys=sorted([(j,c) for j in range(n,n+6)],key=lambda k:M[k][0])
            assert all(M[a][1]<M[b][0] for a,b in zip(keys,keys[1:]))
            phases=[phase(k) for k in keys]
            if n==start-1:
                assert phases==[0,5,4,1,3,2]
                print('Boundary n=%d:'%n,phases)
            return phases==order
        assert all(single(n) for n in range(start,316))
        assert not single(start-1)
        print('PASS single family chi=%d width 6: starts %d..315, fails at %d.'%(c,start,start-1))
    assert M[2,1]==M[3,1]==(10**21,10**21)

def fmt(v):
    return str(v//10**21)+'.'+str(v%10**21).zfill(21)

def ranking(M):
    rows=[]
    for chi in (0,1):
        keys=sorted([k for k in M if k[1]==chi],key=lambda k:(M[k][0],k))
        for j,k in enumerate(keys[:50]):
            if j or chi==0:
                assert M[k][1] < M[keys[j+1]][0]
            rows.append([chi,j+1,k[0],phase(k),fmt(M[k][0]),fmt(M[k][1])])
        if chi==0:
            assert [n for n,c in keys[:10]]==[6,5,12,18,11,24,17,30,36,23]
        below=keys[49]
        assert all(phase(key) in (0,4,5) and key[0]<315 for key in keys[:50])
        assert all(M[n,chi][0]>M[below][1] for n in range(315,321))
        print('PASS chi=%d first 50 below 315, largest selected parameter %d.'%(chi,max(n for n,c in keys[:50])))
        print('First ten N (equal values in ascending N):',[n for n,c in keys[:10]])
    return rows

def combined(M):
    keys=sorted(M,key=lambda k:(M[k][0],k))
    assert keys[:2]==[(2,1),(3,1)] and M[2,1]==M[3,1]==(10**21,10**21)
    assert all(M[a][1]<M[b][0] for a,b in zip(keys[1:],keys[2:]))
    print('PASS 638 combined values: only equality is M(2,1)=M(3,1)=1.')
    best=keys[:50]
    assert all(phase(k) in (0,4,5) and k[0]<315 for k in best)
    assert all(M[n,c][0]>M[best[-1]][1] for n in range(315,321) for c in (0,1))
    print('Combined first ten pairs (N,chi):',best[:10])
    return [[j+1,c,n,phase((n,c)),fmt(M[n,c][0]),fmt(M[n,c][1])] for j,(n,c) in enumerate(best)]

def check_ratio(M):
    order=[0,5,4,3,1,2]
    totals=0
    for i in range(2,210):
        for j in range(i,i*1097//1000+1):
            for a in range(2):
                for b in range(2):
                    if i==j and a>=b: continue
                    u,v=(i,a),(j,b)
                    if phase(u)==phase(v): continue
                    if order.index(phase(u))>order.index(phase(v)):
                        u,v=v,u
                    assert M[u][1]<M[v][0],(u,v)
                    totals+=1
    print('PASS %d distinct-phase pairs with smaller N=2..209, larger N <= 1.097 times smaller.'%totals)
    L=Q('1.097')
    assert L**3<Q('1.15')**2 and L**5*Q('.79')**2<1
    assert min(Q('1.3715')/Q('1.15')-Q('.6314'),
               Q('.6313')/Q('1.15')-Q('.0303'),
               (Q('.4017')+Q('.0302'))/Q('1.15'),
               Q('.6099')/Q('1.15')-Q('.4616')) > Q('.06')
    assert Q('.06')>2*(Q('.57')/210+Q('5.5')/210**2)
    assert Q('.79')*(Q('.049')-Q('5.5')/210) > Q('5.5')/210-Q('.010')
    print('PASS rational margins for ratio theorem assuming coefficient boxes and 5.5 error.')
    
def rounding_failure():
    i,j=300000,329098
    assert phase((i,1))==3 and phase((j,1))==1 and i<j and 1000*j<=1097*i
    err=Q('.57')/i+Q(19,i*i)
    l=Q('.40173')-2*err-Q('.00002')
    assert l>0 and l*l>Q('.461535')**2*Q(i,j)**3
    print('PASS strict reversal at N=300000 and 329098 (both chi=1) for rounded ratio 1.097, given the estimate with 19.')

def tail():
    # Input constants are deliberately rounded outwards. For u = 3 or 6,
    # (1+u/n)^(-5/2) >= 1 - 5*u/(2*n).
    for step,N in ((3,318),(6,210)):
        for c,d in [(Q('.03'), Q('.001')),(Q('.4'),Q('.57'))]:
            margin=Q(3,2)*step*c*(N-Q(5,2)*step)-Q(5,2)*step*d-38
            assert margin>0
            print('tail margin step=%d N>=%d |C|>=%s: %s'%(step,N,c,margin))
    bound=Q('1.372')*Q(3,2)*5/210+2*Q('.57')/210+Q(38,210**2)
    assert bound < Q('.059')
    assert Q('.03')-Q('.57')/210-Q(19,210**2)>0
    print('PASS tail implications, CONDITIONAL on the stated error bound and rational coefficient boxes.')

if __name__=='__main__':
    M=read_disks()
    check_steps(M)
    check_blocks(M)
    check_ratio(M)
    rounding_failure()
    rows=ranking(M)
    together=combined(M)
    tail()
    if __import__('sys').argv[1:]==['--csv']:
        with (BASE/'top50.csv').open('w',newline='') as f:
            w=csv.writer(f)
            w.writerow(['chi','position','N','phase','M_lower','M_upper'])
            w.writerows(rows)
        with (BASE/'both50.csv').open('w',newline='') as f:
            w=csv.writer(f)
            w.writerow(['position','chi','N','phase','M_lower','M_upper'])
            w.writerows(together)
