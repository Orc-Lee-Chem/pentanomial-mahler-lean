"""Fixed-endpoint Lagrange inversion certificate. Python 3.10+, standard library.
All assertions use exact integers or rationals. Read PROOF.md for the analysis.
"""
from fractions import Fraction as Q
from math import comb, factorial
if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
n=70
def mul(x,y):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(n)]
def g(j):
    return Q((-1)**(j//2)*3**((j+1)//2),2*factorial(j)) if j>0 else Q(0)

def coefficients():
    # d(z)=cos(pi/3 - sqrt(3)*z)-1/2
    # G(s) = 3^(1/4)*H(s/sqrt(3)), f(pi/3-s)=sqrt(s)G(s)
    d=[g(j) for j in range(n)]
    r=[2*g(j+1)/3 for j in range(n)]
    A=[Q(1)]
    for j in range(1,n):
        A.append((r[j]-sum(A[i]*A[j-i] for i in range(1,j)))/2)
    assert mul(A,A)==r
    B=[Q(0)]*n
    D=[Q(1)]+[Q(0)]*(n-1)
    for j in range(n):
        t=Q((-1)**j*comb(2*j,j),8**j*(2*j+1))
        B=[x+t*y for x,y in zip(B,D)]
        D=mul(d,D)
    h=mul(A,B)
    assert h[:3]==[Q(1),-Q(3,8),-Q(93,640)]
    h2=mul(h,h)
    h3=mul(h,h2)
    h5=mul(h3,h2)
    lo,hi=Q('1.31607'),Q('1.31608')
    assert lo**4<3<hi**4
    def coeff(j,p,hp):
        k=p-2*j
        return abs(hp[j])*(hi if k>=0 else lo)**k
    return tuple([coeff(j,p,hp) for j in range(n)] for p,hp in [(1,h),(3,h3),(5,h5)])

def constants():
    f,b,c=coefficients()
    a=Q('1.05')
    # For 1 <= p <= 5, j>=70, |[s^j]G(s)^p| <= 3^p / 2^j.
    # For each of the three weighted sums, majorize the omitted part by
    # sum 3^p * (j+3)^4 * (1.05/2)^j, a geometric tail with ratio <= 3/5.
    assert (a/2)*Q(n+4,n+3)**4 < Q(3,5)
    def tail(p): return Q(5,2)*3**p*(n+3)**4*(a/2)**n
    slope=sum(f[j]*Q('1.8')**(j-1) for j in range(1,n))+3*Q('.9')**n/Q('.18')
    AA=sum(f[j]*abs((2*j+1)*(2*j-1)*(2*j-3))/8*a**max(j-2,0) for j in range(n))+tail(1)
    BB=sum(b[j]*abs((2*j+3)*(2*j+1)*(2*j-1))/48*a**max(j-1,0) for j in range(n))+tail(3)
    def wt5(j): return c[j]*abs((2*j+5)*(2*j+3)*(2*j+1)*(2*j-1))/1920
    CC=sum(wt5(j)*a**(j-1) for j in range(1,n))+tail(5)
    assert f[0]<Q('1.32') and slope<Q('.5')
    assert f[2]<Q('.064') and b[1]*Q(15,24)<Q('.93') and wt5(0)<Q('.032')
    assert AA<Q('1.5') and BB<Q('3.1') and CC<5
    def up(x):
        return str((x*10**6).__ceil__())+'/1000000'
    print('PASS 70 coefficients. Upper bounds for slope, A, B and C:')
    print('  ',*(up(t) for t in (slope,AA,BB,CC)))

def boundcut(N,sg,bound,R,goal):
    # sg upper bound on t^(1/2), bound on t sum s^(-1/2)
    t=Q(1,N); pi=Q(22,7); lo=Q('3.14')
    assert sg**2>=t
    assert Q('2.5')**2 < 2*lo and Q('2.45')**2>6
    assert Q('1.025')**2 > Q('1.05')
    assert 2*sg*Q('2.45')/Q('2.5')+2*Q('1.025')/lo<bound
    assert (2*(6*Q('2.45')+3))/(2*lo*Q('2.5'))<Q('2.3')
    lam=Q('.7')
    assert Q('1.73')**2>Q('1.7')*Q('1.32')**2
    assert Q('1.11')**2>Q('1.7')**3/4
    M=lambda s: Q('1.73')+Q('1.11')*s
    assert M(Q('1.05'))<Q('2.9')
    assert M(0)**7<47 and M(Q('1.05'))**7 < 47+1600*Q('1.05')
    ratio=Q('2.9')**2*t/lam**2
    assert ratio<1
    assert (47*t+1600*t*t)/(7*lam**6*(1-ratio))<R
    # EM error estimates, Fourier-Hurwitz bounds, high inversion terms.
    AA=16*pi**3*Q('1.5')/360*sg
    BB=2*pi*Q('3.1')/3*sg
    assert Q('1.77')**2<lo
    zA=Q('.064')*Q(15,4)/Q('1.77')*Q(7,5)
    zB=Q('.93')*3/Q('1.77')
    high=Q('2.3')*(Q('.032')+R)+5*bound*sg
    total=AA+BB+zA+zB+high
    assert total < goal
    print('PASS N >=',N,': total scaled error <', (total*10**6).__ceil__(),'/ 1000000 <',goal)

if __name__=='__main__':
    assert (9*Q('.03')*70)**2*Q(70,76)**5>15**2
    assert (9*Q('.4')*70)**2*Q(70,76)**5>(15+15*Q('.57'))**2
    constants()
    boundcut(70,Q('.12'),Q('.90'),Q('1.61'),Q('7.2'))
    boundcut(100,Q('.10'),Q('.86'),Q('.95'),Q('5.4'))
    boundcut(210,Q('.07'),Q('.80'),Q('.36'),Q('3.6'))
