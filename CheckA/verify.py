"""Small rational ledger for PROOF.md. Does not verify complex analysis."""
from fractions import Fraction as Q
from math import factorial
if not __debug__:
    raise RuntimeError("Run without -O.")
# Use classical bounds for pi.
pi_lo,pi_hi=Q(314,100),Q(22,7)
W=Q('3.73')
assert W**2>4+pi_hi**2
assert Q('2.06')+W/100<Q('2.16')
assert pi_hi/3+Q('.64')+W/8<Q('2.16')
assert Q('.64')+W/8<Q('1.11')
x=Q('2.16')
assert sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(6))>Q('-.6')
x=Q('1.11')
assert 1+x*x/2/(1-x*x/12)<Q('1.7')
assert 2+Q(8,6)>Q('2.2')
assert Q('.0199')>Q('.7601')/64
assert Q('.86')**2 < 1-Q('.51')**2
assert Q('.01')/Q('.86')<Q('.012')
assert Q('1.732')**2<3<Q('1.733')**2
assert Q('1.31')**4<3<Q('1.32')**4
assert Q('1.733')/2+Q('.012')<Q('.88')
assert Q('.11')**2<Q('.12')**2*(1-Q('.11')**2)
assert Q('.012')+Q('.12')/8<=Q('.027')
assert Q('.027')+Q('.6')<Q('.64')
print("PASS rectangles and local collision constants.")
t=Q('.01')
assert Q('.88')**2/Q('1.99')<Q('.39')
assert Q('.39')/Q('1.732')<Q('.23')
assert Q('.23')+Q('.88')**3/3<Q('.5')
assert Q('1.733')/4+t*t/8<Q('.434')
assert (Q('.46')+Q('1.733')*Q('.89'))/(1-Q('.89')*t**2)/Q('2.62')<Q('.8')
assert (Q(3,8)/Q('1.31'))<Q('.29')
# gamma = sqrt(3)/alpha * (-1/12-3/128+1/16-1/240)
assert Q('1.733')/Q('1.31')*abs(-Q(1,12)-Q(3,128)+Q(1,16)-Q(1,240))<Q('.07')
for j,b in ((1,540),(2,900)):
    assert 5/Q('.6')**j*64/(1-64*t*t)<b
assert Q('.07')+900*t*t<=Q('.16')
assert Q('.29')+540*t*t<Q('.35')
assert 14 < (5*Q('.8'))**2
assert Q('1.317')**4>3 and Q('1.317')+Q('.8')*t*t<Q('1.32')
print("PASS endpoint coefficients.")
assert Q('2.1')**2*14<8**2
assert 4*(Q('1.04')*t+Q('.4')*t*t+2*t**3)<1
assert Q('1.224')**2<Q('1.5')
for j,b in enumerate(['2.64','1.37','1.15','1.07']):
    assert 1+1/(Q('1.224')*Q('1.5')**j*Q(2*j+1,2))<Q(b)
assert pi_hi<Q('1.773')**2
assert Q(15,8)*Q('1.773')<Q('3.33') and Q(105,16)*Q('1.773')<Q('11.64')
assert Q('.32')*Q('3.33')*Q('1.15')/pi_lo<Q('.391')
assert 10*Q('11.64')*Q('1.07')/pi_lo<40
assert 9*10**7/pi_lo/(sum(Q(20**j,factorial(j)) for j in range(51))-1)<Q('.06')
assert Q('2.64')**2<Q('1.5')**2*pi_lo
assert (Q('1.37')*Q(3,2))**2<Q('1.2')**2*pi_lo
assert 2*pi_hi*Q('2.5')**2<Q('6.3')**2
assert 2*pi_hi*(Q('20.625')/2)**2<26**2
assert 3*pi_hi*Q('1.5')<Q('14.2')
assert Q('.434')/(2*pi_lo)<Q('.07') and 1/(16*pi_lo)<Q('.02')
assert Q('1.32')*(Q('6.3')*Q('.02')*t+13*Q('.07')**2)<Q('.086')
assert Q('.29')*Q('14.2')*Q('.07')<Q('.289')
A=sum(map(Q,['.391','.060','1.2','.086','.289']))
assert A<Q('2.03')
assert Q('2.03')+Q(688,100)<9
assert Q('2.03')+Q(688,210)<Q('5.5')
print("PASS tail constants 2.03 + 688/N, 9 (N>=100), 5.5 (N>=210).")
for c,d,l in [(Q('.0302'),Q('.001'),Q('.234')),(Q('.4'),Q('.561'),Q('3'))]:
    assert (9*c)**2*Q(100,106)**5>l*l
    assert (15*d+18)/100<l
print("PASS six-step dominance with the two sets of coefficient bounds.")
