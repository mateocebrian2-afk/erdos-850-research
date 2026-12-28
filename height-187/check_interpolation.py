"""Exact rational margins for INTERPOLATION.md. No search of matching supports."""
from fractions import Fraction as Q

h0,h1=Q('3.70'),Q('3.78')
H=10**17
delta=Q('.03')
eta=Q('.001')
assert 3+3*h1+Q(6,H)<Q('14.35')
M=12500000+5000*Q('14.35')
assert M/(h0+delta)+3<3500000
assert Q(4999**2,2)-M*h1/(h1+delta)-(5800+3)*h1>0
assert 5000*(4999//h0+1)<7000000<2**23
assert 5800*3200000>3500000*(5000+23+2)
assert (3200000+23)+2*5000/(h0+delta)<H
assert (4999//h0)==1351
assert 1351*5000+4999<6760000
assert 3200000+23+6760000+5000<10**7
for i in range(15):
    for j in range(1,5):
        assert i-j*h1>=Q('.1') or i-j*h0<=-Q('.1')
assert Q(2*4999)/eta*(1+Q(1,H))<10100000
assert Q(3,2)/h1-1/(15*h1)-Q(1,15)>Q('.30')
assert 1/(2*eta**2)+2/(15*eta)+Q(1,15**2)<501000
assert 2*(10100000+1)**2<2**49
assert Q('.30')*18*10**12>501000*(10100000+49+2)
assert 18*10**12+49<H
assert 10100000/h0<3000000
assert (3000000+1352)*22<10**8
assert 1352*(18*10**12+30)+3000000*10**7+10**8<3*10**16<H
err=Q(2,H)+eta*(3+3*h1+Q(6,H))+h1*Q(3+10**7+15,15*H)
assert err<Q('.01435')
assert err+2*h1/15<Q('.519')
assert err+2*h1/484<delta
assert 484//h0==130
print('All margins verified.')

# Repeat the local estimate after reducing the maximal degree.
eta2=Q('.0002')
assert 2*484/eta2*(1+Q(1,H))<4900000
assert 1/(2*eta2**2)+2/(15*eta2)+Q(1,15**2)<12600000
assert Q('.30')*43*10**13>12600000*(10**7+49+2)
assert (484//h0)* (43*10**13+30)+3000000*10**7+10**8<H
err2=Q(2,H)+eta2*(3+3*h1+Q(6,H))+h1*Q(3+10**7+15,15*H)
assert err2<Q('.00287')
assert err2+2*h1/279<delta
assert err2+2*h1/15<Q('.507')
assert 279//h0==75
t=1000
eta3=Q('.00001')
assert 2*279/eta3<56000000
assert 2*279/eta3*(h1+Q(1,H))/t<212000
assert 2*t/(eta3**2*(1+t)**2)+2/(15*eta3)+Q(1,15**2)<20100000
assert 2*(56000000+1)**2<2**53
assert Q('.30')*68*10**13>20100000*(10**7+53+2)
assert 75*(68*10**13+30)+3000000*10**7+10**8<H
assert 279*(Q('.0031')+eta3*(1+t))/h0 < 1
assert 3+3*(h1-1)**2/Q('28.6')>h1+delta+Q(100,H)
assert 6*(h1-1)/Q('28.6')<1
print('Sharper degree and tail margins verified.')
assert (h0-Q('.0001')-Q(1,H))**2/Q('3.67')>h0+delta
assert 2*(h0-Q('.0001')-Q(1,H))>Q('3.67')
print('Unconditional rise margins verified.')
