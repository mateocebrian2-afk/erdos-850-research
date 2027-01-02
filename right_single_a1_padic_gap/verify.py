"""Exact arithmetic certificates for the finite p-adic gap exclusions."""
from math import gcd

def residue(t):
    M=3**t
    p=pow(4,3**(t-1),M*M)
    assert (p-1)%M==0
    w=(p-1)//M
    assert gcd(w,M)==1
    inv=pow(w,-1,M)
    z=inv+M*((2-inv)*pow(M,-1,8)%8)
    assert 0<z<8*M and z%8==2 and z*w%M==1
    return z

def check(t,start,stop):
    hb=120+13*start
    # From v/g < 13*10^63*h^5 and 3^(b-1) | v.
    assert 3**(start-1)>13*10**63*3**(t-1)*hb**5
    assert hb>=65 and 5*(hb+13)<=6*hb and 6**5<3*5**5
    # Thus the same inequality persists for every b>=start.
    # From k<=v/(2*g) < (13/2)*10^63*h^5.
    kmax=65*10**62*(120+13*stop)**5
    z=residue(t)
    assert z>kmax
    print(f't={t}, b={start}..{stop}: CRT residue {len(str(z))} digits > upper bound {len(str(kmax))} digits')
    print(f'least residue: {z}')

check(208,400,10**6)
check(900,1100,10**65)
# Check normalized lifting independently for b<=300 modulo 3^b.
for b in range(1,301):
    M=3**b
    u=(pow(4,3**(b-1),M*M)-1)//M
    M1=3*M
    u1=(pow(4,3**b,M1*M1)-1)//M1
    assert u1%M==u%M
print('All 300 normalized lifts and both exact CRT certificates passed.')
