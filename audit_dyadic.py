"""Partial independent controls for DYADIC_CLOSURE.md. Python 3.10+."""
from fractions import Fraction
from math import comb
from itertools import product


def coeffs(row, d, b, j):
    v = 2*d if row == 'center' else d
    A = Fraction(1+v*j, b)
    cs = [Fraction(1)]
    for i in range(1, j+1):
        cs.append(cs[-1]*(A + (1-i if row == 'loss' else i-1))/i)
    u = cs[-1] if row == 'center' else sum(cs[i]*cs[j-i]*2**i for i in range(j+1))
    return u/(1+v*j)


def value(row, d, b, e, R, p):
    q = p**b
    if row == 'center':
        return 1+q*(R*p**(2*d)-1)
    T = R*p**d
    W = (2*T+e)*(T+e)
    return 1+q*W if row == 'gain' else q+W


def controls():
    tested = 0
    for row, d, b in product(('center','gain','loss'), range(1, 13), range(1, 14, 2)):
        if row == 'loss' and (b >= d or d % 2):
            continue
        if row == 'center' and 3*b > 2*d+1:
            continue
        v = 2*d if row == 'center' else d
        cs = [coeffs(row,d,b,j) for j in range(13)]
        for j,c in enumerate(cs[1:], 1):
            assert c > 0 and b**(2*j-1) % c.denominator == 0
            assert c <= (32*(v+b+1))**j
        for e in ((-1,1) if row == 'gain' else (-1,)):
            for a in (4, 7, 12):
                R = 1 << a
                Z = {'center':R,'loss':-R,'gain':-e*(-1)**d*R}[row]
                # Lift the original equation one bit at a time, without Newton.
                p = 1
                for bit in range(1, a*len(cs)):
                    if value(row,d,b,e,R,p) % (2 << bit):
                        p += 1 << bit
                M = R**len(cs)
                assert value(row,d,b,e,R,p) % M == 0
                expected = sum(c*Z**j for j,c in enumerate(cs))
                if row != 'center':
                    expected = -expected
                assert (expected.numerator - p*expected.denominator) % M == 0
                tested += 1
    print('series vs bit lifts', tested)
    for k in range(1, 40):
        for sign, p, b in product((-1,1), (7,17,31), (1,3,5)):
            q = p**b
            P = Fraction(1)
            for i in range(1,k+1):
                P += Fraction((-1)**(i-1)*2*comb(2*i-2,i-1)*(sign*q)**i, i*4**i)
            assert abs(P) <= q**k and 4**k % P.denominator == 0
            assert (P*P - 1-sign*q).numerator % q**(k+1) == 0
    print('binomial controls',39*2*3*3)


def ranges():
    # Compute the number of rows using a cap on j from the proof.
    # A range stops when an admissible j exists, independently of the lift.
    for row in ('center','loss','gain'):
        center = row == 'center'
        loss = row == 'loss'
        dmax = 1259 if center else 2999
        count = pairs = top = 0
        for d in range(1,dmax+1):
            if loss and d%2:
                continue
            v = 2*d if center else d
            high = (2*d+1)//3 if center else d-1 if loss else max(5,(2*d+5)//3)
            for b in range(1,high+1,2):
                pairs += 1
                n = 2*d+b
                k = d//b if loss else n//(2*b)
                gap = 2*b - n%(2*b)
                H = (32*(v+b+1)*b*b-1).bit_length()
                l = (b-1).bit_length()
                cap = n if center else max(3,d+1)
                start,step = (6,2) if center else (4,4) if loss else (3,1)
                if center:
                    end = 4*k+1+l
                    if gap > 1:
                        end = min(end, (4*k+1)//(gap-1))
                elif loss:
                    end = max(16, 2*k+3+l)
                else:
                    gap = min(gap,b)
                    end = cap*H+3
                    if gap>2:
                        end = min(end, (4*k+3+gap)//(gap-2))
                # For fixed j the inequality is linear in a.
                slope = 1 if center or loss else 2
                extra = 4*k+2 if center else 2*k+2 if loss else 4*k+4
                for j in range(3,cap+1):
                    if H*j+3>end:
                        break
                    threshold = max(H*j+3, (extra+2+2*j*l)//(j-slope)+1)
                    end = min(end,threshold-1)
                if end>=start:
                    steps = (end-start)//step
                    count += (steps+1)*(2 if row=='gain' else 1)
                    top=max(top, start+steps*step)
        print(row,'pairs',pairs,'rows',count,'max_s',top//2 if center else top)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    controls()
    ranges()
