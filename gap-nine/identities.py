"""PRs 112–114, exact algebra only. Run python3 identities.py with SymPy.
Independent of all companion programs and their saved coefficients.
"""
from math import comb
from sympy import Poly, ZZ, cancel, catalan, expand, symbols
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are enabled.")

X, Y, x, y, U, V, g, d, I, J, F, G, W, Z = symbols("X Y x y U V g d I J F G W Z")
u, v, w, c = symbols("u v w c")


def projective(ti, tj):
    # I,J = c_i,c_j and F,G = F_i,F_j.  The two signs are interchangeable.
    H = I*J*(d*X*Y+g)**2 - 4*g*(tj*F*J*X**2-ti*G*I*Y**2)
    K = (Z + W*X*Y - 4*Z*(tj*X-ti*Y))**2 - 4*W*Z*X*Y
    # Here u,v are b+a,b-a in either order. Substitute the geometric data.
    m, delta = g*(u+v)**2/4, g*u*v
    A, B = m+ti, m+tj
    L = g*u**2
    assert cancel(H.subs({X: x/u, Y: y/u, d: delta/(x*y),
                          F: I*A/x**2, G: J*B/y**2})) == 0
    assert cancel(K.subs({X: A/L, Y: B/L, W: Z*delta**2/(A*B)})) == 0

    # PR 113 (2), u = delta/(s_h Y_{h'}), with arbitrary m,delta.
    for s, other in [(-ti, tj), (tj, ti)]:
        r = y/(s*(x+other))
        assert cancel(r - (y/x)*(1-2*(x+ti)*(x+tj)*r**2/y**2)) == 0

    for swap in [False, True]:
        a, b = (tj, -ti) if swap else (-ti, tj)
        R, S = (G*I, F*J) if swap else (F*J, G*I)
        # Freeze the second coordinate at [x:y], leaving [U:V] free.
        def binary(form):
            pair = (x/y, U/V) if swap else (U/V, x/y)
            return expand(cancel((y*V)**2 * form.subs({X: pair[0], Y: pair[1]})))

        # PR 112 (1). For xy != 0 the middle coefficient cannot vanish.
        # At x=0 use g^2 I J y^2; at y=0 use d^2 I J x^2.
        HH = binary(H)
        assert HH == expand(
            I*J*(d*x*U+g*y*V)**2 - 4*g*(b*R*y**2*U**2+a*S*x**2*V**2))
        assert HH.coeff(U,1).coeff(V,1) == 2*I*J*d*g*x*y
        assert HH.subs(x,0).coeff(V,2) == I*J*g**2*y**2
        assert HH.subs(y,0).coeff(U,2) == I*J*d**2*x**2
        # d^2 I J <= Z, g <= 2d, d I,d J <= Z, F,G <= Z.
        # Bound after dividing by Z^2, then by max(|x|,|y|)^2.
        assert max(1+8*abs(b), 4, 4+8*abs(a)) <= 32

        # PR 114 (2). Vanishing corners would force both linear
        # coefficients to vanish, then xy=0 by the middle term.
        # At x=0 the V coefficient in the square is Zy; at y=0 use Wx.
        A1, B1 = W*x-4*Z*b*y, Z*y-4*Z*a*x
        KK = binary(K)
        assert KK == expand((A1*U+B1*V)**2-4*W*Z*x*y*U*V)
        assert KK.coeff(U,2) == expand(A1**2) and KK.coeff(V,2) == expand(B1**2)
        assert expand(KK.coeff(U,1).coeff(V,1)-2*A1*B1) == -4*W*Z*x*y
        assert KK.subs(x,0).coeff(V,2) == Z**2*y**2
        assert KK.subs(y,0).coeff(U,2) == W**2*x**2
        p, q = 1+4*abs(b), 1+4*abs(a)
        assert max(p*p, q*q) <= 81 and 2*p*q+4 <= 94


def heights():
    # Factor coefficients: the product of the middle summands equals
    # the product of the corners. In PR 114 it is nonnegative.
    a,b,p,q = symbols("a b p q")
    T = expand((a*U+b*V)*(p*U+q*V))
    assert T.coeff(U,1).coeff(V,1) == a*q+b*p
    assert T.coeff(U,2)*T.coeff(V,2) == (a*q)*(b*p)
    # Once H[n+1] <= 2H[n]-H[n-1]+K, subtract the exact comparison
    # sequence, whose consecutive differences have increment K.
    n,A,B,K = symbols("n A B K")
    def bound(s):
        return A+s*(B-A)+s*(s-1)*K/2
    assert expand(bound(n+1)-2*bound(n)+bound(n-1)) == K
    assert expand(bound(6)) == expand(6*(A+B)-11*A+15*K)
    print("Vieta factor identity, height recurrence and sixth term OK")


def remainder(r, tail):
    # u - f minus the claimed tail must lie in (u-v-cvu^2).
    f = sum(catalan(i)*c**i*v**(2*i+1) for i in range(r))
    T = Poly(tail, c, u, v, domain=ZZ)
    assert Poly(u-f-tail, c, u, v, domain=ZZ).rem(
        Poly(u-v-c*v*u**2, c, u, v, domain=ZZ)).is_zero
    assert all(i == r and j+k == 2*r+1 and j <= r+1 for i,j,k in T.monoms())
    print(f"degree {r}, order {2*r+1}: exact remainder and denominator degrees OK")
    return f


def certificate(f, r, q, bits, minimum=None):
    # Recover Q via a primitive kernel over ZZ[c], independently of minors.
    h = Poly(1-(1-w)**q, w, c, domain=ZZ)
    f = Poly(f.subs(v, h.as_expr()), w, c, domain=ZZ)
    rows = [[sum(f.nth(j-i,k)*c**k for k in range(r)) for i in range(r+1)]
            for j in range(r+1, 2*r+1)]
    M = DomainMatrix.from_list_sympy(r, r+1, rows)
    _, N = M.nullspace().primitive()
    assert N.shape == (1, r+1) and M.matmul(N.transpose()).is_zero_matrix
    Q = Poly(sum(a*w**i for i,a in enumerate(N.to_Matrix())), w, c, domain=ZZ)
    T = Q*f
    P = Poly.from_dict({ij:a for ij,a in T.terms() if ij[0] <= r}, (w,c), domain=ZZ)
    for H in (P,Q):
        assert H.degree(w) <= r and H.degree(c) <= (r*r-1)//2
        assert sum(abs(a)*2**(i+j) for (i,j),a in H.terms()) < 2**bits
    power = Poly(w**(2*r+1), w, c, domain=ZZ)
    (T-P).exquo(power)
    R = (P*Q-h*(Q**2 + Poly(c,w,c)*P**2)).exquo(power)
    assert R.degree(w) <= q-1

    # Binomial expansion of (1+t)^(q-1) R(2t/(1+t), -2-z).
    coeff = {}
    for (i,j),a in R.terms():
        for k in range(q-i):
            for l in range(j+1):
                key = (i+k, l)
                coeff[key] = (coeff.get(key,0) + a*2**i*comb(q-1-i,k)
                              * (-1)**j*comb(j,l)*2**(j-l))
    assert coeff[0,0] > 0 and min(coeff.values()) >= 0
    positive = [a for a in coeff.values() if a > 0]
    if minimum is None:
        assert len(positive) == 153
    else:
        assert min(positive) == minimum
    print(f"q={q}, degree {r}: norms < 2^{bits}, positive coefficients "
          f"{len(positive)}, negative 0, least positive {min(positive)}")


for shifts in [(-2,-1), (1,2)]:
    projective(*shifts)
print("112 (1), 113 (2), 114 (2): both shift pairs and both coordinates OK")
print("Projective coefficient bounds in units of Z^2 max(|x|,|y|)^2: 32 and 94")
heights()
f3 = remainder(3, c**3*v**3*u**2*(u**2+2*u*v+2*v**2))
for q, bits, minimum in [(3,27,282429536481), (4,32,140737488355328),
                         (5,33,2384185791015625), (6,39,2369190669160808448)]:
    certificate(f3, 3, q, bits, minimum)
f5 = remainder(5, c**5*v**5*u**2*(u**4+4*u**3*v+9*u**2*v**2+14*u*v**3+14*v**4))
certificate(f5, 5, 6, 96)
