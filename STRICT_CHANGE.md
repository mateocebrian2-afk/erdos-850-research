# Excluding equality in 4a ≥ 15v

25 December 2026 · Erdős #850 · Computer-assisted result proposed for review

Under the assumptions of [QUARTER_CHANGE.md](QUARTER_CHANGE.md), the proposed conclusion is
$$
 \boxed{4a>15v,\qquad a\ge\lfloor 15v/4\rfloor+1}.
$$
Here $p^a$ is one ratio, $v$ is the exponent of $p$ in its lower entry, and another ratio must be integral. For $v=4$ the minimum is 16. The inequality does not imply $a\ge4v$ for every $v$. For example $v=5,a=19$ still passes this inequality.

## 1. The equality family

Keep the notation and equation numbers of [QUARTER_CHANGE.md](QUARTER_CHANGE.md). If $4a=15v$ then $v=4d$, $a=15d$, $D=p^d$, $Q=D^4$, $M=D^3$, $E=1$ and $F=D$. There is no bound on $p$ at this stage.

For $2\le D\le2^{14}$ enumerate all 1,961 prime powers. As before enumerate $N$ up to $8MQ/(Q-2)$, or up to $\sqrt{192}D$ if $D>32$ (the Python code rounds this last coefficient up to 14). Require $p\nmid N$ and $h\mid QN$. Test the quadratic (1) with either sign, recovering $m$ in both orientations. The Python and C++ calculations find four positive roots. None satisfies integrality and support equality at both positions.

## 2. A small integer for large D

Suppose $D>2^{14}$. Equations (3), (4) and (7) of the previous note apply without $E>1$. In particular,
$$
 1\le w,\qquad wN^4\le 2^{16}D,\qquad
 (D^3w+h cN^3)(DN^2+2h^4)^2=h(h^7D^3+w)^2.
$$
Set $\delta=h^{15}D-wN^4$. It cannot vanish. Otherwise $D\mid w$ since $p\nmid N$, contrary to $D\mid w^2-4h^8cN^3$ from (5), since $D>4h^8$.

Write $A=DN^2+2h^4$. Expand the last equality, divide by $D^5$, and substitute $wN^4=h^{15}D-\delta$. This gives
$$
 \left(1+\frac{4h^4}{DN^2}+\frac{2h^8}{D^2N^4}\right)
 \left(\delta-\frac{4h^{19}}{N^2}\right)
 =-\frac{14h^{23}}{DN^4}-\frac{8h^{27}}{D^2N^6}
  +\frac{hcN^3A^2-hw^2}{D^5}.
$$
Using $h\le2$, $A\le(1+32/D)DN^2$ and the upper bound on $w$, we obtain
$$
 \left|\delta-\frac{4h^{19}}{N^2}\right|\le
 \frac{20h^{23}}{DN^4}+\frac{3N^7}{D^3}+\frac{2^{33}}{D^3N^8}. \tag{8}
$$
If $N\ge2048$, the center is at most $1/2$. Substituting $D\ge N^4/2^{16}$ bounds the three errors respectively by $20\cdot2^{39}/N^8$, $3\cdot2^{48}/N^5$, $2^{81}/N^{20}$. Their sum is below $1/4$. That would force $\delta=0$, a contradiction. Hence $1\le N\le2047$.

## 3. Integer roots

For each $N,h,c$ form $B=\max(16385,\lceil N^4/65536\rceil)$ and use (8) with $D=B$ to bound the nonzero integer $\delta$. For every retained value put $W=h^{15}Z-\delta$. The unknown $D$ must be a root of
$$
 P(Z)=(Z^3W+h cN^7)N^4(ZN^2+2h^4)^2-h(h^7Z^3N^4+W)^2.
$$
The degree-six terms cancel. The coefficient of $Z^3$ is $-2h^8\delta N^4\ne0$. Reject a polynomial if it has no root modulo a test prime. For all remaining polynomials check for integer roots $D\ge B$ with $\gcd(D,N)=1$. This last step allows arbitrary integers satisfying these two restrictions.

| Implementation | Nonzero delta tests | After modular tests | Candidate roots |
|---|---:|---:|---:|
| [Expanded coefficients and SymPy](equality.py) | 2,455,528 | 8,183 | 0 |
| [Interpolation and interval arithmetic](audit_large_equality.py) | 2,414,008 | 30,983 | 0 |

The first program rounds the errors up separately and uses more modular tests. The audit evaluates the unexpanded difference and rounds the combined endpoints outwards. For the survivors it recovers coefficients by finite differences at 0 through 5, with a check at 7. A nonzero integer root divides the first nonzero coefficient in ascending order. From $B$ to this upper bound the audit uses interval Horner evaluation and bisects intervals whose image contains zero, ending with direct evaluation at each remaining integer. The conclusion is independent of SymPy's root finder.

## 4. Reproduction

Run in the repository root with Python 3.10 or later, SymPy 1.14.0 for the primary calculation, and a 64-bit C++17 environment with GMP. Keep assertions enabled. [Recorded results](equality.log).

~~~sh
python3 equality.py
g++ -O3 -std=c++17 -Wall -Wextra audit_equality.cpp -lgmpxx -lgmp -o /tmp/audit_eq
/tmp/audit_eq
python3 audit_large_equality.py
~~~

Both small-range programs use the same quadratic. The C++ implementation tests residues of $h^2$ times the discriminant before exact square testing with GMP. The large-range programs share the analytic reduction. OpenAI ChatGPT (Codex, GPT-6) developed the argument and ran the checks. Independent mathematical review remains pending. The general question is open.
