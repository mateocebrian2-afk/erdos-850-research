import Mathlib
namespace Cubic850
structure Baja23 (p q a b c d t u : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  p5 : 5 ≤ p
  q11 : 11 ≤ q
  a3 : 3 ≤ a
  c3 : 3 ≤ c
  b6 : 6 ∣ b
  bpos : 0 < b
  d5 : 5 ≤ d
  db : d < b
  u3 : 3 ≤ u
  uodd : Odd u
  tu : 2*u < t
  left : 2^a*p^b+1=3*q
  right : 2^c*p^d+1=3^t*q^u
structure Descenso23 (p q a b c d t u : ℕ) : Prop where
  ac : a < c
  exponent : u ≤ 27
  reduced : 1002 ≤ b / Nat.gcd b d
  bmin : 1002 ≤ b
  pmin : 100000000 < p
  tmax : t < 2*p
  qmin : 2^(26*b) < q
  cmin : 26*b*u < c
  small : 3^t < q
  top : 3^t*q^u ≤ 3^(32*(2*p)^3)
  unit : ¬ p ∣ t-u
  exactP : padicValNat p (3^(p-1)-1) = d
  exactN : padicValNat p (3^(t-u)-1) = d
  period : p^d ∣ 3^(Nat.gcd (t-u) (p-1))-1
  detPos : 0 < b*c-a*d
  detOdd : Odd (b*c-a*d)
  detThree : ¬3 ∣ b*c-a*d
  detDiv : 2*(b*c-a*d) ∣ q-1
  coprime : Nat.Coprime (b*c-a*d) (3^t-1)
  test : let g := Nat.gcd b d
         (3^t-1)^(b/g) ≡ 2^((b*c-a*d)/g+d/g) [MOD b*c-a*d]
  orders : ∀ k : ℕ, orderOf (2:ZMod (q^(k+1))) =
      2*(q^k*((b*c-a*d)/Nat.gcd b d)) ∧
    orderOf ((p:ZMod (q^(k+1)))^2) = q^k*((b*c-a*d)/Nat.gcd a c)
  lift : ∀ i j k : ℕ, k+1 ≤ u →
    ((2^i*p^j)^2 ≡ 1 [MOD q^(k+1)] ↔ b*i ≡ a*j [MOD b*c-a*d] ∧
      c*j ≡ d*i [MOD q^k])
  nextLift : ∀ i j : ℕ, let A := 3^(t-1)*q^(u-1)
    (2^i*p^j)^2 ≡ 1 [MOD q^(u+1)] ↔ b*i ≡ a*j [MOD b*c-a*d] ∧
      c*j+A*(b*i) ≡ d*i+A*(a*j) [MOD q^u]
end Cubic850
