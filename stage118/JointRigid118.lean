import MixRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

def pairCostRigid118 (u v n e : ℕ) :=
  let X := v^n*(v*v)^e
  let Y := (2*u*v)^e
  X^2 + 2^n*(traceRigid118 u v n).natAbs*Y*X + (4*u*v)^n*Y^2

/-- Write a monomial in the two complementary rows as the product of
their e-th powers times n extra powers of row i. A balanced product at
u=1 is exceptional, since the product of the unreduced rows is -2v. -/
theorem pairBoundRigid118 {m z u v i j n e s t : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣target114 z u v j) (hn : 0<n ∨ (u≠1 ∧ 0<e))
    (hs : u.Coprime s) (ht : 0<t)
    (he : s ≡ t*(target114 z u v i)^n*
      (target114 z u v 1*target114 z u v (2-j))^e [MOD m]) :
    m ≤ pairCostRigid118 u v n e * (max s t)^2 := by
  let c := fun r => (poly112 z u v r).gcd v
  let A := c i^n*(c 1*c (2-j))^e
  let C : ℤ := (-2*(u:ℤ)*v)^e
  have hd' := polyAnchor117 hd
  have hvv (r : ℕ) : c r*target114 z u v r=poly112 z u v r :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he' : (↑(A*s) : ZMod m) = (↑(C*t) : ZMod m)*(poly112 z u v i : ZMod m)^n := by
    have hh := he.mul_left A
    rw [show A*(t*(target114 z u v i)^n*(target114 z u v 1*target114 z u v (2-j))^e) =
        t*(c i*target114 z u v i)^n*((c 1*target114 z u v 1)*(c (2-j)*target114 z u v (2-j)))^e by
          unfold A;simp only [mul_pow];ring, hvv, hvv, hvv, ←ZMod.natCast_eq_natCast_iff] at hh
    push_cast at hh
    rw [pairProductRigid118 hj hj1 hd'] at hh
    rw [Nat.cast_mul,hh]
    unfold C
    push_cast
    ring
  have hco (r : ℕ) : u.Coprime (c r) := hc.of_dvd_right (Nat.gcd_dvd_right _ _)
  have hs' : u.Coprime (A*s) :=
    (((hco i).pow_right n).mul_right (((hco 1).mul_right (hco (2-j))).pow_right e)).mul_right hs
  have hn' : 0<n ∨ (u≠1 ∧ (u:ℤ)∣C*t) :=
    hn.imp_right fun h => ⟨h.1,dvd_mul_of_dvd_left
      (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_left (u:ℤ) (-2)) (v:ℤ)) h.2.ne') _⟩
  have ht' : C*t ≠ 0 := by
    unfold C
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) (by positivity)
  have hle (r : ℕ) : c r≤v := Nat.gcd_le_right _ hv
  have hA : A*s ≤ v^n*(v*v)^e*max s t := by
    unfold A
    gcongr <;> first | apply hle | exact le_max_left _ _
  have hC : (C*t).natAbs ≤ (2*u*v)^e*max s t := by
    unfold C
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_neg,
      show Int.natAbs 2=2 from rfl]
    exact Nat.mul_le_mul_left _ (le_max_right _ _)
  apply (pairLimitRigid118 hv hne hi hj hj1 hij hd' hn' hs' ht' he').trans
  calc
    _ ≤ (v^n*(v*v)^e*max s t)^2 + 2^n*(traceRigid118 u v n).natAbs*
        ((2*u*v)^e*max s t)*(v^n*(v*v)^e*max s t) + (4*u*v)^n*((2*u*v)^e*max s t)^2 := by
      gcongr
    _ = _ := by unfold pairCostRigid118;ring

end Stage118
