import Barrier
import EvenWitness
import OddWitness

namespace Stage84
set_option maxHeartbeats 1300000

private theorem adjust84 {x y x' y' m M d t : ℕ}
    (hx : x ≡ x' [MOD m]) (hy : y ≡ y' [MOD m])
    (h1 : 2^(M+1)*x'^M+1 ≡ 3*y' [MOD m])
    (h2 : 2^3*x'^d+1 ≡ 3^t*y'^3 [MOD m]) :
    2^(M+1)*x^M+1 ≡ 3*y [MOD m] ∧ 2^3*x^d+1 ≡ 3^t*y^3 [MOD m] :=
  ⟨((((hx.pow M).mul_left _).add_right 1).trans h1).trans (hy.symm.mul_left 3),
   ((((hx.pow d).mul_left _).add_right 1).trans h2).trans ((hy.symm.pow 3).mul_left _)⟩

private theorem join84 {m o x y v w M d t : ℕ}
    (hco : m.Coprime o) (hxm : x.Coprime m) (hym : y.Coprime m)
    (h1 : 2^(M+1)*x^M+1 ≡ 3*y [MOD m]) (h2 : 2^3*x^d+1 ≡ 3^t*y^3 [MOD m])
    (hvo : v.Coprime o) (hwo : w.Coprime o)
    (h3 : 2^(M+1)*v^M+1 ≡ 3*w [MOD o]) (h4 : 2^3*v^d+1 ≡ 3^t*w^3 [MOD o]) :
    ∃ p q : ℕ, p.Coprime (m*o) ∧ q.Coprime (m*o) ∧
      2^(M+1)*p^M+1 ≡ 3*q [MOD m*o] ∧ 2^3*p^d+1 ≡ 3^t*q^3 [MOD m*o] := by
  obtain ⟨p,hpx,hpv⟩ := Nat.chineseRemainder hco x v
  obtain ⟨q,hqy,hqw⟩ := Nat.chineseRemainder hco y w
  have cop {p x m : ℕ} (h : p ≡ x [MOD m]) (hc : Nat.Coprime x m) : Nat.Coprime p m :=
    h.gcd_eq.trans hc
  obtain ⟨hm1,hm2⟩ := adjust84 hpx hqy h1 h2
  obtain ⟨ho1,ho2⟩ := adjust84 hpv hqw h3 h4
  exact ⟨p,q,(cop hpx hxm).mul_right (cop hpv hvo),(cop hqy hym).mul_right (cop hqw hwo),
    (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hm1,ho1⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hm2,ho2⟩⟩

/-- Arbitrarily large exponents in the residual progression pass the two
    raw congruences simultaneously modulo any prescribed positive integer.
    The witnesses are units, even if the modulus has factors 2 and 3. -/
theorem arbitraryModulus84 {N : ℕ} (hN : 0<N) (K : ℕ) :
    ∃ M U : ℕ, K<M ∧ 1330560∣M ∧ 0<U ∧ U<M ∧ U%8=2 ∧ U%3=1 ∧
      ∀ n k : ℕ, ∃ x y : ℕ, x.Coprime N ∧ y.Coprime N ∧
        2^(M+1)*x^M+1 ≡ 3*y [MOD N] ∧
        2^3*x^(M*n+1)+1 ≡ 3^(M*k+U+3)*y^3 [MOD N] := by
  obtain ⟨h,o,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
  let R := 1330560 * Nat.totient (2^h) * Nat.totient o
  have hop : 0<o := by have := Nat.odd_iff.mp ho; omega
  have hr : 0<R := by unfold R; positivity
  let M := R * (K+h+1)
  have hl : K+h+1 ≤ M := Nat.le_mul_of_pos_left _ hr
  have hm : 0<M := by omega
  have hdiv : R∣M := dvd_mul_right _ _
  have hper : 1330560∣M :=
    (dvd_mul_of_dvd_left (dvd_mul_right 1330560 _) _).trans hdiv
  have hf : Nat.totient (2^h)∣M :=
    (dvd_mul_of_dvd_left (dvd_mul_left _ 1330560) _).trans hdiv
  have hf' : Nat.totient o∣M := (dvd_mul_left _ _).trans hdiv
  obtain ⟨U,hu,hlt,h8,h3,hc⟩ := chooseShift84 hm ((by decide : 24∣1330560).trans hper)
  refine ⟨M,U,by omega,hper,hu,hlt,h8,h3,?_⟩
  intro n k
  have hT : (M*k+U)%8=2 := by
    have := dvd_mul_of_dvd_left ((by decide : 8∣1330560).trans hper) k
    omega
  have ht : Nat.Coprime (M*k+U+3) M := by
    rw [add_assoc,Nat.coprime_mul_left_add_left]
    exact hc
  obtain ⟨x,y,hx,hy,h1,h2⟩ := evenWitness84 (by omega : h≤M) hf hT n
  obtain ⟨v,w,hv,hw,h3,h4⟩ := oddWitness84 ho hf' ht n
  exact join84 ((Nat.coprime_two_left.mpr ho).pow_left h) hx hy h1 h2 hv hw h3 h4

end Stage84
#print axioms Stage84.arbitraryModulus84

