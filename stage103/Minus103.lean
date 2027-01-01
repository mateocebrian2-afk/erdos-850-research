import GapRank98
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Quadratic factor restrictions when the original residue is -1. -/
namespace Stage103
open Stage98
set_option maxHeartbeats 1500000

private theorem sumCoeff103 {j k : ℕ} (hj : 0<j) (hk : 0<k) : j+k≤j*k+1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  nlinarith

theorem minus103 {M t P U V : ℕ} (hm : 0<M) (ht : 0<t) (hp : P+1=t*M)
    (hu : 1<U) (hv : 1<V) (he : U*V=P^2) (hne : U≠P)
    (hs : (U ≡ 1 [MOD M] ∧ V ≡ 1 [MOD M]) ∨ (M∣U+1 ∧ M∣V+1)) :
    M≤t^2+2*t := by
  have hp2 : P^2 + 2*t*M = t^2*M*M+1 := by
    have hh := congrArg (·^2) hp
    dsimp only at hh
    linarith only [hh,hp]
  rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · have aux {Z : ℕ} (hz : 1<Z) (h : Z ≡ 1 [MOD M]) : ∃ j : ℕ, 0<j ∧ Z=j*M+1 := by
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hz.le).mp h.symm
      rw [mul_comm M j] at hj
      refine ⟨j,?_,by omega⟩
      by_contra! h
      rw [show j=0 by omega,zero_mul] at hj
      omega
    obtain ⟨j,hj,hU⟩ := aux hu ha
    obtain ⟨k,hk,hV⟩ := aux hv hb
    have eq : j*k*M+(j+k+2*t)=t^2*M := by
      apply Nat.eq_of_mul_eq_mul_right hm
      rw [←he,hU,hV] at hp2
      linarith only [hp2]
    have hd : M∣j+k+2*t := by
      have hh := Nat.dvd_sub (dvd_mul_left M (t^2)) (dvd_mul_left M (j*k))
      rwa [show t^2*M-j*k*M=j+k+2*t by omega] at hh
    have := Nat.le_of_dvd (show 0<j+k+2*t by omega) hd
    have := Nat.lt_of_mul_lt_mul_right (show j*k*M<t^2*M by omega)
    have := sumCoeff103 hj hk
    omega
  obtain ⟨j,hU⟩ := ha
  obtain ⟨k,hV⟩ := hb
  have hj : 0<j := by
    by_contra! h
    rw [show j=0 by omega,mul_zero] at hU
    omega
  have hk : 0<k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero] at hV
    omega
  have eq : j*k*M+2*t=t^2*M+(j+k) := by
    apply Nat.eq_of_mul_eq_mul_right hm
    have aux : M*j*(M*k)=(U+1)*(V+1) := by rw [←hU,←hV]
    linarith only [aux,hU,hV,he,hp2]
  have hab : U≠V := by
    intro h
    rw [←h,←pow_two] at he
    exact hne ((Nat.pow_left_inj (by decide : 2≠0)).mp he)
  have hc : 2*P<U+V := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 2
    have h2 : (U:ℤ)-V≠0 := by omega
    have h3 : (U+V)^2>4*(U*V) := by
      have h4 : ((U:ℤ)+V)^2>4*((U:ℤ)*V) := by linarith only [sq_pos_of_ne_zero h2]
      exact_mod_cast h4
    rw [he] at h3
    linarith only [h1,h3]
  have hh : 2*t<j+k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=M)
    rw [mul_assoc,add_mul,mul_comm j M,mul_comm k M,←hp,←hU,←hV]
    omega
  have hg : t^2<j*k := Nat.lt_of_mul_lt_mul_right (show t^2*M<j*k*M by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hg.le
  rw [hr,add_mul] at eq
  have hr' : 0<r := by omega
  have := sumCoeff103 hj hk
  by_cases h : M=1
  · omega
  have h1 := Nat.mul_le_mul_right (M-1) (show 1≤r by omega)
  rw [one_mul,Nat.mul_sub,mul_one] at h1
  omega


theorem shiftQuot103 {P Q M n r A : ℕ} (h : P^2 ≡ 1 [MOD M])
    (hh : P ≡ Q [MOD M]) (ha : P^n*A=Q^r) :
    A ≡ P^(n+r) [MOD M] := by
  have he : P^n*P^n ≡ 1 [MOD M] := by
    rw [←pow_two,←pow_mul,mul_comm n,pow_mul]
    simpa only [one_pow] using h.pow n
  calc
    _ = 1*A := by rw [one_mul]
    _ ≡ (P^n*P^n)*A [MOD M] := he.symm.mul_right A
    _ = P^n*Q^r := by rw [mul_assoc,ha]
    _ ≡ P^n*P^r [MOD M] := (hh.symm.pow r).mul_left _
    _ = _ := (pow_add _ _ _).symm

/-- At the left endpoint an interval of width two for one common
power of the multiplicity ratios forces a small center modulus. -/
theorem minusBand103 {P Q M n r t : ℕ} (hm : 0<M) (ht : 0<t)
    (hp : 1<P) (hq : 1<Q) (hx : P+1=t*M) (hy : M∣Q+1) (hr : 0<r)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → P^i≠Q^j)
    (hl : P^n ∣ Q^r) (hu : Q^r ∣ P^(n+2)) : M≤t^2+2*t := by
  have hx' : M∣P+1 := by rw [hx]; exact dvd_mul_left _ _
  have hh : P ≡ Q [MOD M] :=
    Nat.ModEq.add_right_cancel' 1 (hx'.modEq_zero_nat.trans hy.modEq_zero_nat.symm)
  have he : P^2 ≡ 1 [MOD M] := by
    apply Nat.ModEq.add_right_cancel' P
    rw [pow_two,show P*P+P=P*(P+1) by ring,add_comm 1]
    exact (dvd_mul_of_dvd_right hx' P).modEq_zero_nat.trans hx'.modEq_zero_nat.symm
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  have hprod : A*B=P^2 := by
    apply Nat.mul_left_cancel (show 0<P^n by positivity)
    rw [←mul_assoc,←hA,←hB,pow_add]
  have ha : 1<A := by
    have ha0 : 0<A := Nat.pos_of_mul_pos_left (a:=P^n) (by rw [←hA]; positivity)
    by_contra! h
    rw [show A=1 by omega,mul_one] at hA
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [pow_zero] at hA
      exact (Nat.one_lt_pow hr.ne' hq).ne' hA
    exact hi _ _ hn hr hA.symm
  have hb : 1<B := by
    have hb0 : 0<B := Nat.pos_of_mul_pos_left (a:=Q^r) (by rw [←hB]; positivity)
    by_contra! h
    rw [show B=1 by omega,mul_one] at hB
    exact hi _ _ (by omega) hr hB
  have hne : A≠P := by
    intro h
    rw [h,←pow_succ] at hA
    exact hi _ _ (by omega) hr hA.symm
  have ha' := shiftQuot103 he hh hA.symm
  have hb' : B ≡ P^(n+r) [MOD M] := by
    have he' : Q^2 ≡ 1 [MOD M] := (hh.symm.pow 2).trans he
    have h := (shiftQuot103 he' hh.symm hB.symm).trans (hh.symm.pow _)
    rw [show r+(n+2)=n+r+2 by omega,pow_add] at h
    simpa only [mul_one] using h.trans (he.mul_left (P^(n+r)))
  apply minus103 hm ht hx ha hb hprod hne
  have hp' : P^(n+r) ≡ P^((n+r)%2) [MOD M] := by
    conv_lhs => rw [←Nat.div_add_mod (n+r) 2,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (he.pow ((n+r)/2)).mul_right (P^((n+r)%2))
  rcases (show (n+r)%2=0 ∨ (n+r)%2=1 by omega) with h|h
  · rw [h,pow_zero] at hp'
    exact Or.inl ⟨ha'.trans hp',hb'.trans hp'⟩
  rw [h,pow_one] at hp'
  exact Or.inr ⟨(((ha'.trans hp').add_right 1).dvd_iff (dvd_refl _)).mpr hx',
    (((hb'.trans hp').add_right 1).dvd_iff (dvd_refl _)).mpr hx'⟩


theorem leftBand103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : x^n ∣ y^r) (hu : y^r ∣ x^(n+2)) :
    let M := (x+1).gcd (y+1)
    let t := (x+1)/M
    M≤t^2+2*t := by
  let M := (x+1).gcd (y+1)
  have hm : 0<M := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : M∣x+1 := Nat.gcd_dvd_left _ _
  have ht := Nat.div_pos (Nat.le_of_dvd (by omega : 0<x+1) hd) hm
  have hp : 1<x := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
    have := Nat.le_of_dvd hx ((hs 0 (by decide) p hp).mpr h)
    have := hp.one_lt
    omega
  exact minusBand103 hm ht hp (by omega : 1<y) (Nat.div_mul_cancel hd).symm
    (Nat.gcd_dvd_right _ _) hr (fun _ _ h1 h2 => rankTwo98 hx hxy hs (by decide : 0≤2) h1 h2)
    hl hu

end Stage103
