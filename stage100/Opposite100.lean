import Unit100
import Mathlib.Algebra.Ring.GeomSum

/-! The two cross-period divisibilities constrain opposite exponents. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 1500000

theorem valPlus100 {A B a c v : ℕ} (hA : 1<A) (h4 : A%4=3)
    (ho : Odd B) (ha : Odd a) (he : A^a+1=2^v*B^c) :
    (A+1).factorization 2 = v := by
  have hn : ¬2∣B^c := by have := Nat.odd_iff.mp (ho.pow (n:=c)); omega
  rw [←plusVal100 hA h4 ha,he,Nat.factorization_mul (by positivity) ho.pow.pos.ne',
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hn,add_zero]

theorem oppositeLeft100 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (hA4 : A%4=3) (hB4 : B%4=1)
    (oa : Odd a) (ob : Odd b) (hc : 0<c) (hd : 2≤d) (hv : 2≤v)
    (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    2^v<A ∧ min a b+1<d := by
  have oA := Nat.odd_iff.mpr (by omega : A%2=1)
  have oB := Nat.odd_iff.mpr (by omega : B%2=1)
  have hval := valPlus100 hA hA4 oB oa he
  let t := 2^v
  have ht : 1<t := Nat.one_lt_pow (by omega) (by decide)
  have htd : t ∣ A+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hval.ge
  have hlt : t<A := by
    have hh := Nat.le_of_dvd (by omega) htd
    by_contra! h
    have hh' : 2∣t := dvd_pow_self 2 (by omega)
    have h1 : A+1=t := by omega
    have heq : A ∣ 2^(v*1)-1 := by rw [mul_one,←show A+1=2^v from h1,Nat.add_sub_cancel]
    have := periodLeft100 hB hB4 oa.pos hc (by omega) hcd he hf (by decide) heq
    have := Nat.eq_one_of_dvd_one this
    omega
  refine ⟨hlt,?_⟩
  let j := min a b
  have oj : Odd j := by unfold j; rcases min_choice a b with h|h <;> rwa [h]
  have hj : t∣A^j+1 := htd.trans (by simpa using oj.nat_add_dvd_pow_add_pow A 1)
  have hpow : A^j∣t^d-1 := by
    unfold t j
    rw [←pow_mul]
    exact (flipOrder99 oA oB oa ob he hf).1
  obtain ⟨q,hq⟩ := hpow
  have hpt : 1<t^d := Nat.one_lt_pow (by omega) ht
  have hq1 : 1<q := by
    by_contra! h
    rcases (show q=0 ∨ q=1 by omega) with hh|hh
    · rw [hh,mul_zero] at hq; omega
    rw [hh,mul_one] at hq
    have hdv : 2^(v+1)∣A^j+1 := by
      rw [show A^j+1=t^d by omega,show t^d=2^(v*d) by rw [pow_mul]]
      exact pow_dvd_pow _ (by nlinarith)
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdv
    rw [plusVal100 hA hA4 oj,hval] at this
    omega
  have hdv := Nat.dvd_sub (dvd_mul_of_dvd_left hj q) (dvd_pow_self t (by omega : d≠0))
  rw [add_mul,one_mul,show A^j*q+q-t^d=q-1 by omega] at hdv
  have hq' := Nat.le_of_dvd (by omega : 0<q-1) hdv
  apply (Nat.pow_lt_pow_iff_right ht).mp
  change t^(j+1)<t^d
  rw [pow_succ]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le j) (show t≤q by omega)).trans_lt (by omega)

theorem oppositeRight100 {B a c d u : ℕ} (hB : 1<B) (ha : 3≤a)
    (hu : 2≤u) (ht : 2^u ∣ B-1) (hk : B^(min c d) ∣ 2^(u*a)-1) :
    min c d+1<a := by
  let t := 2^u
  let j := min c d
  have ht4 : 4≤t := Nat.pow_le_pow_right (by decide : 0<2) hu
  have htB : t+1≤B := by have := Nat.le_of_dvd (by omega) ht; unfold t; omega
  have ht' : t∣B^j-1 := ht.trans (by simpa using Nat.pow_sub_one_dvd_pow_sub_one B (one_dvd j))
  have hdiv : B^j∣t^a-1 := by unfold t; rwa [←pow_mul]
  obtain ⟨q,hq⟩ := hdiv
  have hpos := Nat.one_lt_pow (by omega : a≠0) (by omega : 1<t)
  have he : t^a=B^j*q+1 := by omega
  have hq' : t≤q+1 := by
    apply Nat.le_of_dvd (by omega)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left ht' q)).mp
    rw [show (B^j-1)*q+(q+1)=t^a by
      rw [he,Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left q (by positivity : 0<B^j)
      omega]
    exact dvd_pow_self t (by omega)
  have haux : t^3 ≤ (t+1)^2*q := by
    nlinarith only [Nat.mul_le_mul_left ((t+1)^2) hq', Nat.mul_le_mul_left t ht4, ht4]
  by_contra! hh
  have h : t^a ≤ B^j*q := by
    calc
      _ = t^(a-3)*t^3 := by rw [←pow_add,Nat.sub_add_cancel ha]
      _ ≤ B^(a-3)*((t+1)^2*q) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) haux
      _ ≤ B^(a-3)*(B^2*q) := by gcongr
      _ ≤ B^j*q := by
        rw [←mul_assoc,←pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by unfold j; omega))
  omega

end Stage100
