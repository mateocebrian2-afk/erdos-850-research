import SmallBase100
import FlipOrder99

/-! Restrictions on the rank-five endpoint with d = 1. -/
namespace Stage100
set_option maxHeartbeats 1500000

private theorem lin100 {A t : ℕ} (ht : A ∣ t) (c : ℕ) :
    (t+1)^c ≡ t*c+1 [MOD A^2] := by
  induction c with
  | zero => simp; rfl
  | succ c ih =>
    rw [pow_succ]
    apply (ih.mul_right _).trans
    have h : t^2*c ≡ 0 [MOD A^2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _)
    rw [show (t*c+1)*(t+1) = t^2*c+(t*(c+1)+1) by ring]
    simpa only [zero_add] using h.add_right (t*(c+1)+1)

private theorem divOne100 {A a c t : ℕ} (ha : 1 < a) (ht : A ∣ t)
    (he : A^a + 1 = (A+1)*(t+1)^c) :
    A^2 ∣ A+t*c := by
  have hm := (lin100 ht c).mul_left (A+1)
  have he' : A*t*c ≡ 0 [MOD A^2] := by
    rw [Nat.modEq_zero_iff_dvd,pow_two]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left A ht) _
  rw [←he,show (A+1)*(t*c+1) = A*t*c+(A+t*c+1) by ring] at hm
  have hh := hm.trans (he'.add_right _)
  rw [zero_add] at hh
  have hdiv := (Nat.ModEq.add_right_cancel' 1 hh).dvd_iff (dvd_refl _)
  exact hdiv.mp (pow_dvd_pow _ ha)

theorem plusVal100 {A a : ℕ} (hA : 1 < A) (hA4 : A % 4 = 3)
    (ha : Odd a) : (A^a+1).factorization 2 = (A+1).factorization 2 := by
  have hv := valPair100 hA (Nat.odd_iff.mpr (by omega)) ha.pos
  have h4 : A^a % 4 = 3 := by
    obtain ⟨k,rfl⟩ := ha
    have h : A^2 ≡ 1 [MOD 4] := by
      change A^2 % 4 = 1 % 4
      rw [Nat.pow_mod,hA4]
    rw [pow_succ,pow_mul]
    have hm := (h.pow k).mul_right A
    rw [one_pow,one_mul] at hm
    exact Eq.trans hm hA4
  rw [valOne100 (show (A^a-1)%4=2 by omega), valOne100 (show (A-1)%4=2 by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ a by have := Nat.odd_iff.mp ha; omega)] at hv
  omega

private theorem twoVal100 {A B a c u v : ℕ} (hA : 1 < A)
    (hA4 : A % 4 = 3) (ha : Odd a) (ha1 : 1 < a)
    (he : A^a + 1 = 2^v*B^c) (hs : A+1 = 2^v) (hf : 2^u ∣ B-1) :
    2^u ∣ a-1 := by
  have ho : Odd A := Nat.odd_iff.mpr (by omega)
  have hv := valPair100 hA ho (show 0 < a-1 by omega)
  have h4 : A^(a-1) % 4 = 1 := by
    obtain ⟨k,rfl⟩ := ha
    have h : A^2 ≡ 1 [MOD 4] := by
      change A^2 % 4 = 1 % 4
      rw [Nat.pow_mod,hA4]
    rw [Nat.add_sub_cancel,pow_mul]
    have hm := h.pow k
    rw [one_pow] at hm
    exact hm
  rw [valOne100 (show (A^(a-1)+1)%4=2 by omega), valOne100 (show (A-1)%4=2 by omega),
    hs,Nat.factorization_pow_self Nat.prime_two] at hv
  have hm : 2^u ∣ B^c-1 := hf.trans (by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one B (one_dvd c))
  have hk := Nat.one_lt_pow (by omega : a-1 ≠ 0) hA
  have hd : 2^(v+u) ∣ A^(a-1)-1 := by
    apply ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_left
    have heq : A*(A^(a-1)-1)=2^v*(B^c-1) := by
      rw [Nat.mul_sub,Nat.mul_sub,←pow_succ',Nat.sub_add_cancel ha.pos,←he,mul_one,mul_one]
      omega
    rw [heq,pow_add]
    exact Nat.mul_dvd_mul_left _ hm
  have hv' := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)

theorem liftOne100 {A B a b c u v : ℕ} (hA : 1 < A) (hB : 1 < B)
    (hA4 : A % 4 = 3) (hB4 : B % 4 = 1) (ha : Odd a) (hb : Odd b)
    (hc : 0 < c) (_hu : 2 ≤ u) (hv : 2 ≤ v)
    (he : A^a + 1 = 2^v*B^c) (hf : B = 2^u*A^b+1) :
    b = 1 ∧ A+1 = 2^v ∧ A ∣ 2^u*c+1 ∧ 2^u ∣ a-1 := by
  have ho : Odd A := Nat.odd_iff.mpr (by omega)
  have ho' : Odd B := Nat.odd_iff.mpr (by omega)
  have ha0 := ha.pos
  have hb0 := hb.pos
  have hv1 := (Stage99.flipOrder99 ho ho' ha hb he (u:=u) (d:=1) (by rwa [pow_one])).1
  rw [mul_one] at hv1
  have hdiv : A ∣ 2^v-1 := (dvd_pow_self A (show min a b ≠ 0 by omega)).trans hv1
  have hv2 : 2^v ∣ A+1 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    rw [←plusVal100 hA hA4 ha]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
      (by rw [he]; exact dvd_mul_right _ _)
  have hs : A+1 = 2^v := by
    have := Nat.one_lt_pow (by omega : v ≠ 0) (by decide : 1 < 2)
    have h1 := Nat.le_of_dvd (by omega) hdiv
    have h2 := Nat.le_of_dvd (by omega) hv2
    omega
  have ha1 : 1 < a := by
    by_contra! h
    rw [show a=1 by omega,pow_one,hs] at he
    have := Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow hc.ne' hB) (by positivity : 0 < 2^v)
    omega
  have ht := divOne100 (t:=2^u*A^b) (c:=c) ha1
    (dvd_mul_of_dvd_right (dvd_pow_self _ hb0.ne') _) (by rwa [←hf,hs])
  have hb1 : b = 1 := by
    by_contra hn
    have hd : A^2 ∣ 2^u*A^b*c := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (show 2 ≤ b by omega)) _) _
    have hl := Nat.le_of_dvd ho.pos ((Nat.dvd_add_left hd).mp ht)
    nlinarith
  refine ⟨hb1,hs,?_,twoVal100 hA hA4 ha ha1 he hs ?_⟩
  · rw [hb1,pow_one,pow_two,show A+2^u*A*c=A*(2^u*c+1) by ring] at ht
    exact Nat.dvd_of_mul_dvd_mul_left ho.pos ht
  rw [hf,Nat.add_sub_cancel]
  exact dvd_mul_right _ _

end Stage100
