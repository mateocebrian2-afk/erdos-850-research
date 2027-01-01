import Direction100

/-! Reduction of b modulo a in the right-hand odd power. -/
namespace Stage101
open Stage100
set_option maxHeartbeats 1500000

private theorem residue {A a b u k q M : ℕ} (he : M ∣ A^a+1)
    (hf : M ∣ 2^u*A^b+1) (hk : b+k=a*q) :
    (2:ℤ)^u*(-1)^q ≡ -(A:ℤ)^k [ZMOD (M:ℤ)] := by
  have hh {x : ℕ} (hx : M∣x+1) : (x:ℤ) ≡ -1 [ZMOD (M:ℤ)] := by
    have hu := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hx)
    push_cast at hu
    apply Int.ModEq.add_right_cancel' 1
    rwa [neg_add_cancel]
  have h1 := hh he
  have h2 := hh hf
  push_cast at h1 h2
  have h := h2.mul_right ((A:ℤ)^k)
  rw [mul_assoc,←pow_add,hk,pow_mul,neg_one_mul] at h
  exact ((h1.pow q).mul_left ((2:ℤ)^u)).symm.trans h

private theorem complement {A a b M u v : ℕ} (hA : 1<A)
    (ob : Odd b) (ha : 3≤a) (ht : 2^v<A) (he : A^a+1=2^v*M)
    (hf : M∣2^u*A^b+1) :
    ∃ k q : ℕ, b+k=a*q ∧ A^k+A<M ∧ (2:ℤ)^u*(-1)^q ≡ -(A:ℤ)^k [ZMOD (M:ℤ)] := by
  let k := a-1-(b-1)%a
  let q := (b-1)/a+1
  have hmod := Nat.mod_lt (b-1) (show 0<a by omega)
  have heq : b+k=a*q := by
    unfold q k
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (b-1) a
    have := ob.pos
    omega
  have hk : A^k+A<M := by
    have hm := Nat.pow_le_pow_right (by omega : 0<A) (show k≤a-1 by unfold k; omega)
    have hm' := Nat.pow_le_pow_right (by omega : 0<A) (show 2≤a-1 by omega)
    have hl := Nat.mul_le_mul_right (A^(a-1)) (show 2^v+1≤A by omega)
    rw [add_mul,one_mul,←pow_succ',Nat.sub_add_cancel (by omega)] at hl
    apply Nat.lt_of_mul_lt_mul_left (a:=2^v)
    rw [mul_add,←he]
    nlinarith only [hm',hl,Nat.mul_le_mul_left (2^v) hm,
      Nat.mul_le_mul_right A ht.le]
  exact ⟨k,q,heq,hk,residue (by rw [he]; exact dvd_mul_left _ _) hf heq⟩

theorem oddShort101 {A B a b c d u v : ℕ} (hA : 1<A)
    (hA4 : A%4=3) (hB4 : B%4=1) (ob : Odd b) (ha : 3≤a)
    (hcd : c≤d) (hu : 2≤u)
    (ht : 2^v<A) (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (ht' : 2^u<B^c) : False := by
  obtain ⟨k,q,heq,hk',hr⟩ := complement hA ob ha ht he (u:=u)
    (by rw [←hf]; exact pow_dvd_pow _ hcd)
  push_cast at hr
  have hk : A^k<B^c := by omega
  have h4 : 4∣2^u := pow_dvd_pow _ hu
  rcases Nat.even_or_odd q with h|h
  · rw [h.neg_one_pow,mul_one] at hr
    have hz : B^c ∣ 2^u+A^k := by
      apply Int.natCast_dvd_natCast.mp
      apply Int.modEq_zero_iff_dvd.mp
      push_cast
      simpa only [neg_add_cancel] using hr.add_right ((A:ℤ)^k)
    have hpos : 0<2^u+A^k := by positivity
    have hsum : 2^u+A^k=B^c := by
      obtain ⟨l,hl⟩ := hz
      have hl' : l=1 := by
        by_contra hn
        have h2 : 2≤l := by
          by_contra! h
          rw [show l=0 by omega,mul_zero] at hl
          omega
        have := Nat.mul_le_mul_left (B^c) h2
        omega
      rwa [hl',mul_one] at hl
    have ok : Odd k := by
      have := Nat.odd_iff.mp ob
      have := dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) a
      exact Nat.odd_iff.mpr (by omega)
    have hk4 : A^k%4=3 := by
      obtain ⟨j,hj⟩ := ok
      have h2 : A^2 ≡ 1 [MOD 4] := by
        change A^2%4=1%4
        rw [Nat.pow_mod,hA4]
      rw [hj,pow_succ,pow_mul]
      have h3 := (h2.pow j).mul_right A
      rw [one_pow,one_mul] at h3
      exact Eq.trans h3 hA4
    have hh : B^c%4=1 := by rw [Nat.pow_mod,hB4,one_pow]; decide
    omega
  rw [h.neg_one_pow,mul_neg_one] at hr
  have he' : 2^u ≡ A^k [MOD B^c] := Int.natCast_modEq_iff.mp (by
    push_cast
    simpa only [neg_neg] using hr.neg)
  change 2^u%(B^c)=A^k%(B^c) at he'
  rw [Nat.mod_eq_of_lt ht',Nat.mod_eq_of_lt hk] at he'
  have := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega : A%2=1)).pow (n:=k))
  omega

end Stage101
