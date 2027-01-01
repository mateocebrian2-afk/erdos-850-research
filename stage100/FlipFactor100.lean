import FlipGrowth100
import GapPower98

/-! A least-prime-factor obstruction for the Mersenne case d=1. -/
namespace Stage100
set_option maxHeartbeats 1500000

theorem mersenneBound100 {A u v c : ℕ} (hv : 0<v) (hA : A+1=2^v)
    (hd : A∣2^u*c+1) : A≤2*c+1 := by
  obtain ⟨s,hs,hk⟩ : ∃ s : ℕ, s<v ∧ v∣s+u := by
    have := Nat.mod_lt u hv
    have hg := Nat.mod_add_div u v
    by_cases h : u%v=0
    · exact ⟨0,hv,u/v,by omega⟩
    exact ⟨v-u%v,by omega,u/v+1,by rw [mul_add,mul_one]; omega⟩
  have hm : 2^(s+u) ≡ 1 [MOD A] := by
    obtain ⟨m,hm⟩ := hk
    have h : 2^v ≡ 1 [MOD A] := by exact ((Nat.modEq_iff_dvd' (by omega : 1≤2^v)).mpr (by rw [←hA,Nat.add_sub_cancel])).symm
    rw [hm,pow_mul]
    simpa using h.pow m
  have h0 := Nat.modEq_zero_iff_dvd.mpr hd
  have h1 := (hm.mul_right c).add_right (2^s)
  rw [one_mul,pow_add,mul_assoc,show 2^s*(2^u*c)+2^s=2^s*(2^u*c+1) by ring] at h1
  have h2 := Nat.le_of_dvd (by positivity : 0<c+2^s)
    (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans (by
      simpa only [mul_zero] using h0.mul_left (2^s))))
  have h3 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : s+1≤v)
  rw [pow_succ] at h3
  omega

private theorem factorLTE {A a c q : ℕ} (hA : 1<A) (ha : Odd a)
    (hq : q.Prime) (ho : Odd q) (hc : 0<c)
    (hdiv : q^c∣A^a+1) (hcop : Nat.Coprime A q) :
    ∃ h : ℕ, h∣a ∧ 2*h<q ∧ q^c≤a*(A^h+1) := by
  let r := (q-1)/2
  have hr : q-1=2*r := by have := Nat.odd_iff.mp ho; unfold r; omega
  let h := Nat.gcd a r
  have hp := ha.pos
  have hhp : 0<h := Nat.gcd_pos_of_pos_left _ hp
  have hhr : h∣r := Nat.gcd_dvd_right _ _
  have hha : h∣a := Nat.gcd_dvd_left _ _
  obtain ⟨s,he⟩ := hha
  have hs : Odd s := by
    rw [he] at ha
    exact (Nat.odd_mul.mp ha).2
  have hqA : q∣A^a+1 := (dvd_pow_self _ hc.ne').trans hdiv
  have hq' := hq.two_le
  have h1 : q∣A^(2*a)-1 := by
    rw [mul_comm,pow_mul,show (A^a)^2-1=(A^a-1)*(A^a+1) by
      have hh := Nat.one_lt_pow hp.ne' hA
      nlinarith only [Nat.sub_add_cancel hh.le,congrArg (· * (A^a+1)) (Nat.sub_add_cancel hh.le),
        Nat.sub_add_cancel (show 1≤(A^a)^2 from Nat.pow_pos hh.le)]]
    exact dvd_mul_of_dvd_right hqA _
  have h2 := (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<A))).mp (Nat.ModEq.pow_totient hcop).symm
  rw [Nat.totient_prime hq,hr] at h2
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,mul_comm 2,pow_mul] at h3
  have hx := Nat.one_lt_pow hhp.ne' hA
  have h4 : q∣A^h+1 := by
    have hh : q∣(A^h-1)*(A^h+1) := by
      change q∣(A^h)^2-1 at h3
      rwa [show (A^h-1)*(A^h+1)=(A^h)^2-1 by
        nlinarith only [Nat.sub_add_cancel hx.le,congrArg (· * (A^h+1)) (Nat.sub_add_cancel hx.le),
          Nat.sub_add_cancel (show 1≤(A^h)^2 from Nat.pow_pos hx.le)]]
    rcases hq.dvd_mul.mp hh with h|hh'
    · have h0 := h.trans (Nat.pow_sub_one_dvd_pow_sub_one A (show Nat.gcd a r∣a from Nat.gcd_dvd_left _ _))
      have ht := Nat.dvd_sub hqA h0
      have hA' := Nat.one_lt_pow hp.ne' hA
      rw [show A^a+1-(A^a-1)=2 by omega] at ht
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
      exact (by have := Nat.odd_iff.mp ho; omega)
    exact hh'
  letI : Fact q.Prime := ⟨hq⟩
  have hx' : ¬q∣A^h := fun hh => hq.not_dvd_one ((Nat.dvd_add_right hh).mp h4)
  have ht := padicValNat.pow_add_pow ho h4 hx' hs
  rw [one_pow,←pow_mul,←he,←Nat.factorization_def _ hq,←Nat.factorization_def _ hq,
    ←Nat.factorization_def _ hq] at ht
  have h5 := (hq.pow_dvd_iff_le_factorization (by positivity)).mp hdiv
  have h6 : q^c∣(A^h+1)*s := by
    apply (hq.pow_dvd_iff_le_factorization (by have := hs.pos; positivity)).mpr
    rw [Nat.factorization_mul (by positivity) hs.pos.ne', Finsupp.add_apply,←ht]
    exact h5
  have h7 := Nat.le_of_dvd (by have := hs.pos; positivity) h6
  have h8 : s≤a := by rw [he]; exact Nat.le_mul_of_pos_left _ hhp
  have h9 := Nat.le_of_dvd (by omega : 0<r) hhr
  exact ⟨h,⟨s,he⟩,by omega,h7.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h8)⟩


theorem mersenneNoComposite100 {A B a c : ℕ} (hA : 3≤A) (hB : 1<B) (hB4 : B%4=1)
    (hab : Nat.Coprime A B) (ha : Odd a) (hc : 64≤c) (hb : B≤a*A)
    (hac : A≤2*c+1) (hca : c<a) (he : A^a+1=(A+1)*B^c) : B.Prime := by
  by_contra hn
  let q := B.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q∣B := Nat.minFac_dvd _
  have hqs : q^2≤B := Nat.minFac_sq_le_self (by omega) hn
  have hqo : Odd q := by
    rcases hq.eq_two_or_odd with h|h
    · rw [h] at hqd; omega
    exact Nat.odd_iff.mpr h
  have hq3 : 3≤q := by have := hq.two_le; have := Nat.odd_iff.mp hqo; omega
  have hqt : q^c∣A^a+1 := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqd _) _
  obtain ⟨r,hr,hlt,ht⟩ := factorLTE (by omega : 1<A) ha hq hqo (by omega : 0<c) hqt
    (Nat.Coprime.of_dvd_right hqd hab)
  have han : r≠a := by
    intro heq
    rw [heq] at hlt
    nlinarith [Nat.mul_le_mul_left a (by omega : A≤2*a)]
  obtain ⟨s,hs⟩ := hr
  have ho : Odd s := by rw [hs] at ha; exact (Nat.odd_mul.mp ha).2
  have hs3 : 3≤s := by
    have := Nat.odd_iff.mp ho
    have : s≠1 := by intro h; rw [h,mul_one] at hs; omega
    omega
  exact compositeEst100 hc hA hac hb he hq3 hlt
    ((Nat.mul_le_mul_right _ hs3).trans_eq ((mul_comm s r).trans hs.symm)) ht

end Stage100
