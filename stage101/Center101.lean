import Direction100

/-! A short representative of the inverse of `B^c` modulo `A^b`. -/
namespace Stage101

/-- If `B^d = 1` modulo `m` and all powers through `d-1` are at most `m`,
any positive inverse representative at most `m` is one of those powers. -/
theorem complement101 {B c d m t : ℕ} (hB : 0 < B) (hd : 0 < d)
    (ht : 0 < t) (htm : t ≤ m) (hb : B^(d-1) ≤ m)
    (he : t * B^c ≡ 1 [MOD m]) (hf : B^d ≡ 1 [MOD m]) :
    ∃ k < d, t = B^k := by
  obtain ⟨k,hk,hdiv⟩ : ∃ k < d, d ∣ c+k := by
    have hr := Nat.mod_lt c hd
    have heq := Nat.div_add_mod c d
    by_cases hz : c%d=0
    · exact ⟨0,hd,c/d,by omega⟩
    · exact ⟨d-c%d,by omega,c/d+1,by rw [mul_add,mul_one]; omega⟩
  obtain ⟨j,hj⟩ := hdiv
  have hm : t ≡ B^k [MOD m] := calc
    t = t * 1 := (mul_one t).symm
    _ ≡ t * (B^d)^j [MOD m] := by
      simpa only [one_pow] using (hf.pow j).symm.mul_left t
    _ = t * B^c * B^k := by rw [←pow_mul,←hj,pow_add,mul_assoc]
    _ ≡ B^k [MOD m] := by simpa only [one_mul] using he.mul_right (B^k)
  have hlo := Nat.pow_pos hB (n := k)
  have hhi := (Nat.pow_le_pow_right hB (by omega : k ≤ d-1)).trans hb
  exact ⟨k,hk,Nat.le_antisymm (hm.le_of_lt_add (by omega))
    (hm.symm.le_of_lt_add (by omega))⟩

/-- The orientation `b < a` is impossible when `d` is odd. -/
theorem center101 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (hb : 0<b) (hd : 2≤d) (od : Odd d) (hv : 0<v)
    (ht : 2^v<A) (hba : b<a)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) : False := by
  have h1 : 2^v * B^c ≡ 1 [MOD A^b] := by
    rw [←he]
    simpa only [zero_add] using (pow_dvd_pow A hba.le).modEq_zero_nat.add_right 1
  have h2 : B^d ≡ 1 [MOD A^b] := by
    rw [hf]
    simpa only [zero_add] using (dvd_mul_left (A^b) (2^u)).modEq_zero_nat.add_right 1
  have htm : 2^v ≤ A^b := ht.le.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<A) (show 1≤b from hb))
  obtain ⟨k,_,heq⟩ := complement101 (by omega : 0<B) (by omega : 0<d)
    (by positivity) htm (Stage100.oddStep100 oA hB h4 hd od hf).2 h1 h2
  have hodd := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega : B%2=1)).pow (n := k))
  have heven : 2 ∣ B^k := heq ▸ dvd_pow_self 2 hv.ne'
  omega

end Stage101
