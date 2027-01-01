import GapRank98

/-! Elimination of the common odd base at a shared modulus. -/
namespace Stage99
set_option maxHeartbeats 1500000

def diffFlip99 (i j : ℕ) := (i-j)+(j-i)

private theorem removePowers {m x i j k l : ℕ} {s : ℤ}
    (hs : s=1 ∨ s= -1) (hk : s^k=s) (hl : s^l=s)
    (hi : (2:ℤ)^i*x^k ≡ s [ZMOD (m:ℤ)])
    (hj : (2:ℤ)^j*x^l ≡ s [ZMOD (m:ℤ)]) :
    2^(i*l) ≡ 2^(j*k) [MOD m] := by
  have ha := (hi.pow l).mul_left ((2:ℤ)^(j*k))
  have hb := (hj.pow k).mul_left ((2:ℤ)^(i*l))
  rw [hl,mul_pow,←pow_mul,←pow_mul,←mul_assoc,mul_comm ((2:ℤ)^(j*k))] at ha
  rw [hk,mul_pow,←pow_mul,←pow_mul,←mul_assoc,mul_comm l k] at hb
  have H := hb.symm.trans ha
  apply Int.natCast_modEq_iff.mp
  push_cast
  rcases hs with rfl|rfl
  · simpa only [mul_one] using H
  simpa only [mul_neg_one,neg_neg] using H.neg

private theorem fromPowers {m i j : ℕ} (hm : Odd m) (h : 2^i ≡ 2^j [MOD m]) :
    m ∣ 2^(diffFlip99 i j)-1 := by
  have aux {a b : ℕ} (hle : a≤b) (he : 2^a ≡ 2^b [MOD m]) :
      m ∣ 2^(b-a)-1 := by
    have hc := (Nat.coprime_two_left.mpr hm).symm.pow_right a
    apply (Nat.modEq_iff_dvd' (show 1≤2^(b-a) by exact Nat.pow_pos (by decide))).mp
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    rwa [mul_one,←pow_add,Nat.add_sub_of_le hle]
  unfold diffFlip99
  rcases le_total i j with hi|hj
  · rw [Nat.sub_eq_zero_of_le hi,zero_add]
    exact aux hi h
  rw [Nat.sub_eq_zero_of_le hj,add_zero]
  exact aux hj h.symm

theorem flipMinus99 {m x i j k l : ℕ} (hm : Odd m) (hk : Odd k) (hl : Odd l)
    (hi : m∣2^i*x^k+1) (hj : m∣2^j*x^l+1) :
    m∣2^(diffFlip99 (i*l) (j*k))-1 := by
  apply fromPowers hm
  have h {r t : ℕ} (h : m∣2^r*x^t+1) :
      (2:ℤ)^r*x^t ≡ -1 [ZMOD (m:ℤ)] := by
    have hd := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr h)
    push_cast at hd
    apply Int.ModEq.add_right_cancel' 1
    rwa [neg_add_cancel]
  exact removePowers (Or.inr rfl) hk.neg_one_pow hl.neg_one_pow (h hi) (h hj)

theorem flipPlus99 {m x i j k l : ℕ} (hm : Odd m)
    (hi : 2^i*x^k ≡ 1 [MOD m]) (hj : 2^j*x^l ≡ 1 [MOD m]) :
    m∣2^(diffFlip99 (i*l) (j*k))-1 := by
  have h1 := Int.natCast_modEq_iff.mpr hi
  have h2 := Int.natCast_modEq_iff.mpr hj
  push_cast at h1 h2
  exact fromPowers hm (removePowers (Or.inl rfl) (one_pow k) (one_pow l) h1 h2)

end Stage99
