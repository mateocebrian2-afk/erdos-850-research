import Cross99

/-! A quantitative lower bound for the determinant of the odd exponents. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 1500000

private theorem half100 {z n : ℕ} (h : 2*n ≤ z+1) : (z+1)^n ≤ 2*z^n := by
  have hh (i : ℕ) : (z+1)^(i+1) ≤ (z+1)*z^i + i*(z+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hm := Nat.mul_le_mul_right z ih
      have ha := Nat.mul_le_mul_left i
        (Nat.mul_le_mul_left ((z+1)^i) (Nat.le_succ z))
      rw [pow_succ (z+1) (i+1),pow_succ z]
      nlinarith only [hm,ha, pow_succ (z+1) i, Nat.mul_le_mul_left i
        (show (z+1)^i*z ≤ (z+1)^(i+1) by rw [pow_succ]; gcongr; omega)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos z)
  have hk := hh n
  rw [pow_succ] at hk
  nlinarith only [hk, Nat.mul_le_mul_right ((z+1)^n) h]

theorem nearPower100 {z n : ℕ} (h : n ≤ z) : (z+1)^n ≤ 4*z^n := by
  have hi := half100 (z:=z) (n:=n/2) (by omega)
  have hj := half100 (z:=z) (n:=n-n/2) (by omega)
  have ht := Nat.mul_le_mul hi hj
  rw [←pow_add,mul_mul_mul_comm,←pow_add,show n/2+(n-n/2)=n by omega] at ht
  exact ht

theorem detGap100 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (ha : 0<a) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (h1 : A^(min a b) ∣ 2^(v*d)-1) (h2 : B^(min c d) ∣ 2^(u*a)-1)
    (hdA : d<A) :
    b*c + max (min a b) (min c d) < a*d := by
  have hm := Nat.one_lt_pow (show v*d ≠ 0 by positivity) (show 1<2 by decide)
  have hn := Nat.one_lt_pow (show u*a ≠ 0 by positivity) (show 1<2 by decide)
  have ht : A^(min a b)<2^(v*d) := by
    have := Nat.le_of_dvd (by omega : 0<2^(v*d)-1) h1
    omega
  have hk : B^(min c d)<2^(u*a) := by
    have := Nat.le_of_dvd (by omega : 0<2^(u*a)-1) h2
    omega
  have hz : B^c ≤ A^a := by
    have := Nat.mul_le_mul_right (B^c) (Nat.one_lt_pow (by omega : v≠0) (by decide : 1<2))
    have : 0<B^c := by positivity
    omega
  have hr : 2^u*A^b < B^d := by omega
  have hp := Nat.pow_lt_pow_left hr hc.ne'
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul B,mul_comm d c,pow_mul B c] at hp
  have h4 : 4≤2^(u*c) := Nat.pow_le_pow_right (by decide : 0<2)
    (hu.trans (Nat.le_mul_of_pos_right _ hc))
  have hl : b*c+min a b < a*d := by
    apply (Nat.pow_lt_pow_iff_right hA).mp
    have hh := nearPower100 (n:=d) (z:=A^a) (by
      exact hdA.le.trans (Nat.le_self_pow ha.ne' _))
    rw [he,mul_pow,←pow_mul,←pow_mul] at hh
    apply Nat.lt_of_mul_lt_mul_left (a:=4)
    rw [pow_add]
    calc
      _ ≤ 2^(u*c)*A^(b*c)*A^(min a b) := by rw [mul_assoc]; gcongr
      _ < (B^c)^d*2^(v*d) := Nat.mul_lt_mul_of_lt_of_lt hp ht
      _ ≤ _ := by rwa [mul_comm,←pow_mul,pow_mul A]
  have hl' : b*c+min c d < a*d := by
    apply (Nat.pow_lt_pow_iff_right hB).mp
    rw [pow_add,mul_comm b c,pow_mul,mul_comm a d,pow_mul]
    have hq := Nat.pow_lt_pow_left hr ha.ne'
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm b a,pow_mul A a,mul_comm] at hq
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hz b) hk.le).trans_lt hq
  omega

end Stage100
