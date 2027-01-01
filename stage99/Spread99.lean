import Weight99
import Optimize99

/-! Any number of primes. An integer bound on the separation of two
valuation profiles with a common modulus of square roots of unity. -/
namespace Stage99
set_option maxHeartbeats 1500000

def bits99 (M k : ℕ) := Nat.log 2 (M^k)+1

private theorem floorBound {M Z k h : ℕ} (hm : 0<M) (hk : 0<k)
    (hz : Z^k≤2^h) (hl : M<Z^2) : bits99 M k ≤ 2*h := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  calc
    2^Nat.log 2 (M^k) ≤ M^k := Nat.pow_log_le_self _ (pow_pos hm k).ne'
    _ < (Z^2)^k := Nat.pow_lt_pow_left hl hk.ne'
    _ = (Z^k)^2 := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ (2^h)^2 := Nat.pow_le_pow_left hz _
    _ = 2^(2*h) := by rw [←pow_mul,mul_comm h]

private theorem coprimeSq {M z : ℕ} (h : z^2 ≡ 1 [MOD M]) : M.Coprime z := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.eq_one_of_dvd_one
  exact (h.dvd_iff (Nat.gcd_dvd_left _ _)).mp (dvd_pow (Nat.gcd_dvd_right _ _) (by decide : 2≠0))

theorem fractionGap99 {M u v : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (he : u^2 ≡ 1 [MOD M]) (hf : v^2 ≡ 1 [MOD M]) :
    M<(frac99 u v)^2 ∨ M<(frac99 v u)^2 := by
  let G := u.gcd v
  have ha : G*frac99 u v=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : G*frac99 v u=v := by
    unfold G frac99
    rw [Nat.gcd_comm u v,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hc : M.Coprime (G^2) := ((coprimeSq he).of_dvd_right (Nat.gcd_dvd_left u v)).pow_right _
  have hs : (frac99 u v)^2 ≡ (frac99 v u)^2 [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    rw [←mul_pow,←mul_pow,ha,hb]
    exact he.trans hf.symm
  have h1 := fracPos99 (v:=v) hu
  have h2 := fracPos99 (v:=u) hv
  have h3 := pow_pos h1 2
  have h4 := pow_pos h2 2
  have hl : (frac99 u v)^2 ≠ (frac99 v u)^2 := by
    intro ht
    have hh := Nat.pow_left_inj (by decide : 2≠0) |>.mp ht
    exact hne (ha.symm.trans ((congrArg (G*·) hh).trans hb))
  rcases lt_or_gt_of_ne hl with h|h
  · have := Nat.le_of_dvd (by omega : 0<(frac99 v u)^2-(frac99 u v)^2)
      ((Nat.modEq_iff_dvd' h.le).mp hs)
    omega
  have := Nat.le_of_dvd (by omega : 0<(frac99 u v)^2-(frac99 v u)^2)
    ((Nat.modEq_iff_dvd' h.le).mp hs.symm)
  omega

theorem spread99 {M X Y k : ℕ} (hm : 0<M) (hx : 1<X) (hy : 1<Y)
    (hi : ∀ s r : ℕ, 0<s → 0<r → X^s≠Y^r)
    (he : X^2 ≡ 1 [MOD M]) (hf : Y^2 ≡ 1 [MOD M])
    {S : Finset ℕ} (hs : X.primeFactors ⊆ S) (ht : Y.primeFactors ⊆ S)
    {w : ℕ → ℕ} (hk : 0<k) (hw : ∀ p∈S, p^k≤2^(w p)) :
    (bits99 M k)^2 < 24*width99 S w X Y := by
  have h1 := Nat.one_lt_pow (by decide : 2≠0) hx
  have hh : M<X^2 := by
    have := Nat.le_of_dvd (by omega : 0<X^2-1) ((Nat.modEq_iff_dvd' h1.le).mp he.symm)
    omega
  have hx' : 0<X := by omega
  have hy' : 0<Y := by omega
  have hL := floorBound hm hk (massUpper99 hx' hs hw) hh
  have hl : 0<bits99 M k := Nat.succ_pos _
  apply optimize99 (A:=mass99 S w X) (B:=mass99 S w Y) (by omega) hl hL
  intro r s e hr hB hA
  have hne : Y^r≠X^s := by
    rcases Nat.eq_zero_or_pos s with rfl|hs'
    · rw [pow_zero]
      exact (Nat.one_lt_pow hr.ne' hy).ne'
    exact (hi s r hs' hr).symm
  have power {z : ℕ} (h : z^2 ≡ 1 [MOD M]) (j : ℕ) : (z^j)^2 ≡ 1 [MOD M] := by
    rw [←pow_mul,mul_comm j,pow_mul]
    simpa only [one_pow] using h.pow j
  have hu := pow_pos hy' r
  have hv := pow_pos hx' s
  have hb : bits99 M k ≤ 2*max (mass99 S w (frac99 (Y^r) (X^s)))
      (mass99 S w (frac99 (X^s) (Y^r))) := by
    rcases fractionGap99 hu hv hne (power hf r) (power he s) with h|h
    · have hhh := massUpper99 (fracPos99 (v:=X^s) hu) ((fracSupp99 hy' r).trans ht) hw
      exact (floorBound hm hk hhh h).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
    have hhh := massUpper99 (fracPos99 (v:=Y^r) hv) ((fracSupp99 hx' s).trans hs) hw
    exact (floorBound hm hk hhh h).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  apply (Nat.mul_le_mul_left _ hb).trans
  rw [mul_left_comm _ 2]
  exact Nat.mul_le_mul_left _ (widthApprox99 hx' hy' hB hA)

end Stage99
