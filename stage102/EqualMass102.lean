import Spread99
import Window99

/-! A common square-root residue allows cancellation for any pair of
exponents of the same parity, including a zero exponent on the left. -/
namespace Stage102
open Stage99
set_option maxHeartbeats 1500000

theorem floor102 {M Z k h : ℕ} (hm : 0<M) (hk : 0<k)
    (hz : Z^k≤2^h) (hl : M<Z) : bits99 M k ≤ h := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  exact ((Nat.pow_log_le_self _ (pow_pos hm k).ne').trans_lt
    (Nat.pow_lt_pow_left hl hk.ne')).trans_le hz

private theorem massFloor102 {M Z k : ℕ} (hm : 0<M) (hk : 0<k)
    (hz : 1<Z) (he : Z^2 ≡ 1 [MOD M]) {S : Finset ℕ} {w : ℕ → ℕ}
    (hs : Z.primeFactors ⊆ S) (hw : ∀ p∈S, p^k≤2^(w p)) :
    bits99 M k ≤ 2*mass99 S w Z := by
  have h1 := Nat.one_lt_pow (by decide : 2≠0) hz
  have hh : M<Z^2 := by
    have := Nat.le_of_dvd (by omega : 0<Z^2-1) ((Nat.modEq_iff_dvd' h1.le).mp he.symm)
    omega
  apply floor102 hm hk _ hh
  rw [←pow_mul,mul_comm 2 k,pow_mul,mul_comm 2 (mass99 S w Z),pow_mul]
  exact Nat.pow_le_pow_left (massUpper99 (by omega) hs hw) _

private theorem sameGap102 {M u v : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hc : M.Coprime u) (he : u ≡ v [MOD M]) :
    M<frac99 u v ∨ M<frac99 v u := by
  let G := u.gcd v
  have ha : G*frac99 u v=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : G*frac99 v u=v := by
    unfold G frac99
    rw [Nat.gcd_comm u v,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hs : frac99 u v ≡ frac99 v u [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_right (Nat.gcd_dvd_left u v)).gcd_eq_one
    rwa [ha,hb]
  have h1 := fracPos99 (v:=v) hu
  have h2 := fracPos99 (v:=u) hv
  have hl : frac99 u v ≠ frac99 v u := by
    intro ht
    exact hne (ha.symm.trans ((congrArg (G*·) ht).trans hb))
  rcases lt_or_gt_of_ne hl with h|h
  · have := Nat.le_of_dvd (by omega : 0<frac99 v u-frac99 u v)
      ((Nat.modEq_iff_dvd' h.le).mp hs)
    omega
  have := Nat.le_of_dvd (by omega : 0<frac99 u v-frac99 v u)
    ((Nat.modEq_iff_dvd' h.le).mp hs.symm)
  omega

theorem equalMass102 {M X Y k : ℕ} (hm : 0<M) (hx : 1<X) (hy : 1<Y)
    (hi : ∀ s r : ℕ, 0<s → 0<r → X^s≠Y^r)
    (he : X^2 ≡ 1 [MOD M]) (hf : X ≡ Y [MOD M])
    {S : Finset ℕ} (hs : X.primeFactors ⊆ S) (ht : Y.primeFactors ⊆ S)
    {w : ℕ → ℕ} (hk : 0<k) (hw : ∀ p∈S, p^k≤2^(w p)) :
    let A := mass99 S w X
    let B := mass99 S w Y
    let W := width99 S w X Y
    let L := bits99 M k
    L≤2*A ∧ L≤2*B ∧ 0<W ∧ ∀ r s e : ℕ, 0<r → (r%2=s%2 ∨ X ≡ 1 [MOD M]) →
      r*B≤s*A+e → s*A≤r*B+e → A*L≤r*W+e*A := by
  have hY : Y^2 ≡ 1 [MOD M] := (hf.symm.pow 2).trans he
  have hx' : 0<X := by omega
  have hy' : 0<Y := by omega
  have hh := spread99 hm hx hy hi he hY hs ht hk hw
  refine ⟨massFloor102 hm hk hx he hs hw,massFloor102 hm hk hy hY ht hw,by omega,?_⟩
  intro r s e hr hpar hB hA
  have hne : Y^r≠X^s := by
    rcases Nat.eq_zero_or_pos s with rfl|hs'
    · rw [pow_zero]
      exact (Nat.one_lt_pow hr.ne' hy).ne'
    exact (hi s r hs' hr).symm
  have hpow (n : ℕ) : X^n ≡ X^(n%2) [MOD M] := by
    conv_lhs => rw [←Nat.div_add_mod n 2,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (he.pow (n/2)).mul_right (X^(n%2))
  have hmod : Y^r ≡ X^s [MOD M] := by
    apply (hf.symm.pow r).trans
    rcases hpar with hpar|hpar
    · apply (hpow r).trans
      rw [hpar]
      exact (hpow s).symm
    exact (hpar.pow r).trans (by simpa only [one_pow] using (hpar.pow s).symm)
  have hc : M.Coprime Y := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    exact (hY.dvd_iff (Nat.gcd_dvd_left _ _)).mp (dvd_pow (Nat.gcd_dvd_right _ _) (by decide : 2≠0))
  have hu := pow_pos hy' r
  have hv := pow_pos hx' s
  have hb : bits99 M k ≤ max (mass99 S w (frac99 (Y^r) (X^s)))
      (mass99 S w (frac99 (X^s) (Y^r))) := by
    rcases sameGap102 hu hv hne (hc.pow_right r) hmod with h|h
    · have hhh := massUpper99 (fracPos99 (v:=X^s) hu) ((fracSupp99 hy' r).trans ht) hw
      exact (floor102 hm hk hhh h).trans (le_max_left _ _)
    have hhh := massUpper99 (fracPos99 (v:=Y^r) hv) ((fracSupp99 hx' s).trans hs) hw
    exact (floor102 hm hk hhh h).trans (le_max_right _ _)
  exact (Nat.mul_le_mul_left _ hb).trans (widthApprox99 hx' hy' hB hA)

end Stage102
