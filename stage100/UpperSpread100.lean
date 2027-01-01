import UpperMass100
import UpperSquare100

/-! The two entries have the same residue. Choosing exponents in one
congruence class lets us remove the square from the fraction bound. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 1500000

private theorem floorStep {M Z k a h : ℕ} (hm : 0<M) (hk : 0<k)
    (hz : Z^k≤2^a) (hl : M<Z^h) : bits99 M k ≤ h*a := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  calc
    2^Nat.log 2 (M^k) ≤ M^k := Nat.pow_log_le_self _ (pow_pos hm k).ne'
    _ < (Z^h)^k := Nat.pow_lt_pow_left hl hk.ne'
    _ = (Z^k)^h := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ (2^a)^h := Nat.pow_le_pow_left hz _
    _ = 2^(h*a) := by rw [←pow_mul,mul_comm a]

private theorem cancelFractions {M u v : ℕ} (hc : M.Coprime u)
    (h : u ≡ v [MOD M]) : frac99 u v ≡ frac99 v u [MOD M] := by
  have ha : u.gcd v*frac99 u v=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : u.gcd v*frac99 v u=v := by
    unfold frac99
    rw [Nat.gcd_comm u v,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  apply Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_right (Nat.gcd_dvd_left u v)).gcd_eq_one
  rwa [ha,hb]

private theorem notEqualFractions {u v : ℕ} (hne : u≠v) : frac99 u v ≠ frac99 v u := by
  intro he
  apply hne
  calc
    u = u.gcd v*frac99 u v := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    _ = v := by rw [he,Nat.gcd_comm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem fractionStep100 {M u v : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hc : M.Coprime u) (h : u ≡ v [MOD M]) :
    M<frac99 u v ∨ M<frac99 v u := by
  have hs := cancelFractions hc h
  have h1 := fracPos99 (v:=v) hu
  have h2 := fracPos99 (v:=u) hv
  rcases lt_or_gt_of_ne (notEqualFractions hne) with he|he
  · have := Nat.le_of_dvd (by omega : 0<frac99 v u-frac99 u v)
      ((Nat.modEq_iff_dvd' he.le).mp hs)
    omega
  have := Nat.le_of_dvd (by omega : 0<frac99 u v-frac99 v u)
    ((Nat.modEq_iff_dvd' he.le).mp hs.symm)
  omega

private theorem spreadOriented {M X Y k h : ℕ} (hm : 0<M) (hx : 1<X) (hy : 1<Y)
    (hi : ∀ s r : ℕ, 0<s → 0<r → X^s≠Y^r) (hh : 0<h)
    (he : X^h ≡ 1 [MOD M]) (hf : Y ≡ X [MOD M])
    {S : Finset ℕ} (hs : X.primeFactors ⊆ S) (ht : Y.primeFactors ⊆ S)
    {w : ℕ → ℕ} (hk : 0<k) (hw : ∀ p∈S, p^k≤2^(w p))
    (hab : mass99 S w X≤mass99 S w Y) :
    (bits99 M k)^2 ≤ 2*h*width99 S w X Y := by
  have h1 := Nat.one_lt_pow hh.ne' hx
  have h2 : M<X^h := by
    have := Nat.le_of_dvd (by omega : 0<X^h-1) ((Nat.modEq_iff_dvd' h1.le).mp he.symm)
    omega
  have hx' : 0<X := by omega
  have hy' : 0<Y := by omega
  have hL := floorStep hm hk (massUpper99 hx' hs hw) h2
  have hl : 0<bits99 M k := Nat.succ_pos _
  have ha : 0<mass99 S w X := (Nat.pos_of_mul_pos_left (hl.trans_le hL))
  apply optimizeSquare100 ha hab hl hL
  intro r q e hr hB hA
  let s := r+h*q
  have hne : Y^r≠X^s := (hi s r (by unfold s; omega) hr).symm
  have hmod : Y^r ≡ X^s [MOD M] := by
    unfold s
    rw [pow_add,pow_mul]
    exact (hf.pow r).trans (by simpa only [one_pow,mul_one] using (he.pow q).symm.mul_left (X^r))
  have hc : M.Coprime (Y^r) := by
    apply Nat.Coprime.pow_right
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    exact (((hf.pow h).trans he).dvd_iff (Nat.gcd_dvd_left _ _)).mp
      (dvd_pow (Nat.gcd_dvd_right _ _) hh.ne')
  have hu := pow_pos hy' r
  have hv := pow_pos hx' s
  have hb : bits99 M k ≤ max (mass99 S w (frac99 (Y^r) (X^s)))
      (mass99 S w (frac99 (X^s) (Y^r))) := by
    rcases fractionStep100 hu hv hne hc hmod with h|h
    · have hhh := massUpper99 (fracPos99 (v:=X^s) hu) ((fracSupp99 hy' r).trans ht) hw
      have hh' := floorStep (h:=1) hm hk hhh (by rwa [pow_one])
      rw [one_mul] at hh'
      exact hh'.trans (le_max_left _ _)
    have hhh := massUpper99 (fracPos99 (v:=Y^r) hv) ((fracSupp99 hx' s).trans hs) hw
    have hh' := floorStep (h:=1) hm hk hhh (by rwa [pow_one])
    rw [one_mul] at hh'
    exact hh'.trans (le_max_right _ _)
  exact (Nat.mul_le_mul_left _ hb).trans (widthApprox99 hx' hy' hB hA)

theorem spreadStep100 {M X Y k h : ℕ} (hm : 0<M) (hx : 1<X) (hy : 1<Y)
    (hi : ∀ s r : ℕ, 0<s → 0<r → X^s≠Y^r) (hh : 0<h)
    (he : X^h ≡ 1 [MOD M]) (hf : Y ≡ X [MOD M])
    {S : Finset ℕ} (hs : X.primeFactors ⊆ S) (ht : Y.primeFactors ⊆ S)
    {w : ℕ → ℕ} (hk : 0<k) (hw : ∀ p∈S, p^k≤2^(w p)) :
    (bits99 M k)^2 ≤ 2*h*width99 S w X Y := by
  rcases le_total (mass99 S w X) (mass99 S w Y) with hab|hab
  · exact spreadOriented hm hx hy hi hh he hf hs ht hk hw hab
  rw [widthSymm99]
  exact spreadOriented hm hy hx (fun r s hr hs' => (hi s r hs' hr).symm)
    hh ((hf.pow h).trans he) hf.symm ht hs hk hw hab

end Stage100
