import Core44
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace Erdos850.N44
set_option maxHeartbeats 1500000

def extendedPeriod : ℕ := 62605927448064000*31*37*41*43*47

/-- All five extra factors can be introduced via auxiliary primes below
    the existing unconditional lower bound on p. -/
theorem periodChoice :
    2*H*H < extendedPeriod ∧
    665280∣extendedPeriod ∧
    ([311,149,83,173,283] : List ℕ).all
      (fun l => decide (l.Prime ∧ 3<l ∧ l<100000000 ∧ l-1∣extendedPeriod)) = true := by
  native_decide

/-- Cap-adaptive projective reconstruction.  At a chart (A,z) for modulus M,
    the bounded primitive slope B/D gives a convergent of z/(M/A).
    This is the completeness step permitting a Euclidean reconstruction
    rather than an iteration over all multipliers. -/
theorem convergentChart {B D M A r v z : ℕ}
    (hB : B=A*v) (hM : M=A*r) (hA : 0<A) (hr : 0<r) (hv : 0<v)
    (hD : 0<D) (hDB : D<B) (hcap : B<H) (hMbig : 2*H*H<M)
    (hco : B.Coprime D) (hz : D ≡ v*z [MOD r]) :
    let k := (v*z)/r
    ∃ n : ℕ, ((k:ℚ)/v) = ((z:ℝ)/r).convergent n ∧
      D=(v*z)%r ∧ ((k:ℚ)/v).den=v := by
  dsimp only
  let k := (v*z)/r
  have hMbig' : 2*(H*H)<M := by simpa only [mul_assoc] using hMbig
  have hres := (chartResidue hA hB hDB hcap hM (by omega : H*H≤M) hz).2
  have heq : D+r*k=v*z := by
    rw [hres]
    exact Nat.mod_add_div _ _
  have hvB : v∣B := by rw [hB]; exact dvd_mul_left _ _
  have hkv : k.Coprime v := by
    apply Nat.coprime_of_dvd
    intro l hl hk' hv'
    have h1 := dvd_mul_of_dvd_right hk' r
    have h2 := dvd_mul_of_dvd_left hv' z
    rw [←heq] at h2
    have hld := (Nat.dvd_add_iff_left h1).mpr h2
    exact hl.coprime_iff_not_dvd.mp (hco.of_dvd_right hld).symm (hv'.trans hvB)
  have hdenZ := Rat.den_div_eq_of_coprime (a:=(k:ℤ)) (b:=(v:ℤ))
    (by exact_mod_cast hv) (by simpa using hkv)
  have hdenZ' : ((((k:ℚ)/v).den:ℕ):ℤ)=(v:ℤ) := by
    simpa only [Int.cast_natCast] using hdenZ
  have hden : ((k:ℚ)/v).den=v := Int.ofNat_inj.mp hdenZ' 
  have hcrit : 2*D*v<r := by
    have ht : D*B<H*H := Nat.mul_lt_mul_of_lt_of_lt (hDB.trans hcap) hcap
    have ht' : 2*D*B<M := by rw [mul_assoc]; omega
    rw [hB,hM] at ht'
    have E : 2*D*(A*v)=A*(2*D*v) := by ring
    rw [E] at ht'
    exact (Nat.mul_lt_mul_left hA).mp ht'
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hvR : (0:ℝ)<v := by exact_mod_cast hv
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have heqR : (D:ℝ)+(r:ℝ)*(k:ℝ)=(v:ℝ)*(z:ℝ) := by exact_mod_cast heq
  have hcritR : (2:ℝ)*(D:ℝ)*(v:ℝ)<r := by exact_mod_cast hcrit
  have hdiff : (z:ℝ)/r - (k:ℝ)/v = (D:ℝ)/(r*v) := by
    field_simp
    linarith
  let Q : ℚ := (k:ℚ)/v
  have hQ : (Q:ℝ) = (k:ℝ)/v := by simp [Q, Rat.cast_div]
  have happ : |(z:ℝ)/r - (Q:ℝ)| < 1 / (2 * (Q.den:ℝ)^2) := by
    rw [show Q.den=v from hden,hQ,hdiff, abs_of_nonneg (by positivity)]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_lt_mul_of_pos_right hcritR hvR
    nlinarith
  obtain ⟨n,hn⟩ := Real.exists_rat_eq_convergent happ
  exact ⟨n,hn,hres,hden⟩

end Erdos850.N44
#print axioms Erdos850.N44.periodChoice
#print axioms Erdos850.N44.convergentChart
