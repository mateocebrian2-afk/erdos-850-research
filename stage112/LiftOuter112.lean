import TripleOuter112
import Outer112

/-! A necessary square class in the exceptional endpoint at 3. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2400000

theorem liftOuter112 {x y i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i=0 ∨ i=2)
    (hsize : k≤5 ∨ 3^k*(x+2)<y) :
    ∃ p : ℕ, rise106 x y i p 1 ∧ (p=3 → (x+i).factorization p+k<(y+i).factorization p) := by
  have hd : ¬y+i∣3^k*(x+i) := by
    intro h
    rcases hsize with h5|hlt
    · have h3 : 3∣x+i := by
        by_contra h3
        have hn : ¬3∣y+i := mt (hs i (by omega) 3 Nat.prime_three).mpr h3
        have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.pow_right k
        have := Nat.le_of_dvd (show 0<x+i by omega) (hc.dvd_of_dvd_mul_left h)
        omega
      obtain ⟨l,hl⟩ := h
      have hh := tripleOuter112 hx hxy hs hi (by positivity) h3 hl
      have he := Nat.pow_le_pow_right (by decide : 0<3) h5
      omega
    have := Nat.le_of_dvd (show 0<3^k*(x+i) by positivity) h
    have := Nat.mul_le_mul_left (3^k) (show x+i≤x+2 by omega)
    omega
  obtain ⟨p,hp,h⟩ : ∃ p : ℕ, p.Prime ∧ (3^k*(x+i)).factorization p < (y+i).factorization p := by
    by_contra! h
    exact hd ((Nat.factorization_prime_le_iff_dvd (by omega) (by positivity)).mp h)
  rw [Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at h
  have hpy := (hp.dvd_iff_one_le_factorization (by omega : y+i≠0)).mpr (by omega)
  refine ⟨p,⟨hp,(hs i (by omega) p hp).mpr hpy,by omega⟩,?_⟩
  intro hp3
  have := Nat.mul_le_mul_left k (hp.factorization_pos_of_dvd (by decide : (3:ℕ)≠0)
    (show p∣3 by rw [hp3]))
  omega

theorem squareOuter112 {x y u v i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hv : 0<v) (he : v*(y-x)=u*block95 x) (hi : i=0 ∨ i=2)
    (hr : (x+i).factorization 3+k<(y+i).factorization 3) :
    ∃ z : ℕ, z^2+4*u*v ≡ u^2 [MOD 3^(k+1)] := by
  obtain ⟨m,hm,h⟩ := dataOuter112 hx hxy he hi
  let Z := 2*u+v+u*((x+i)*m)
  have hz : 0<Z := by unfold Z;positivity
  change v*(y+i)=(x+i)*Z at h
  have hh := congrArg (fun z : ℕ => z.factorization 3) h
  dsimp only at hh
  rw [Nat.factorization_mul hv.ne' (by omega),Finsupp.add_apply,Nat.factorization_mul
    (by omega) hz.ne',Finsupp.add_apply] at hh
  have hpz : 3^(k+1)∣Z := (Nat.prime_three.pow_dvd_iff_le_factorization hz.ne').mpr (by omega)
  have hid : (x+i+m)^2=4*((x+i)*m)+9 := by
    rcases hm with hm|hm
    · rw [hm];ring
    rw [←hm];ring
  refine ⟨u*(x+i+m),?_⟩
  rw [show (u*(x+i+m))^2+4*u*v=u^2+4*u*Z by rw [mul_pow,hid];unfold Z;ring]
  simpa only [add_zero] using (dvd_mul_of_dvd_right hpz (4*u)).modEq_zero_nat.add_left (u^2)

end Stage112
