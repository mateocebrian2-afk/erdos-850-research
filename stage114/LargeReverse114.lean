import CenterReverse114
import PairReverse114

/-! If the central numerator divides D, the endpoint product exceeds
the entire reverse defect. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

theorem largeReverse114 {u v d n g L Q : ℕ} (hu : 0<u) (hd : 0<d) (hdn : d<n)
    (hun : u<n) (h6 : 6≤g) (hcn : d.Coprime n) (hnu : n.Coprime u)
    (hne : u≠v) (ev : v=d*L) (eg : u*d^2*g^2+v=L*n+u)
    (eq : Q=L+u*(n+d)*g^2) (hin : ∀ p : ℕ, p.Prime → p∣d → p∣g)
    (hdiv : n∣u-v+(v-u)) :
    4*n≤u*g^2 ∧ 4*n^2<Q := by
  have hn : 0<n := by omega
  have hh : u+n≤v := by
    have hD := Nat.le_of_dvd (show 0<u-v+(v-u) by omega) hdiv
    omega
  have hD : n∣u*d^2*g^2 := by
    rw [show u*d^2*g^2=L*n-(u-v+(v-u)) by omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) hdiv
  have hng : n∣g^2 := (hnu.mul_right (hcn.symm.pow_right 2)).dvd_of_dvd_mul_left hD
  have h4 : 4*n≤u*g^2 := by
    by_cases h : d=1
    · subst d
      simp only [one_mul,one_pow,mul_one] at eg ev
      rw [←ev] at eg
      by_cases hn' : 4≤n
      · have ht := Nat.mul_le_mul_right (n-1) hh
        have h1 := Nat.mul_le_mul_left n hu
        have h2 := Nat.mul_le_mul_right n hn'
        have e1 : (n-1+1)*(u+n)=n*(u+n) := by rw [Nat.sub_add_cancel hn]
        have e2 : (n-1+1)*v=n*v := by rw [Nat.sub_add_cancel hn]
        linarith only [ht,h1,h2,e1,e2,eg]
      have h1 := Nat.pow_le_pow_left h6 2
      have h2 := Nat.le_mul_of_pos_left (g^2) hu
      omega
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
    have hp2 := pow_dvd_pow_of_dvd (hin p hp hpd) 2
    have hco := (hcn.of_dvd_left hpd).pow_left 2
    have h1 := Nat.le_of_dvd (show 0<g^2 by positivity) (hco.mul_dvd_of_dvd_of_dvd hp2 hng)
    exact le_trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hp.two_le 2))
      (h1.trans (Nat.le_mul_of_pos_left _ hu))
  refine ⟨h4,?_⟩
  have h5 := Nat.mul_le_mul_right n h4
  have hp : 0<u*d*g^2 := by positivity
  linarith only [h5,hp,eq,Nat.zero_le L]

end Stage114
