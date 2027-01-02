import GrowthOdd108

/-! A harmonic inequality for simultaneous upper bounds on endpoint multiplicity ratios. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

private theorem factorOdd108 {a b d k H : ℕ} (hH : 1≤H) (ha : 0<a) (had : a∣d) (hab : a∣b)
    (hu : b∣a^(k+1)) (h : a*H<b) :
    H < (part95 b a 1).gcd d ^ k := by
  let m := part95 b a 1
  have he : a*m=b := by
    unfold m part95
    rw [pow_one,Nat.gcd_comm,Nat.gcd_eq_left hab,Nat.mul_div_cancel' hab]
  have hk : k≠0 := by
    rintro rfl
    simp only [zero_add,pow_one] at hu
    have := Nat.le_of_dvd ha hu
    have h1 := Nat.le_of_dvd (show 0<b by omega) hab
    nlinarith
  have hd : m∣a^k :=
    Nat.dvd_of_mul_dvd_mul_left ha (by rw [he,←pow_succ'];exact hu)
  have he' : m∣(m.gcd d)^k := by
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ hk) (hd.trans (pow_dvd_pow_of_dvd had _))
  have hm : 0<m := Nat.pos_of_mul_pos_left (show 0<a*m by omega)
  exact (Nat.lt_of_mul_lt_mul_left (show a*H<a*m by omega)).trans_le
    (Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_left d hm) _) he')

private theorem mulOdd108 {g h D n u v : ℕ} (hd : 1<D)
    (hu : D^n<g^u) (hv : D^n<h^v) (hg : g*h∣D) :
    n<u ∧ n<v ∧ n*(u+v)<u*v := by
  have h1 : 0<D := by omega
  have h2 : 1≤D^n := Nat.one_le_pow _ _ h1
  have hu' : 0<u := by by_contra! h;rw [show u=0 by omega,pow_zero] at hu;omega
  have hv' : 0<v := by by_contra! h;rw [show v=0 by omega,pow_zero] at hv;omega
  have hgu := Nat.le_of_dvd h1 ((dvd_mul_right g h).trans hg)
  have hhv := Nat.le_of_dvd h1 ((dvd_mul_left h g).trans hg)
  refine ⟨(Nat.pow_lt_pow_iff_right hd).mp (hu.trans_le (Nat.pow_le_pow_left hgu _)),
     (Nat.pow_lt_pow_iff_right hd).mp (hv.trans_le (Nat.pow_le_pow_left hhv _)),?_⟩
  apply (Nat.pow_lt_pow_iff_right hd).mp
  calc
    _ = (D^n)^v*(D^n)^u := by rw [←pow_add,←pow_mul,add_comm v u]
    _ < (g^u)^v*(h^v)^u := Nat.mul_lt_mul_of_lt_of_lt
        (Nat.pow_lt_pow_left hu hv'.ne') (Nat.pow_lt_pow_left hv hu'.ne')
    _ = (g*h)^(u*v) := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm v u]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_dvd h1 hg) _

theorem harmonicOdd108 {x y T n u v : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=T*block95 x) (h0 : x∣y) (h2 : x+2∣y+2)
    (hh : (x+2)*(2+2*T)^n<y+2)
    (hu : y∣x^(u+1)) (hv : y+2∣(x+2)^(v+1)) :
    n<u ∧ n<v ∧ n*(u+v)<u*v := by
  have h : 1≤(2+2*T)^n := Nat.one_le_pow _ _ (by omega)
  have h' : x*(2+2*T)^n<y := by linarith only [h,hh]
  have h0' := factorOdd108 h hx (Nat.dvd_sub h0 (dvd_refl x)) h0 hu h'
  have h2' := factorOdd108 h (show 0<x+2 by omega) (show x+2∣y-x by simpa using Nat.dvd_sub h2 (dvd_refl _)) h2 hv hh
  apply mulOdd108 (by omega : 1<2+2*T) h0' h2'
  simpa only [risePart96,pow_one,Nat.add_zero] using (riseCongruences96 hx hxy ht).1

end Stage108
