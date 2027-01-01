import Divides79
import Rows79
import Size79

namespace Stage79
open Real
set_option maxHeartbeats 1500000

/-- A positive rectangular form cannot cost less than the full modulus. -/
theorem obstruction79 (p b d u m r x y : ℕ)
    (hp : p.Prime) (hb : 0<b) (hr : 2≤r) (he : Even r) (hru : r<u)
    (hd : d≤(r*(m+1)-1)*b) (hK : u*m+r-1<x) (hy : 0<y)
    (hx : (p:ℤ)^b ∣ (x:ℤ)-1) (heq : (x:ℤ)^u*y ≡ 1 [ZMOD (p:ℤ)^d])
    (hs : let K := u*m+r-1
          (K:ℝ)*log 2 + (((u-r)*m:ℕ):ℝ)*log K +
            ((r-1:ℕ):ℝ)*log x + (m:ℝ)*log y < d*log p) : False := by
  let K := u*m+r-1
  have H : 0 < rect79 u m r x y :=
    rows79 u m r x y hr he hru (by exact_mod_cast hK) (by exact_mod_cast hy)
  have Hd := rectDiv79 p b d u m r x y hp hb (by omega) hru hd hx heq
  have Hu := rectSize79 u m r x y (by omega) hru (by omega) (by omega)
  have hle : (p:ℤ)^d ≤ (2:ℤ)^K * (K:ℤ)^((u-r)*m) * (x:ℤ)^(r-1) * (y:ℤ)^m :=
    ((Int.le_of_dvd H Hd).trans (le_abs_self _)).trans Hu
  have hle' : (p:ℝ)^d ≤ (2:ℝ)^K * (K:ℝ)^((u-r)*m) * (x:ℝ)^(r-1) * (y:ℝ)^m := by
    exact_mod_cast hle
  have hK0 : 0<K := by unfold K; omega
  have hx0 : 0<x := by omega
  have hp0 := hp.pos
  have L := Real.log_le_log (by positivity) hle'
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at L
  exact (not_lt_of_ge L) hs

end Stage79

#print axioms Stage79.obstruction79
