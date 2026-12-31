import Mathlib.Tactic
namespace Erdos850.N42
set_option maxHeartbeats 1500000

/-- Two distinct positive multiples of p have a squared gap of at least pB. -/
theorem squareGap {p A B : ℤ} (hp : 0<p) (hA : 0≤A) (hB : 0<B)
    (hdA : p∣A) (hdB : p∣B) (h : 0<A^2-B^2) :
    p*B≤A^2-B^2 := by
  have H : B<A := by nlinarith
  have hd : p∣A-B := dvd_sub hdA hdB
  have hgap := Int.le_of_dvd (by omega : 0<A-B) hd
  calc
    p*B≤(A-B)*B := mul_le_mul_of_nonneg_right hgap hB.le
    _≤(A-B)*(A+B) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    _=A^2-B^2 := by ring

/-- Cubed gap version, for the cube-root matched class. -/
theorem cubeGap {p A B : ℤ} (hp : 0<p) (hA : 0≤A) (hB : 0<B)
    (hdA : p∣A) (hdB : p∣B) (h : 0<A^3-B^3) :
    p*B^2≤A^3-B^3 := by
  have H : B<A := by
    by_contra hn
    have H' : A≤B := by omega
    have E := pow_le_pow_left₀ hA H' 3
    omega
  have hd : p∣A-B := dvd_sub hdA hdB
  have hgap := Int.le_of_dvd (by omega : 0<A-B) hd
  calc
    p*B^2≤(A-B)*B^2 := mul_le_mul_of_nonneg_right hgap (by positivity)
    _≤(A-B)*(A^2+A*B+B^2) := mul_le_mul_of_nonneg_left (by have H := mul_nonneg hA hB.le; nlinarith) (by omega)
    _=A^3-B^3 := by ring

/-- Truncated square-root polynomial: the entire even-d quintic class,
    assuming the original two equations give N<X and the indicated divisibility. -/
theorem square5 {p X W N : ℤ} (hp : 101≤p) (hX : 1≤X) (hN : 1≤N) (hNX : N≤X)
    (hW : 0≤W) (hpX : p∣X) (hpW : p∣W)
    (heq : 2*W^2+1=N^2*(2*X^2+1)^5) : False := by
  let P := 32*X^5+40*X^3+15*X
  let R := 80*X^4+95*X^2+32
  have hP : 32*X^5≤P := by
    dsimp [P]
    have H : 0≤40*X^3+15*X := by positivity
    linarith
  have hpp : 0<P := lt_of_lt_of_le (by positivity) hP
  have hR : R≤207*X^4 := by
    have hx2 : X^2≤X^4 := pow_le_pow_right₀ hX (by decide)
    have hx4 : 1≤X^4 := one_le_pow₀ hX
    dsimp [R]; linarith
  have hR' : 32<R := by
    dsimp [R]
    have H : 0<80*X^4+95*X^2 := by positivity
    linarith
  have hB : 0<N*P := by positivity
  have hA : 0≤8*W := by positivity
  have hpA : p∣8*W := dvd_mul_of_dvd_right hpW _
  have hpB : p∣N*P := by
    apply dvd_mul_of_dvd_right
    dsimp [P]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow hpX (by decide)) _)
      (dvd_mul_of_dvd_right (dvd_pow hpX (by decide)) _)) (dvd_mul_of_dvd_right hpX _)
  have E : (8*W)^2-(N*P)^2=N^2*R-32 := by
    dsimp [P,R]
    calc
      _=32*(2*W^2+1)-32-N^2*(32*X^5+40*X^3+15*X)^2 := by ring
      _=32*(N^2*(2*X^2+1)^5)-32-N^2*(32*X^5+40*X^3+15*X)^2 := by rw [heq]
      _=_ := by ring
  have hpos : 0<(8*W)^2-(N*P)^2 := by
    rw [E]
    have hn2 : 1≤N^2 := one_le_pow₀ hN
    have H := mul_le_mul_of_nonneg_right hn2 (by omega : 0≤R)
    linarith
  have H := squareGap (by omega : 0<p) hA hB hpA hpB hpos
  have Hlo : p*(N*(32*X^5))≤p*(N*P) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (by omega)) (by omega)
  have Hhi : N^2*R-32≤N^2*(207*X^4) := by
    have J := mul_le_mul_of_nonneg_left hR (sq_nonneg N)
    linarith
  have Hstrict : N^2*(207*X^4)<p*(N*(32*X^5)) := by
    calc
      _=(207*N*X^4)*N := by ring
      _≤(207*N*X^4)*X := mul_le_mul_of_nonneg_left hNX (by positivity)
      _=207*(N*X^5) := by ring
      _<(p*32)*(N*X^5) := mul_lt_mul_of_pos_right (by omega) (by positivity)
      _=_ := by ring
  rw [E] at H
  exact (not_le_of_gt Hstrict) ((Hlo.trans H).trans Hhi)

theorem square7 {p X W N : ℤ} (hp : 101≤p) (hX : 1≤X) (hN : 1≤N) (hNX : N≤X)
    (hW : 0≤W) (hpX : p∣X) (hpW : p∣W)
    (heq : 2*W^2+1=N^2*(2*X^2+1)^7) : False := by
  let P := 128*X^7+224*X^5+140*X^3+35*X
  let R := 560*X^6+952*X^4+567*X^2+128
  have hP : 128*X^7≤P := by
    dsimp [P]
    have H : 0≤224*X^5+140*X^3+35*X := by positivity
    linarith
  have hpp : 0<P := lt_of_lt_of_le (by positivity) hP
  have hR : R≤2207*X^6 := by
    have hx2 : X^2≤X^6 := pow_le_pow_right₀ hX (by decide)
    have hx4 : X^4≤X^6 := pow_le_pow_right₀ hX (by decide)
    have hx6 : 1≤X^6 := one_le_pow₀ hX
    dsimp [R]; linarith
  have hR' : 128<R := by
    dsimp [R]
    have H : 0<560*X^6+952*X^4+567*X^2 := by positivity
    linarith
  have hB : 0<N*P := by positivity
  have hA : 0≤16*W := by positivity
  have hpA : p∣16*W := dvd_mul_of_dvd_right hpW _
  have hpB : p∣N*P := by
    apply dvd_mul_of_dvd_right
    dsimp [P]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow hpX (by decide)) _)
      (dvd_mul_of_dvd_right (dvd_pow hpX (by decide)) _))
      (dvd_mul_of_dvd_right (dvd_pow hpX (by decide)) _)) (dvd_mul_of_dvd_right hpX _)
  have E : (16*W)^2-(N*P)^2=N^2*R-128 := by
    dsimp [P,R]
    calc
      _=128*(2*W^2+1)-128-N^2*(128*X^7+224*X^5+140*X^3+35*X)^2 := by ring
      _=128*(N^2*(2*X^2+1)^7)-128-N^2*(128*X^7+224*X^5+140*X^3+35*X)^2 := by rw [heq]
      _=_ := by ring
  have hpos : 0<(16*W)^2-(N*P)^2 := by
    rw [E]
    have hn2 : 1≤N^2 := one_le_pow₀ hN
    have H := mul_le_mul_of_nonneg_right hn2 (by omega : 0≤R)
    linarith
  have H := squareGap (by omega : 0<p) hA hB hpA hpB hpos
  have Hlo : p*(N*(128*X^7))≤p*(N*P) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (by omega)) (by omega)
  have Hhi : N^2*R-128≤N^2*(2207*X^6) := by
    have J := mul_le_mul_of_nonneg_left hR (sq_nonneg N)
    linarith
  have Hstrict : N^2*(2207*X^6)<p*(N*(128*X^7)) := by
    calc
      _=(2207*N*X^6)*N := by ring
      _≤(2207*N*X^6)*X := mul_le_mul_of_nonneg_left hNX (by positivity)
      _=2207*(N*X^7) := by ring
      _<(p*128)*(N*X^7) := mul_lt_mul_of_pos_right (by omega) (by positivity)
      _=_ := by ring
  rw [E] at H
  exact (not_le_of_gt Hstrict) ((Hlo.trans H).trans Hhi)

end Erdos850.N42
#print axioms Erdos850.N42.squareGap
#print axioms Erdos850.N42.cubeGap
#print axioms Erdos850.N42.square5
#print axioms Erdos850.N42.square7
