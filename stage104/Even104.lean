import Endpoint104

/-! The even-power analogue has a strictly positive remainder. -/
namespace Stage104
set_option maxHeartbeats 1500000

def kernel104 (n d k : ℕ) := (k*n+d)*(n-d)^k

theorem consecutive104 {n d : ℕ} (hn : d<n) (k : ℕ) :
    kernel104 n d (k+1)+d*kernel104 n d k = n^2*((k+1)*(n-d)^k) := by
  unfold kernel104
  rw [pow_succ]
  generalize he : n-d=z
  rw [show n=z+d by omega]
  ring

theorem evenKernel104 {n d : ℕ} (hn : d<n) (k : ℕ) :
    kernel104 n d (2*k) ≡ d^(2*k+1) [MOD n^2] := by
  induction k with
  | zero => simp [kernel104]; rfl
  | succ k ih =>
    let f := kernel104 n d
    have hu : f (2*k+2)+d*f (2*k+1) ≡ 0 [MOD n^2] :=
      (show n^2∣f (2*k+2)+d*f (2*k+1) from ⟨_,consecutive104 hn (2*k+1)⟩).modEq_zero_nat
    have hv : f (2*k+1)+d*f (2*k) ≡ 0 [MOD n^2] :=
      (show n^2∣f (2*k+1)+d*f (2*k) from ⟨_,consecutive104 hn (2*k)⟩).modEq_zero_nat
    rw [show 2*(k+1)=2*k+2 by ring]
    have h : f (2*k+2) ≡ d^2*f (2*k) [MOD n^2] := by
      apply Nat.ModEq.add_right_cancel' (d*f (2*k+1))
      rw [show d^2*f (2*k)+d*f (2*k+1)=d*(f (2*k+1)+d*f (2*k)) by ring]
      exact hu.trans (by simpa only [mul_zero] using (hv.mul_left d).symm)
    exact h.trans (by rw [show 2*k+2+1=2+(2*k+1) by omega,pow_add]; exact ih.mul_left _)

theorem evenDiv104 {n d G T J C : ℕ} (hn : d<n)
    (ht : T+1=G^2*n^2) (k : ℕ) (hj : C*(n-d)^(2*k)=T*J) :
    n^2∣(2*k*n+d)*J+C*d^(2*k+1) := by
  let a := 2*k*n+d
  have hh : n^2∣J+C*(n-d)^(2*k) := by
    rw [hj,add_comm,←add_one_mul,ht]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hv := (evenKernel104 hn k).symm.mul_left C
  apply Nat.modEq_zero_iff_dvd.mp
  apply (hv.add_left (a*J)).trans
  rw [show a*J+C*kernel104 n d (2*k)=a*(J+C*(n-d)^(2*k)) by unfold a kernel104; ring]
  exact (dvd_mul_of_dvd_right hh _).modEq_zero_nat

theorem evenBound104 {x y E : ℕ} (hxy : x<y) (he : 0<E) (k : ℕ)
    (h0 : y∣E*x^(2*k)) (h2 : y+2∣E*(x+2)^(2*k)) :
    let n := gain104 x y
    let d := loss104 x y
    let T := y*(y+2)
    n^2*T ≤ 2*E*((2*k*n+d)*(n-d)^(2*k)+d^(2*k+1)*T) := by
  let G := (x+1).gcd (y+1)
  let n := gain104 x y
  let d := loss104 x y
  let T := y*(y+2)
  have ey : G*n=y+1 := (Stage98.reduce98 _ _).2
  have ht : T+1=G^2*n^2 := by rw [←mul_pow,ey]; unfold T; ring
  obtain ⟨hd,hn,_⟩ := Stage98.reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)
  change 0<d at hd
  change d<n at hn
  obtain ⟨J,hj⟩ := stepMultiple104 hxy h0 h2
  have hv := evenDiv104 hn ht k hj
  have hu := Nat.le_of_dvd (by positivity) hv
  calc
    _ ≤ ((2*k*n+d)*J+2*E*d^(2*k+1))*T := Nat.mul_le_mul_right _ hu
    _ = (2*k*n+d)*(T*J)+2*E*d^(2*k+1)*T := by ring
    _ = _ := by
      change 2*E*(n-d)^(2*k)=T*J at hj
      rw [←hj]
      dsimp only [T,n,d]
      ring
end Stage104
