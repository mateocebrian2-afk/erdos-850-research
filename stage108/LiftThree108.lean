import Threshold107

/-! Quadratic equation and arbitrary order lifting at the two endpoints.
Here M = (T+1)/3, Z = (x+1)^2-1 and a = A*C. -/
namespace Stage108
set_option maxHeartbeats 1600000

def evalThree108 (M d U : ℕ) :=
  12*M*d^2+(9*M^2+6*M)*d*U+(3*M-1)^2*U^2

theorem equationThree108 {M x A C : ℕ} (hm : 1≤M)
    (ha : 2*A=2+(3*M-1)*(x+1)*(x+2))
    (hc : 2*C=2+(3*M-1)*x*(x+1)) :
    4*(A*C)+3*(x*(x+2))=12*M+(9*M^2+6*M)*(x*(x+2))+(3*M-1)^2*(x*(x+2))^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 3*(1+k)-1=2+3*k by omega] at *
  rw [show 4*(A*C)=2*A*(2*C) by ring,ha,hc]
  ring

private theorem scaleThree108 {M Z a d n : ℕ}
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2)
    (ha : M^n∣a) :
    3*d*(d*Z) ≡ evalThree108 M d (d*Z) [MOD M^n] := by
  have he : evalThree108 M d (d*Z) = 4*d^2*a+3*d*(d*Z) := by
    unfold evalThree108
    linarith only [congrArg (d^2 * ·) h]
  rw [he]
  simpa only [zero_add] using ((dvd_mul_of_dvd_right ha (4*d^2)).modEq_zero_nat.add_right (3*d*(d*Z))).symm

private theorem stepThree108 {M Z a U d n : ℕ}
    (hz : M∣Z) (hU : M∣U)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2)
    (ha : M^(n+1)∣a) (hv : d*Z ≡ U [MOD M^n]) :
    3*d*(d*Z) ≡ evalThree108 M d U [MOD M^(n+1)] := by
  refine (scaleThree108 h ha).trans ?_
  have h1 : M∣(9*M^2+6*M)*d := dvd_mul_of_dvd_left
    (dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _) (dvd_mul_left _ _)) _
  have h2 : M∣d*Z := dvd_mul_of_dvd_right hz d
  have hh {c : ℕ} (hc : M∣c) : c*(d*Z) ≡ c*U [MOD M^(n+1)] := by
    exact (hv.mul_left' c).of_dvd (show M^(n+1)∣c*M^n by rw [pow_succ']; exact mul_dvd_mul hc (dvd_refl _))
  have he : (d*Z)^2 ≡ U^2 [MOD M^(n+1)] := by
    rw [pow_two,pow_two]
    exact (hh h2).trans (by rw [mul_comm (d*Z)];exact hh hU)
  unfold evalThree108
  exact ((hh h1).add_left _).add (he.mul_left _)

theorem liftThree108 {M Z a U d n : ℕ}
    (hz : M∣Z) (hU : M∣U) (hd : M.Coprime (3*d))
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2)
    (ha : M^n∣a) (hv : 3*d*U ≡ evalThree108 M d U [MOD M^n]) :
    d*Z ≡ U [MOD M^n] := by
  induction n with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    have hdv := pow_dvd_pow M (Nat.le_succ n)
    exact Nat.ModEq.cancel_left_of_coprime (hd.pow_left _).gcd_eq_one
      ((stepThree108 hz hU h ha (ih (hdv.trans ha) (hv.of_dvd hdv))).trans hv.symm)

theorem iterateThree108 {M Z a : ℕ} (hz : M∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2)
    {d U : ℕ → ℕ} (hu : U 0=0)
    (hd' : ∀ i, d (i+1)=3*d i*d i) (hu' : ∀ i, U (i+1)=evalThree108 M (d i) (U i))
    (n : ℕ) (ha : M^n∣a) :
    d n*Z ≡ U n [MOD M^n] := by
  induction n with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    have hv := ih ((pow_dvd_pow M (Nat.le_succ n)).trans ha)
    have hU : M∣U n := by
      by_cases hn : n=0
      · rw [hn,hu]; exact dvd_zero _
      exact (hv.dvd_iff (dvd_pow_self _ hn)).mp (dvd_mul_of_dvd_right hz _)
    rw [hd',hu',mul_assoc (3*d n)]
    exact stepThree108 hz hU h ha hv
end Stage108
