import Block96

/-! Strip off primes invisible to the upper block without factoring D. -/
namespace Stage96
open Stage95
set_option maxHeartbeats 1500000

def retained96 (x y m : ℕ) :=
  Nat.gcd (tail95 x y 1) (screen96 y m ^ Nat.log 2 (tail95 x y 1))

def testProduct96 (x y m : ℕ) := retained96 x y m * tail95 y x 1

private theorem captured {a b p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime)
    (hu : p∣a → p∣b) :
    (Nat.gcd a (b^Nat.log 2 a)).factorization p = a.factorization p := by
  rw [Nat.factorization_gcd ha.ne' (by positivity),Nat.factorization_pow,Finsupp.inf_apply,
    Finsupp.smul_apply,smul_eq_mul]
  apply min_eq_left
  by_cases hd : p∣a
  · have hpow : p^(a.factorization p) ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl
    have hl := Nat.le_log_of_pow_le (by decide : 1<2)
      ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd ha hpow))
    exact hl.trans (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hb.ne' (hu hd)))
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  omega

theorem retainedVal96 {x y m p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hp : p.Prime) (hd : p∣block95 y) :
    (retained96 x y m).factorization p = (tail95 x y 1).factorization p := by
  have hy := hx.trans hxy
  have he : 0<screen96 y m :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by positivity))
  apply captured (tailPos95 hx _ _) he hp
  intro h
  have ha : p∣residual96 x y := by
    rw [←multiplier96 hx hxy hm]
    exact dvd_mul_of_dvd_left h _
  apply (screenPrime96 hx hxy hm hp ha).mp
  have hr : p∣upperRad95 y := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr
    ⟨hp,hd,by unfold block95; positivity⟩ : p ∈ (block95 y).primeFactors)
  rw [hm]
  exact dvd_mul_of_dvd_right hr _

theorem testVal96 {x y m p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hp : p.Prime) (hd : p∣block95 y) :
    (testProduct96 x y m).factorization p % 2 =
    (block95 x * block95 y).factorization p % 2 := by
  have hg := Nat.pos_of_dvd_of_pos (massGap95 hxy) (by omega)
  have he : mass95 y x = mass95 x y := by
    unfold mass95
    rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]
  have hg' : 0<retained96 x y m := Nat.gcd_pos_of_pos_left _ (tailPos95 hx y 1)
  have ht := tailPos95 hx y 1
  have hn := tailPos95 (hx.trans hxy) x 1
  unfold testProduct96
  rw [←splitGap95 x y,←splitGap95 y x,he,
    Nat.factorization_mul hg'.ne' hn.ne', Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul ht.ne' hg.ne',Nat.factorization_mul hn.ne' hg.ne']
  simp only [Finsupp.add_apply,retainedVal96 hx hxy hm hp hd]
  omega

/-- Only the primes of the upper block need to be tested. -/
theorem parityMissing96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hk : ∀ p : ℕ, p.Prime → 11≤p → p∣block95 y →
      (testProduct96 x y m).factorization p % 2 = 0) : Found96 x y := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  rcases oddBlock96 hx hxy hr with hf|⟨p,hp,h11,hd,hv⟩
  · exact hf
  have h := hk p hp h11 hd
  rw [testVal96 hx hxy hm hp hd,hv] at h
  contradiction

theorem squareMissing96 {x y m t d : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hd : d∣210)
    (hk : testProduct96 x y m = t^2*d) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y ∧
      (p≤7 ∨ (tail95 x y 1).factorization p % 2 = 1) := by
  have hpos : 0<testProduct96 x y m :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (tailPos95 hx _ _)) (tailPos95 (hx.trans hxy) _ _)
  rw [hk] at hpos
  have ht := Nat.pos_of_mul_pos_right hpos
  have hd' := Nat.pos_of_mul_pos_left hpos
  suffices Found96 x y by
    obtain ⟨p,⟨hp,h,h'⟩,h''⟩ := this
    exact ⟨p,hp,h,by rw [←hm]; exact h',h''⟩
  apply parityMissing96 hx hxy hm
  intro p hp h11 _
  have hn : ¬p∣d := by
    intro hv
    have hh := hv.trans hd
    rw [show 210=2*3*5*7 by decide] at hh
    simp only [hp.dvd_mul] at hh
    rcases hh with ((u|u)|u)|u <;> have := Nat.le_of_dvd (by decide) u <;> omega
  rw [hk,Nat.factorization_mul ht.ne' hd'.ne',Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd hn]
  omega

end Stage96
