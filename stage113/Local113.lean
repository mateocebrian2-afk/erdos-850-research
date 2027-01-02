import AllProbe113

/-! The reverse quadratic by itself can persist to arbitrary depth on
a subprogression ruled out by the simultaneous transfer. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

private theorem newton113 {u : ℕ} (hu : u ≡ 5 [MOD 11]) (n : ℕ) :
    ∃ t : ℕ, t ≡ 1 [MOD 11] ∧ 11^n ∣ t^2+u*(t+1) := by
  induction n with
  | zero => exact ⟨1,Nat.ModEq.rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,hd⟩ := ih
    let F := t^2+u*(t+1)
    have hF : F ≡ 0 [MOD 11] := ((ht.pow 2).add (hu.mul (ht.add_right 1))).trans (by decide)
    have h1 : 11 ∣ 1+3*(2*t+u)+9*F := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact ((((ht.mul_left 2).add hu).mul_left 3).add_left 1 |>.add (hF.mul_left 9)).trans
        (by decide)
    refine ⟨t+3*F,by simpa using ht.add (hF.mul_left 3),?_⟩
    rw [pow_succ,show (t+3*F)^2+u*(t+3*F+1)=F*(1+3*(2*t+u)+9*F) by unfold F;ring]
    exact Nat.mul_dvd_mul hd h1

theorem persist113 {u : ℕ} (hu : u ≡ 115 [MOD 121]) (n B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧
      (u-1)^(10*i) ≡ 1 [MOD u] ∧
      11^n ∣ ((u-1)^(10*i))^2+u*((u-1)^(10*i)+1) := by
  have hu0 : 1<u := by unfold Nat.ModEq at hu;omega
  have hu' : u ≡ 5 [MOD 11] := (hu.of_dvd (show 11∣121 by decide)).trans (by decide)
  obtain ⟨t,ht,hd⟩ := newton113 hu' n
  let A := (u-1)^10
  have hA : A ≡ 23 [MOD 121] :=
    (((Nat.ModEq.sub_right (a:=1) hu0.le (by decide) hu).pow 10)).trans (by decide)
  have hA0 : 0<A := pow_pos (by omega) _
  have hA' : ¬11∣A := by unfold Nat.ModEq at hA;omega
  have h1 : 11^1∣A-1 := by rw [pow_one];unfold Nat.ModEq at hA;omega
  have h2 : ¬11^(1+1)∣A-1 := by norm_num;unfold Nat.ModEq at hA;omega
  obtain ⟨i,hi,he⟩ := digitProbe113 (p:=11) (b:=1) (S:=1) (c:=1) (w:=0) (d:=t)
    (by decide) hA0 (by decide) (by decide) hA' h1 h2 (by decide) (by decide) ht.symm n B
  simp only [one_mul,add_zero] at he
  refine ⟨i,hi,?_,?_⟩
  · have hs : (u-1)^2 ≡ 1 [MOD u] := by
      have hh : (u-1)^2=u*(u-2)+1 := by
        have h : u=u-2+2 := by omega
        generalize u-2=z at *
        rw [h,show z+2-1=z+1 by omega];ring
      rw [hh]
      exact Nat.ModEq.self_mul_add
    rw [show 10*i=2*(5*i) by ring,pow_mul]
    simpa using hs.pow (5*i)
  rw [pow_mul]
  exact ((he.pow 2).add ((he.add_right 1).mul_left u)).dvd_iff (dvd_refl _) |>.mpr hd

end Stage113
