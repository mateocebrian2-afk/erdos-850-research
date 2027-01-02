import Main114

/-! Independent roots for the three numerator polynomials. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

def adjacentModel115 (d x : ℕ) := 16777217*((x+d)*(x+d+1))+1

theorem rootModel115 {a d p c : ℕ} (h0 : p∣adjacentModel115 d a)
    (h1 : p∣1+c*16777217*(2*(a+d)+1)) (h : ℕ) :
    ∃ x : ℕ, x ≡ a [MOD p] ∧ p^h∣adjacentModel115 d x := by
  induction h with
  | zero => exact ⟨a,Nat.ModEq.rfl,by simp⟩
  | succ h ih =>
    obtain ⟨x,hx,he⟩ := ih
    let F := adjacentModel115 d x
    have hu : p∣F := by
      have hh := ((((hx.add_right d).mul ((hx.add_right d).add_right 1)).mul_left 16777217).add_right 1)
      exact (hh.dvd_iff (dvd_refl _)).mpr h0
    have ht : p∣1+c*16777217*(2*(x+d)+1) := by
      have hh := (((((hx.add_right d).mul_left 2).add_right 1).mul_left (c*16777217)).add_left 1)
      exact (hh.dvd_iff (dvd_refl _)).mpr h1
    refine ⟨x+c*F,by simpa only [mul_zero,add_zero] using hx.add (hu.modEq_zero_nat.mul_left c),?_⟩
    rw [pow_succ,show adjacentModel115 d (x+c*F)=F*((1+c*16777217*(2*(x+d)+1))+c^2*16777217*F)
      by unfold F adjacentModel115;ring]
    exact Nat.mul_dvd_mul he (dvd_add ht (dvd_mul_of_dvd_right hu _))

theorem binaryModel115 (h : ℕ) :
    ∃ x : ℕ, 4096∣x+1 ∧ 2^h∣16777217*(x*(x+2))+1 := by
  obtain ⟨j,_,hj⟩ := digitProbe113 (a:=9) (b:=3) (S:=1) (c:=16777217) (w:=0) (d:=1)
    Nat.prime_two (by decide) (by decide) (fun _ => by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h 0
  rw [one_mul,add_zero] at hj
  let x := 4096*3^j-1
  have hx : x+1=4096*3^j := Nat.sub_add_cancel (show 0<4096*3^j by positivity)
  have he : x*(x+2)+1=16777216*9^j := by
    rw [show x*(x+2)+1=(x+1)^2 by ring,hx,mul_pow,←pow_mul,mul_comm j 2,pow_mul]
    rfl
  refine ⟨x,by rw [hx];exact dvd_mul_right _ _,?_⟩
  have hh : 16777217*(x*(x+2))+1+16777216 ≡ 0+16777216 [MOD 2^h] := by
    rw [show 16777217*(x*(x+2))+1+16777216=16777216*(16777217*9^j) by linarith only [he]]
    simpa only [mul_one,zero_add] using hj.mul_left 16777216
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 16777216 hh)

end Stage115
