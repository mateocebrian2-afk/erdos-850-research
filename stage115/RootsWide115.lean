import Main114

/-! Independent roots for the three numerator polynomials. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

def adjacentWide115 (d x : ℕ) := 34668545*((x+d)*(x+d+1))+1

theorem rootWide115 {a d p c : ℕ} (h0 : p∣adjacentWide115 d a)
    (h1 : p∣1+c*34668545*(2*(a+d)+1)) (h : ℕ) :
    ∃ x : ℕ, x ≡ a [MOD p] ∧ p^h∣adjacentWide115 d x := by
  induction h with
  | zero => exact ⟨a,Nat.ModEq.rfl,by simp⟩
  | succ h ih =>
    obtain ⟨x,hx,he⟩ := ih
    let F := adjacentWide115 d x
    have hu : p∣F := by
      have hh := ((((hx.add_right d).mul ((hx.add_right d).add_right 1)).mul_left 34668545).add_right 1)
      exact (hh.dvd_iff (dvd_refl _)).mpr h0
    have ht : p∣1+c*34668545*(2*(x+d)+1) := by
      have hh := (((((hx.add_right d).mul_left 2).add_right 1).mul_left (c*34668545)).add_left 1)
      exact (hh.dvd_iff (dvd_refl _)).mpr h1
    refine ⟨x+c*F,by simpa only [mul_zero,add_zero] using hx.add (hu.modEq_zero_nat.mul_left c),?_⟩
    rw [pow_succ,show adjacentWide115 d (x+c*F)=F*((1+c*34668545*(2*(x+d)+1))+c^2*34668545*F)
      by unfold F adjacentWide115;ring]
    exact Nat.mul_dvd_mul he (dvd_add ht (dvd_mul_of_dvd_right hu _))

theorem binaryWide115 (h : ℕ) :
    ∃ x : ℕ, 5888∣x+1 ∧ 34668544^h∣34668545*(x*(x+2))+1 := by
  obtain ⟨j,_,hj⟩ := digitProbe113 (a:=9) (b:=3) (S:=1) (c:=34668545) (w:=0) (d:=1)
    Nat.prime_two (by decide) (by decide) (fun _ => by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (16*h) 0
  obtain ⟨k,_,hk⟩ := digitProbe113 (a:=576) (b:=1) (S:=1) (c:=34668545) (w:=0) (d:=1)
    (by decide : Nat.Prime 23) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (2*h) 0
  rw [one_mul,add_zero] at hj hk
  have hc := (((show Nat.Coprime 2 23 by decide).pow_left (16*h)).pow_right (2*h))
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hc (3^j) (24^k)
  have hcon : 34668545*z^2 ≡ 1 [MOD 34668544^h] := by
    rw [show (34668544:ℕ)=2^16*23^2 by decide,mul_pow,←pow_mul,←pow_mul]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    constructor
    · apply (((hz.pow 2).mul_left 34668545)).trans
      rw [←pow_mul,mul_comm j 2,pow_mul 3 2 j]
      exact hj
    · apply (((hz'.pow 2).mul_left 34668545)).trans
      rw [←pow_mul,mul_comm k 2,pow_mul 24 2 k]
      exact hk
  let w := z + 34668544^h
  have hw : w ≡ z [MOD 34668544^h] := by unfold w;simp [Nat.ModEq]
  have hw' := ((hw.pow 2).mul_left 34668545).trans hcon
  let x := 5888*w-1
  have hx : x+1=5888*w := Nat.sub_add_cancel (show 0<5888*w by unfold w;positivity)
  have he : x*(x+2)+1=34668544*w^2 := by
    rw [show x*(x+2)+1=(x+1)^2 by ring,hx,mul_pow]
    rfl
  refine ⟨x,by rw [hx];exact dvd_mul_right _ _,?_⟩
  have hh : 34668545*(x*(x+2))+1+34668544 ≡ 0+34668544 [MOD 34668544^h] := by
    rw [show 34668545*(x*(x+2))+1+34668544=34668544*(34668545*w^2) by linarith only [he]]
    simpa only [mul_one,zero_add] using hw'.mul_left 34668544
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 34668544 hh)

end Stage115
