import FixedThree109
import SupportThree109
import WalkThree109
import BatchThree109

/-! No external calculation is assumed. The two Python checks are independent
cross-checks of the theorem proved here by kernel reduction. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 1500000

theorem checkedThree109 : checkThree109 := by
  intro M X hm hb hm3 hx hX h3 hs hmod
  let i := (M-10)/3
  have hi : i<1176 := by dsimp [i];omega
  have he : 10+3*i=M := by dsimp [i];omega
  have hr := List.all_eq_true.mp (batchesThree109 (i/12) (by omega)) (i%12)
    (List.mem_range.mpr (by omega))
  rw [show 12*(i/12)+i%12=i by omega] at hr
  unfold rowThree109 at hr
  rw [he] at hr
  obtain ⟨hl,hs'⟩ := supportThree109 hm hb
  obtain ⟨y,hy⟩ := h3
  have hy0 : 0<y := by omega
  have hsup (p : ℕ) (hp : p.Prime) (hd : p∣y) :=
    hs' p hp (hs p hp (by rw [hy];exact dvd_mul_of_dvd_right hd _))
  have hf : y*2^((factorsThree109 12 (M-1)).eraseDups.reverse.length)<2^40 := by
    have hh := Nat.mul_le_mul_left y (Nat.pow_le_pow_right (by decide : 0<2) hl)
    omega
  have hn := walkSoundThree109 hy0 (by omega : 3*y<102000000) hsup hf hr
  rw [←hy] at hn
  apply hn
  have he' : 3*(X*X)=3*(X^2-1)+3 := by
    have hh : 1≤X^2 := by
      have hp : 0<X^2 := by positivity
      omega
    rw [←pow_two]
    omega
  rw [he']
  exact hmod.add_right 3

theorem unchangedThree109
    {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K ∧ p≠3 ∧
      (y+1).factorization p=(x+1).factorization p :=
  fixedThree109 checkedThree109 hx hxy hs hd ht hred h3 h9 hn

end Stage109
