import Rational109

/-! A necessary inequality for every matching pair, with all parameters defined
by the pair. The denominator here is the reduced denominator of the step. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

def missing109 (a b : ℕ) := a / a.gcd b

theorem clear109 {a b : ℕ} (ha : 0<a) :
    0<missing109 a b ∧ a∣missing109 a b*b := by
  have he : a.gcd b * missing109 a b = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right a b
  refine ⟨Nat.pos_of_mul_pos_left (a:=a.gcd b) (by omega),k,?_⟩
  calc
    missing109 a b*b=missing109 a b*(a.gcd b*k) := congrArg (missing109 a b * ·) hk
    _ = _ := by rw [mul_left_comm,←mul_assoc,he]

theorem universal109 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    let P := block95 x
    let N := 2*(y-x)
    let D := missing109 P N
    let t := N / P.gcd N
    let R := missing109 ((x+1)^2) (2*D*(y+1))
    let U := missing109 (t+D) (x*(x+2))
    x+1<max (9*D^2*R^3*U) (6*D*R^3*U^2) := by
  intro P N D t R U
  have hp : 0<P := by unfold P block95;positivity
  have hD : 0<D := (clear109 (b:=N) hp).1
  have ht : 2*D*(y-x)=t*P := by
    have hg : P.gcd N * D=P := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hg' : P.gcd N * t=N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    calc
      2*D*(y-x)=D*N := by unfold N;ring
      _ = D*(P.gcd N*t) := congrArg (D* ·) hg'.symm
      _ = t*P := by rw [mul_left_comm,←mul_assoc,hg,mul_comm]
  obtain ⟨hr,hc⟩ := clear109 (b:=2*D*(y+1)) (show 0<(x+1)^2 by positivity)
  obtain ⟨hu,he⟩ := clear109 (b:=x*(x+2)) (show 0<t+D from lt_of_lt_of_le hD (Nat.le_add_left D t))
  exact rational109 hx hxy hs ht hD hr hu hc he

theorem pair109 {x y t R U : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (ht : 2*(y-x)=t*block95 x) (hR : 0<R) (hU : 0<U)
    (hc : (x+1)^2∣R*(2*(y+1))) (he : t+1∣U*(x*(x+2))) :
    x+1<9*R^3*U^2 := by
  have h := rational109 hx hxy hs (D:=1) (by simpa using ht) (by decide)
    hR hU (by simpa using hc) he
  simp only [one_pow,mul_one] at h
  have hu : U≤U^2 := by nlinarith only [hU]
  apply h.trans_le
  apply max_le
  · exact Nat.mul_le_mul_left _ hu
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6≤9))

theorem newPrimePair109 {x y t R U : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x) (hR : 0<R) (hU : 0<U)
    (hc : (x+1)^2∣R*(2*(y+1))) (he : t+1∣U*(x*(x+2))) (hb : 9*R^3*U^2≤x+1) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  outside108 hxy hm fun hs =>
    (not_lt_of_ge hb) (pair109 hx hxy hs ht hR hU hc he)
end Stage109
