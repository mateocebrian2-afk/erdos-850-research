import ExceptionFree109
import CostFree109

/-! Prime production from a central square. No rank condition is used. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 1500000

theorem newPrimeFree109 {x y t D : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hc : (x+1)^2∣2*(y+1))
    (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (hsmall : D=1 ∨ (9*D^2≤x+1 ∧ (3∣x+1 ∨ ¬3∣t+1)) ∨
      ∃ Q : ℕ, 3*D≤Q ∧ Q∣x+1 ∧ Q*(x+1)^2∣2*(y+1)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x := by
  obtain ⟨h0,h2⟩ := sides108 hxy ht
  have h1 : x+1∣y+1 := by
    by_cases h : 2∣x+1
    · have h' : 2*(x+1)∣(x+1)^2 :=
        (mul_dvd_mul h (dvd_refl _)).trans (by rw [←pow_two])
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (h'.trans hc)
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).dvd_of_dvd_mul_left
      ((dvd_pow_self _ (by decide : 2≠0)).trans hc)
  have hm : monotone106 x y := by
    intro i hi
    interval_cases i
    · exact h0
    · exact h1
    exact h2
  apply outside108 hxy hm
  intro hs
  have hd := (denominator106 hx hxy).mpr hm
  obtain ⟨_,q,_,_,_,_,_,hq,_,_⟩ := noLoss106 hx hxy hs hd
  have hq0 := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
  have hq1 := (hq.1.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mpr
    (le_refl ((x+1).factorization q))
  have hq2 := hq.1.two_le.trans (Nat.le_self_pow hq0.ne' q)
  obtain ⟨h1,_,h3⟩ := costFree109 hx hxy hs hd ht hD hdiv hq2 hq1 hc (Or.inr ⟨q,hq,rfl⟩)
  rcases hsmall with h|⟨hbd,hs3⟩|⟨Q,hQ,hQx,hQy⟩
  · omega
  · rcases h3 hs3 with h|⟨h,_,hx3⟩
    · omega
    exact exceptionFree109 hx hxy hs ht hx3 h
  exact (not_lt_of_ge hQ) (costFree109 hx hxy hs hd ht hD hdiv (by omega : 2≤Q) hQx hc
    (Or.inl hQy)).2.1

theorem newPrimeProductFree109 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hc : (x+1)^2∣2*(y+1))
    (hdiv : t+1∣(y/x)*((y+2)/(x+2))) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  newPrimeFree109 hx hxy ht hc (by decide : 0<1) (by rwa [one_mul]) (Or.inl rfl)

end Stage109
