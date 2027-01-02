import MainThree109

/-! The separate integer check in checkThree109.py is isolated as an explicit
hypothesis and then proved by kernel reduction in CheckedThree109. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 1500000

def checkThree109 : Prop :=
  ∀ M X : ℕ, 10≤M → M<3538 → M%3=1 → 0<X → X<102000000 → 3∣X →
    (∀ p : ℕ, p.Prime → p∣X → p∣M-1) →
    3*(X^2-1) ≡ 12*M+40*M^2 [MOD M^3] → False

theorem fixedThree109 (hfin : checkThree109)
    {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K ∧ p≠3 ∧
      (y+1).factorization p=(x+1).factorization p := by
  obtain ⟨p,hp,hpx,hpk⟩ : ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K := by
    by_contra! h
    obtain ⟨h10,hM,hm3,hX,hsup,hmod,_⟩ :=
      finiteThree109 hx hxy hs hd ht hred h3 h9 hn h
    apply hfin _ _ h10 hM hm3 (by omega) hX h3 hsup
    rw [show (x+1)^2-1=x*(x+2) by rw [show (x+1)^2=x*(x+2)+1 by ring];omega]
    exact hmod
  obtain ⟨B,hb,hB,heb,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  obtain ⟨s,hbs⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h] at heb
      exact ⟨1,by linarith only [heb,h']⟩
    rw [h] at heb
    exact ⟨2,by omega⟩
  have hpb : ¬p∣B := by
    intro h
    apply hpk
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right h s)).mp
    rw [hbs]
    exact dvd_mul_of_dvd_right (dvd_pow hpx (by decide)) _
  refine ⟨p,hp,hpx,hpk,by rintro rfl;omega,?_⟩
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpb,add_zero]

end Stage109
