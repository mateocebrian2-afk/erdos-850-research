import Single110
import Compare110
import MainThree110

/-! A rank-five match retains a divisor larger than the square root of the center.
The lower bound on X is needed only if 3 divides X and 9 divides K. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

theorem half110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hr : ¬3∣x+1 ∨ ¬9∣K ∨ 2^96≤x+1) :
    let X := x+1
    let W := X.gcd (K^X)
    let F := X/W
    W^2<X ∧ X<F^2 ∧ W*F=X ∧ F.Coprime K ∧
      ∀ p : ℕ, p.Prime → p∣F → (y+1).factorization p=X.factorization p := by
  intro X W F
  have hX : 0<X := by unfold X;omega
  have hK : 0<K := by
    obtain ⟨_,_,_,_,_,_,hpe⟩ := privatePrime107 hx hxy hs hd ht hred
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨hw,hdw,he,_,hfk⟩ := supportThree110 hX hK
  change W*F=X at he
  change F.Coprime K at hfk
  have hW : W^2<X := by
    by_cases h3 : ¬3∣x+1 ∨ ¬3∣K
    · exact compare110 hx hxy hs hd ht hred hn h3
    push Not at h3
    by_cases h9 : 9∣K
    · have hlt : X<F^2 := (halfThree110 hx hxy hs hd ht hred h3.1 h9 hn (by omega)).1
      have hh : W<F := Nat.lt_of_mul_lt_mul_right (show W*F<F*F by rw [he,←pow_two];exact hlt)
      rw [pow_two,←he]
      exact Nat.mul_lt_mul_of_pos_left hh hw
    exact single110 hx hxy hs hd ht hred h3.1 h3.2 hn h9
  have hh : W<F := Nat.lt_of_mul_lt_mul_left (show W*W<W*F by rw [←pow_two,he];exact hW)
  have hlt : X<F^2 := by rw [pow_two,←he];exact Nat.mul_lt_mul_of_pos_right hh (by omega)
  refine ⟨hW,hlt,he,hfk,?_⟩
  · intro p hp hpf
    obtain ⟨B,hb,hb',heb,hbs⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
    obtain ⟨s,hse⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 := by
      rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
      · rw [h] at heb
        exact ⟨1,by linarith only [heb,h']⟩
      rw [h] at heb
      exact ⟨2,by omega⟩
    have hpb : ¬p∣B := by
      intro h
      have hpk : p∣K := by
        apply (Nat.dvd_add_right (dvd_mul_of_dvd_right h s)).mp
        rw [hse]
        exact dvd_mul_of_dvd_right (dvd_pow (hbs p hp h) (by decide)) _
      have hh := Nat.dvd_gcd hpf hpk
      rw [hfk.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    rw [hb',Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb,add_zero]

theorem outside110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hr : ¬3∣x+1 ∨ ¬9∣K ∨ 2^96≤x+1) (hw : x+1≤((x+1).gcd (K^(x+1)))^2) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  outside108 hxy hm fun hs => (not_lt_of_ge hw)
    (half110 hx hxy hs ((denominator106 hx hxy).mpr hm) ht hred hn hr).1
end Stage110
