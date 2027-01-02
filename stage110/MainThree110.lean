import MassThree110
import ThinThree110

/-! A uniform square-root bound for the part of X coprime to K. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 512

private theorem growthThree110 {n : ℕ} (hn : 288≤n) :
    8*((2*224532838)^6*n^12+81^2*2^10*n^20)<2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have hh := Nat.pow_le_pow_left (show 32*(n+1)≤33*n by omega) 20
    have hh' := Nat.pow_le_pow_left (show 32*(n+1)≤33*n by omega) 12
    rw [mul_pow,mul_pow] at hh hh'
    have h1 : (n+1)^20≤2*n^20 := by linarith only [hh,show 0≤n^20 by positivity]
    have h2 : (n+1)^12≤2*n^12 := by linarith only [hh',show 0≤n^12 by positivity]
    rw [pow_succ 2 n]
    linarith only [ih,h1,h2]

theorem halfBoundThree110 {X F L M : ℕ} (hx : 2^96≤X) (hl : L=Nat.log 2 (8*X^3))
    (h1 : X≤2*(M-1)*L^2*F) (h2 : 224532838≤M → X^4<81*(2*F*L^2)^5) :
    X<F^2 := by
  have hx0 : 0<X := by omega
  have hl0 : 288≤L := by
    rw [hl]
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    exact (show 2^288≤8*(2^96)^3 by decide).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 3))
  have hl1 : 2^L≤8*X^3 := by rw [hl];exact Nat.pow_log_le_self _ (by positivity)
  have he := growthThree110 hl0
  by_contra! h
  by_cases hm : 224532838≤M
  · have hh := Nat.pow_lt_pow_left (h2 hm) (by decide : 2≠0)
    have hF := Nat.pow_le_pow_left h 5
    have hX' : X^3<81^2*2^10*L^20 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=X^5)
      linarith only [hh,Nat.mul_le_mul_right (L^20) hF]
    linarith only [he,hl1,hX',show 0 ≤ L^12 by positivity]
  have hl' : X≤2*224532838*L^2*F := Nat.le_trans h1
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  have hX' : X^3≤(2*224532838)^6*L^12 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<X^3 by positivity)
    linarith only [Nat.pow_le_pow_left hl' 6,Nat.mul_le_mul_right (L^12) (Nat.pow_le_pow_left h 3)]
  linarith only [he,hl1,hX',show 0 ≤ L^20 by positivity]

theorem halfThree110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hlarge : 2^96≤x+1) :
    let X := x+1
    let F := X / X.gcd (K^X)
    X<F^2 ∧ F.Coprime K ∧
    ∀ p : ℕ, p.Prime → p∣F → (y+1).factorization p=X.factorization p := by
  obtain ⟨_,_,hcop,hsup,_,h1,h2⟩ := massThree110 hx hxy hs hd ht hred h3 h9 hn
  exact ⟨halfBoundThree110 hlarge rfl h1 h2,hcop,hsup⟩
end Stage110
