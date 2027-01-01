import Height77
import Transfer77

namespace Stage77
open Cubic850 Stage75 Stage76
set_option maxHeartbeats 2000000

theorem base77 (b u : ℕ) (h6 : 6 ∣ b) (h0 : 0<b) :
    2700*b ≤ 40*bound77 b u := by
  unfold bound77
  split_ifs with h
  · subst b
    split <;> omega
  all_goals omega

/-- 2^a > p^(27b/40), in integer powers, for every admissible b. -/
theorem inverse77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(27*b) < (2^a)^40 := by
  obtain ⟨h6,hb,_⟩ := inputs75 h hca hu15
  have H := Nat.pow_lt_pow_left (height77 h hpmin hca hu15) (by decide : (40:ℕ)≠0)
  rw [←pow_mul,←pow_mul,Nat.mul_comm 100 40,pow_mul (2^a) 40 100] at H
  by_contra! hle
  have K := Nat.pow_le_pow_left hle 100
  rw [←pow_mul p (27*b) 100] at K
  exact H.not_ge (K.trans (Nat.pow_le_pow_right (by omega)
    (by have := base77 b u h6 hb; rw [Nat.mul_comm (bound77 b u) 40]; omega)))

theorem exponent77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    (335*u+392)*b < 200*d := by
  have H := fromBinary77 h hpmin hca (by decide) (inverse77 h hpmin hca hu15)
  nlinarith only [H]

theorem near77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) (hb : 24≤b) :
    p^(b-1) < 2^a ∧ (100*u+98)*b < 50*(d+u) := by
  have hb' : p^(b-1)<2^a := by
    have H := height77 h hpmin hca hu15
    have he : (b-1)*100 ≤ bound77 b u := by
      unfold bound77
      split_ifs <;> omega
    by_contra! hle
    have K := Nat.pow_le_pow_left hle 100
    rw [←pow_mul p (b-1) 100] at K
    exact H.not_ge (K.trans (Nat.pow_le_pow_right (by omega) he))
  refine ⟨hb',?_⟩
  have H := transfer75 h hpmin hca hb'
  have hu' := congrArg (fun x : ℕ => x*u) (Nat.sub_add_cancel (by omega : 1≤b))
  dsimp at hu'
  nlinarith only [hu',H]

/-- No upper bound on u in this estimate. -/
theorem degree77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : 42≤b) :
    25*scale77 b + 49*b < 25*d := by
  have H := transfer77 (M:=1) h hpmin hca (by decide)
    (by rw [pow_one]; exact high77 h hpmin hca hb : p^(scale77 b)<((2^a)^u*p^(b*u))^1)
  omega

theorem cubic77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : 390≤b) :
    2200*b^3 + 49*b < 25*d := by
  have H := degree77 h hpmin hca (by omega)
  rw [scale77,if_pos hb] at H
  omega

end Stage77
#print axioms Stage77.inverse77
#print axioms Stage77.exponent77
#print axioms Stage77.near77
#print axioms Stage77.degree77
#print axioms Stage77.cubic77
