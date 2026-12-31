import Statement36
import Copla27

namespace Cubic850.N37
open Real

/-- Two consecutive integral Padé pairs, with the two equivalent cubic
congruences. This is an explicit hypothesis, not a Lean axiom. -/
def CubeCertificate (c : ℕ) : Prop :=
  ∃ P Q P' Q' : ℤ,
    P*Q' ≠ P'*Q ∧
    |(P:ℝ)| ≤ (2:ℝ)^(9*(c/14+2)) ∧
    |(Q:ℝ)| ≤ (2:ℝ)^(9*(c/14+2)) ∧
    |(P':ℝ)| ≤ (2:ℝ)^(9*(c/14+2)) ∧
    |(Q':ℝ)| ≤ (2:ℝ)^(9*(c/14+2)) ∧
    (∀ X : ℤ, X^3 ≡ -3 [ZMOD (2:ℤ)^c] →
      (2:ℤ)^c ∣ P-X*Q ∧ (2:ℤ)^c ∣ P'-X*Q') ∧
    (∀ Y : ℤ, 3*Y^3 ≡ 1 [ZMOD (2:ℤ)^c] →
      (2:ℤ)^c ∣ Y*P+Q ∧ (2:ℤ)^c ∣ Y*P'+Q')

def PadeCertificate : Prop := ∀ c : ℕ, 234468 < c → CubeCertificate c

theorem logHeightBound {c : ℕ} (hc : 234468 < c) {X : ℤ}
    (hX : log (|(X:ℝ)|+1) ≤ (20/57*(c:ℝ)+2)*log 2)
    {L : ℤ} (hL : (2:ℤ)^c ∣ L)
    (hH : |(L:ℝ)| ≤ (|(X:ℝ)|+1)*(2:ℝ)^(9*(c/14+2))) : L = 0 := by
  by_contra hn
  obtain ⟨k,hk⟩ := hL
  have hk0 : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; contradiction
  have hk1 : 1 ≤ |(k:ℝ)| := by
    have hkabs : (0:ℤ) < |k| := abs_pos.mpr hk0
    exact_mod_cast (show (1:ℤ) ≤ |k| by omega)
  have he : (2:ℝ)^c ≤ |(L:ℝ)| := by
    rw [hk,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^c)]
    simpa using mul_le_mul_of_nonneg_left hk1 (show 0 ≤ (2:ℝ)^c by positivity)
  have h0 : 0 < (2:ℝ)^c := by positivity
  have hh := log_le_log h0 (he.trans hH)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hh
  have hd : (14:ℝ)*(c/14:ℕ) ≤ c := by exact_mod_cast (show 14*(c/14) ≤ c by omega)
  have hc' : (234468:ℝ) < c := by exact_mod_cast hc
  have h2 : 0 < log 2 := log_pos (by norm_num)
  push_cast at hh
  have hh' : (c:ℝ)*log 2 ≤ ((20/57*(c:ℝ)+2)+9*((c/14:ℕ):ℝ)+18)*log 2 := by
    linarith only [hh,hX]
  have hcon := (mul_le_mul_right h2).mp hh'
  linarith

theorem excludesRoots {c : ℕ} (hc : 234468 < c) (cert : CubeCertificate c)
    {X : ℤ} (hX : log (|(X:ℝ)|+1) ≤ (20/57*(c:ℝ)+2)*log 2) :
    ¬ (X^3 ≡ -3 [ZMOD (2:ℤ)^c]) ∧ ¬ (3*X^3 ≡ 1 [ZMOD (2:ℤ)^c]) := by
  obtain ⟨P,Q,P',Q',hdet,hP,hQ,hP',hQ',hA,hB⟩ := cert
  have Hsub (A B : ℤ) (hA : |(A:ℝ)| ≤ (2:ℝ)^(9*(c/14+2)))
      (hB : |(B:ℝ)| ≤ (2:ℝ)^(9*(c/14+2))) :
      |((A-X*B:ℤ):ℝ)| ≤ (|(X:ℝ)|+1)*(2:ℝ)^(9*(c/14+2)) := by
    push_cast
    calc
      |(A:ℝ)-(X:ℝ)*(B:ℝ)| ≤ |(A:ℝ)| + |(X:ℝ)*(B:ℝ)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,add_mul,one_mul]
        linarith [mul_le_mul_of_nonneg_left hB (abs_nonneg (X:ℝ))]
  have Hadd (A B : ℤ) (hA : |(A:ℝ)| ≤ (2:ℝ)^(9*(c/14+2)))
      (hB : |(B:ℝ)| ≤ (2:ℝ)^(9*(c/14+2))) :
      |((X*A+B:ℤ):ℝ)| ≤ (|(X:ℝ)|+1)*(2:ℝ)^(9*(c/14+2)) := by
    push_cast
    calc
      |(X:ℝ)*(A:ℝ)+(B:ℝ)| ≤ |(X:ℝ)*(A:ℝ)| + |(B:ℝ)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,add_mul,one_mul]
        linarith [mul_le_mul_of_nonneg_left hA (abs_nonneg (X:ℝ))]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := hA X h
    have H1 := logHeightBound hc hX h1 (Hsub P Q hP hQ)
    have H2 := logHeightBound hc hX h2 (Hsub P' Q' hP' hQ')
    apply hdet
    have E1 : P=X*Q := sub_eq_zero.mp H1
    have E2 : P'=X*Q' := sub_eq_zero.mp H2
    rw [E1,E2]; ring
  · intro h
    obtain ⟨h1,h2⟩ := hB X h
    have H1 := logHeightBound hc hX h1 (Hadd P Q hP hQ)
    have H2 := logHeightBound hc hX h2 (Hadd P' Q' hP' hQ')
    apply hdet
    have E1 : Q= -(X*P) := by omega
    have E2 : Q'= -(X*P') := by omega
    rw [E1,E2]; ring

/-- The arithmetic of the descending solution provides the height required
by the cubic approximation criterion. -/
theorem height9 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 9)
    {j : ℕ} (hj : 3*j ≤ t+1) :
    log ((3:ℝ)^j*(q:ℝ)^3+1) ≤ (20/57*(c:ℝ)+2)*log 2 := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast s.hq.one_lt.le
  have hq0 : (0:ℝ) < q := by positivity
  have h3 : 0 ≤ log (3:ℝ) := log_nonneg (by norm_num)
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hcoup := s.copla27
  norm_num only [Nat.cast_ofNat] at hcoup
  have ht := log_le_log (by positivity : 0 < (3:ℝ)^t)
    (by exact_mod_cast s.mil.2.2.le : (3:ℝ)^t ≤ q)
  rw [log_pow] at ht
  have hj' : 3*(j:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast hj
  have hj'' := mul_le_mul_of_nonneg_right hj' h3
  have h32 : log (3:ℝ) ≤ 2*log 2 := by
    have H := log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤2^2)
    simpa [log_pow] using H
  have hbase : 1 ≤ (3:ℝ)^j*(q:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤3)) (one_le_pow₀ hq)
  have hbig := log_le_log (by positivity : 0 < (3:ℝ)^j*(q:ℝ)^3+1)
    (show (3:ℝ)^j*(q:ℝ)^3+1 ≤ 2*((3:ℝ)^j*(q:ℝ)^3) by linarith)
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at hbig
  norm_num at hbig
  linarith only [hbig,hcoup,ht,hj'',h32,h2,h3]

theorem exclude9_from_pade (H : PadeCertificate)
    {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 9) : False := by
  have hc : 234468 < c := by have := s.grande.2;have := s.mil.2.1;omega
  have ht := s.basic.2.2.1
  have ht3 : ¬ 3 ∣ t := by
    intro hd
    have h := Nat.dvd_gcd hd (show 3 ∣ 9 by decide)
    rw [ht.gcd_eq_one] at h
    omega
  have hmod : t%3=1 ∨ t%3=2 := by omega
  have hm : (3:ℤ)^t*(q:ℤ)^9 ≡ 1 [ZMOD (2:ℤ)^c] := by
    apply Int.modEq_iff_dvd.mpr
    use -(p:ℤ)^d
    have hh : (2:ℤ)^c*(p:ℤ)^d + 1 = (3:ℤ)^t*(q:ℤ)^9 := by exact_mod_cast s.right
    linarith
  let Y : ℤ := (3:ℤ)^(t/3)*(q:ℤ)^3
  rcases hmod with h|h
  · have ht' : t=3*(t/3)+1 := by omega
    have hy : 3*Y^3 ≡ 1 [ZMOD (2:ℤ)^c] := by
      convert hm using 1
      dsimp [Y]
      rw [mul_pow,←pow_mul,←pow_mul,show t/3*3=3*(t/3) by omega]
      have E : (3:ℤ)^t = (3:ℤ)^(3*(t/3)+1) := congrArg (fun e : ℕ => (3:ℤ)^e) ht'
      rw [E,pow_succ]
      ring
    have hheight : log (|(Y:ℝ)|+1) ≤ (20/57*(c:ℝ)+2)*log 2 := by
      dsimp [Y]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact height9 s (show 3*(t/3) ≤ t+1 by omega)
    exact (excludesRoots hc (H c hc) hheight).2 hy
  · let X := -3*Y
    have ht' : t=3*(t/3)+2 := by omega
    have hy : 9*Y^3 ≡ 1 [ZMOD (2:ℤ)^c] := by
      convert hm using 1
      dsimp [Y]
      rw [mul_pow,←pow_mul,←pow_mul,show t/3*3=3*(t/3) by omega]
      have E : (3:ℤ)^t = (3:ℤ)^(3*(t/3)+2) := congrArg (fun e : ℕ => (3:ℤ)^e) ht'
      rw [E,pow_add]
      ring
    have hx : X^3 ≡ -3 [ZMOD (2:ℤ)^c] := by
      have hh := (Int.ModEq.refl (-3:ℤ)).mul hy
      convert hh using 1 <;> dsimp [X] <;> ring
    have hheight : log (|(X:ℝ)|+1) ≤ (20/57*(c:ℝ)+2)*log 2 := by
      dsimp [X,Y]
      push_cast
      rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_of_nonneg (by positivity)]
      have E : 3*((3:ℝ)^(t/3)*(q:ℝ)^3) = (3:ℝ)^(t/3+1)*(q:ℝ)^3 := by rw [pow_succ];ring
      rw [E]
      exact height9 s (show 3*(t/3+1) ≤ t+1 by omega)
    exact (excludesRoots hc (H c hc) hheight).1 hx

theorem descending_three_from_pade (H : PadeCertificate)
    {p q a b c d t u r : ℕ} (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d<b) :
    u ∈ [3,5,7] := by
  rcases N36.descending_remainder h hdb with hh|⟨rfl,_,_⟩
  · exact hh
  · have hr := (general23 h).1
    obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,_,hu3,ho,htu,hx,hy⟩ := h
    rw [hr,pow_one] at hx
    exact (exclude9_from_pade H (Baja23.mk hp hq h5 h11 ha hc h6 hb hd hdb hu3 ho htu hx hy)).elim

end Cubic850.N37
#print axioms Cubic850.N37.logHeightBound
#print axioms Cubic850.N37.excludesRoots
#print axioms Cubic850.N37.height9
#print axioms Cubic850.N37.exclude9_from_pade
#print axioms Cubic850.N37.descending_three_from_pade
