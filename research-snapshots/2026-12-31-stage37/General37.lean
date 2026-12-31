import Statement36
import Copla27

namespace Cubic850.N37.General
open Real

/-- Two consecutive integral Padé pairs, with the two equivalent cubic
congruences. This is an explicit hypothesis, not a Lean axiom. -/
def bound (c : ℕ) : ℕ := 216*(c/14+2)/25+1

def CubeCertificate (c : ℕ) : Prop :=
  ∃ P Q P' Q' : ℤ,
    P*Q' ≠ P'*Q ∧
    |(P:ℝ)| ≤ (2:ℝ)^(bound c) ∧
    |(Q:ℝ)| ≤ (2:ℝ)^(bound c) ∧
    |(P':ℝ)| ≤ (2:ℝ)^(bound c) ∧
    |(Q':ℝ)| ≤ (2:ℝ)^(bound c) ∧
    (∀ X : ℤ, X^3 ≡ -3 [ZMOD (2:ℤ)^c] →
      (2:ℤ)^c ∣ P-X*Q ∧ (2:ℤ)^c ∣ P'-X*Q') ∧
    (∀ Y : ℤ, 3*Y^3 ≡ 1 [ZMOD (2:ℤ)^c] →
      (2:ℤ)^c ∣ Y*P+Q ∧ (2:ℤ)^c ∣ Y*P'+Q')

def PadeCertificate : Prop := ∀ c : ℕ, 78156 < c → CubeCertificate c

theorem logHeightBound {c : ℕ} (hc : 78156 < c) {X : ℤ}
    (hX : log (|(X:ℝ)|+1) ≤ (8/21*(c:ℝ)+2)*log 2)
    {L : ℤ} (hL : (2:ℤ)^c ∣ L)
    (hH : |(L:ℝ)| ≤ (|(X:ℝ)|+1)*(2:ℝ)^(bound c)) : L = 0 := by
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
  have hc' : (78156:ℝ) < c := by exact_mod_cast hc
  have h2 : 0 < log 2 := log_pos (by norm_num)
  push_cast at hh
  have hb : (25:ℝ)*(bound c:ℕ) ≤ 216*((c/14:ℕ):ℝ)+432+25 := by
    exact_mod_cast (show 25*bound c ≤ 216*(c/14+2)+25 by unfold bound;omega)
  have hh' : (c:ℝ)*log 2 ≤ ((8/21*(c:ℝ)+2)+(bound c:ℝ))*log 2 := by
    linarith only [hh,hX]
  have hcon := (mul_le_mul_right h2).mp hh'
  linarith

theorem excludesRoots {c : ℕ} (hc : 78156 < c) (cert : CubeCertificate c)
    {X : ℤ} (hX : log (|(X:ℝ)|+1) ≤ (8/21*(c:ℝ)+2)*log 2) :
    ¬ (X^3 ≡ -3 [ZMOD (2:ℤ)^c]) ∧ ¬ (3*X^3 ≡ 1 [ZMOD (2:ℤ)^c]) := by
  obtain ⟨P,Q,P',Q',hdet,hP,hQ,hP',hQ',hA,hB⟩ := cert
  have Hsub (A B : ℤ) (hA : |(A:ℝ)| ≤ (2:ℝ)^(bound c))
      (hB : |(B:ℝ)| ≤ (2:ℝ)^(bound c)) :
      |((A-X*B:ℤ):ℝ)| ≤ (|(X:ℝ)|+1)*(2:ℝ)^(bound c) := by
    push_cast
    calc
      |(A:ℝ)-(X:ℝ)*(B:ℝ)| ≤ |(A:ℝ)| + |(X:ℝ)*(B:ℝ)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,add_mul,one_mul]
        linarith [mul_le_mul_of_nonneg_left hB (abs_nonneg (X:ℝ))]
  have Hadd (A B : ℤ) (hA : |(A:ℝ)| ≤ (2:ℝ)^(bound c))
      (hB : |(B:ℝ)| ≤ (2:ℝ)^(bound c)) :
      |((X*A+B:ℤ):ℝ)| ≤ (|(X:ℝ)|+1)*(2:ℝ)^(bound c) := by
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
theorem height3m {p q a b c d t u m : ℕ} (s : Baja23 p q a b c d t u)
    (hum : 3*m=u) {j : ℕ} (hj : 3*j ≤ t+1) :
    log ((3:ℝ)^j*(q:ℝ)^m+1) ≤ (8/21*(c:ℝ)+2)*log 2 := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast s.hq.one_lt.le
  have hq0 : (0:ℝ) < q := by positivity
  have hqlog : 0 ≤ log (q:ℝ) := log_nonneg hq
  have h3 : 0 ≤ log (3:ℝ) := log_nonneg (by norm_num)
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hu : (3:ℝ) ≤ u := by exact_mod_cast s.u3
  have hmlog : 3*(m:ℝ)*log q = (u:ℝ)*log q := by
    have H : 3*(m:ℝ)=u := by exact_mod_cast hum
    rw [H]
  have hulog := mul_le_mul_of_nonneg_right hu hqlog
  have hu3 := mul_le_mul_of_nonneg_right hu h3
  have hcoup := s.copla27
  have ht := log_le_log (by positivity : 0 < (3:ℝ)^t)
    (by exact_mod_cast s.mil.2.2.le : (3:ℝ)^t ≤ q)
  rw [log_pow] at ht
  have hj' : 3*(j:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast hj
  have hj'' := mul_le_mul_of_nonneg_right hj' h3
  have hbase : 1 ≤ (3:ℝ)^j*(q:ℝ)^m :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤3)) (one_le_pow₀ hq)
  have hbig := log_le_log (by positivity : 0 < (3:ℝ)^j*(q:ℝ)^m+1)
    (show (3:ℝ)^j*(q:ℝ)^m+1 ≤ 2*((3:ℝ)^j*(q:ℝ)^m) by linarith)
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at hbig
  linarith only [hbig,hcoup,ht,hj'',hmlog,hulog,hu3,h2,h3]

theorem exclude3m_from_pade (H : PadeCertificate)
    {p q a b c d t u : ℕ} (s : Baja23 p q a b c d t u) (hdiv : 3 ∣ u) : False := by
  let m := u/3
  have hum : 3*m=u := by dsimp [m];omega
  have hbu := s.mil.2.1
  have hmu : 3≤u := s.u3
  have hc : 78156 < c := by
    have Hc := s.grande.2
    have Hprod := Nat.mul_le_mul (show 26*1002≤26*b by omega) hmu
    omega
  have ht := s.basic.2.2.1
  have ht3 : ¬ 3 ∣ t := by
    intro hd
    have h := Nat.dvd_gcd hd hdiv
    rw [ht.gcd_eq_one] at h
    omega
  have hmod : t%3=1 ∨ t%3=2 := by omega
  have hm : (3:ℤ)^t*(q:ℤ)^u ≡ 1 [ZMOD (2:ℤ)^c] := by
    apply Int.modEq_iff_dvd.mpr
    use -(p:ℤ)^d
    have hh : (2:ℤ)^c*(p:ℤ)^d + 1 = (3:ℤ)^t*(q:ℤ)^u := by exact_mod_cast s.right
    linarith
  let Y : ℤ := (3:ℤ)^(t/3)*(q:ℤ)^m
  rcases hmod with h|h
  · have ht' : t=3*(t/3)+1 := by omega
    have hy : 3*Y^3 ≡ 1 [ZMOD (2:ℤ)^c] := by
      convert hm using 1
      dsimp [Y]
      rw [mul_pow,←pow_mul,←pow_mul,show t/3*3=3*(t/3) by omega]
      have E : (3:ℤ)^t = (3:ℤ)^(3*(t/3)+1) := congrArg (fun e : ℕ => (3:ℤ)^e) ht'
      rw [E,pow_succ,show m*3=u by omega]
      ring
    have hheight : log (|(Y:ℝ)|+1) ≤ (8/21*(c:ℝ)+2)*log 2 := by
      dsimp [Y]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact height3m s hum (show 3*(t/3) ≤ t+1 by omega)
    exact (excludesRoots hc (H c hc) hheight).2 hy
  · let X := -3*Y
    have ht' : t=3*(t/3)+2 := by omega
    have hy : 9*Y^3 ≡ 1 [ZMOD (2:ℤ)^c] := by
      convert hm using 1
      dsimp [Y]
      rw [mul_pow,←pow_mul,←pow_mul,show t/3*3=3*(t/3) by omega]
      have E : (3:ℤ)^t = (3:ℤ)^(3*(t/3)+2) := congrArg (fun e : ℕ => (3:ℤ)^e) ht'
      rw [E,pow_add,show m*3=u by omega]
      ring
    have hx : X^3 ≡ -3 [ZMOD (2:ℤ)^c] := by
      have hh := (Int.ModEq.refl (-3:ℤ)).mul hy
      convert hh using 1 <;> dsimp [X] <;> ring
    have hheight : log (|(X:ℝ)|+1) ≤ (8/21*(c:ℝ)+2)*log 2 := by
      dsimp [X,Y]
      push_cast
      rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_of_nonneg (by positivity)]
      have E : 3*((3:ℝ)^(t/3)*(q:ℝ)^m) = (3:ℝ)^(t/3+1)*(q:ℝ)^m := by rw [pow_succ];ring
      rw [E]
      exact height3m s hum (show 3*(t/3+1) ≤ t+1 by omega)
    exact (excludesRoots hc (H c hc) hheight).1 hx

theorem descending_two_from_pade (H : PadeCertificate)
    {p q a b c d t u r : ℕ} (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d<b) :
    u ∈ [5,7] := by
  have hu := cuatro850 h hdb
  have hr := (general23 h).1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,_,hu3,ho,htu,hx,hy⟩ := h
  rw [hr,pow_one] at hx
  have sol : Baja23 p q a b c d t u := ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hdb,hu3,ho,htu,hx,hy⟩
  have hnd : ¬ 3 ∣ u := fun hdiv => exclude3m_from_pade H sol hdiv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu ⊢
  rcases hu with rfl|rfl|rfl|rfl
  · exact False.elim (hnd (by decide))
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hnd (by decide))
end Cubic850.N37.General
#print axioms Cubic850.N37.General.height3m
#print axioms Cubic850.N37.General.exclude3m_from_pade
#print axioms Cubic850.N37.General.descending_two_from_pade
