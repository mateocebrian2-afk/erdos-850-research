import Log31
namespace Cubic850.N31
open Real N30 Momentos26
set_option maxHeartbeats 1500000

/-- All two-parameter certificates can use the actual value of c/K,
including the small extra budget term 15/2. -/
theorem parameter15 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) :
    let n := c/1152
    let K : ℝ := 100*n
    let R : ℝ := (c:ℝ)/K
    let T : ℝ := (t:ℝ)/K
    let A : ℝ := log q/(K*log 2)
    339 ≤ n ∧ 11.52 ≤ R ∧ R < 11.554 ∧ 0 < T ∧ T < 0.471 ∧
    1.5849624*T < A ∧
    15*A + (T+15/K)/2*1.5849624 ≤ R := by
  intro n K R T A
  obtain ⟨_,_,hz,_,_,_,_,_,_,_⟩ := s.altos26 (by decide)
  have hc : 390780 < c := by have := s.grande.2;have := s.mil.2.1;omega
  have hn : 339 ≤ n := by dsimp [n];omega
  have hcL : 1152*n ≤ c := by dsimp [n];omega
  have hcU : c < 1152*(n+1) := by dsimp [n];omega
  have hn' : 339 ≤ (n:ℝ) := by exact_mod_cast hn
  have Kpos : 0 < K := by dsimp [K];positivity
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hR : 11.52 ≤ R := by
    apply (le_div_iff₀ Kpos).mpr
    have H : (1152:ℝ)*n ≤ c := by exact_mod_cast hcL
    dsimp [K]
    linarith
  have hR' : R < 11.554 := by
    apply (div_lt_iff₀ Kpos).mpr
    have H : (c:ℝ) < 1152*((n:ℝ)+1) := by exact_mod_cast hcU
    dsimp [K]
    linarith
  have hT : 0 < T := by
    have ht := s.tu
    exact div_pos (by exact_mod_cast (show 0<t by omega)) Kpos
  have hata : 1.5849624*T < A := by
    have H := mul_le_mul_of_nonneg_left log3Sharp (Nat.cast_nonneg (α:=ℝ) t)
    have H' : (t:ℝ)*(1.5849624*log 2) < log q := H.trans_lt hz
    dsimp [T,A]
    apply (lt_div_iff₀ (mul_pos Kpos h2)).mpr
    convert H' using 1
    field_simp
  have hb : 15*A+(T+15/K)/2*1.5849624 ≤ R := by
    have H := s.copla27
    have H' := mul_le_mul_of_nonneg_left log3Sharp (show 0 ≤ ((t:ℝ)+15)/2 by positivity)
    have hh : 15*log q+((t:ℝ)+15)/2*(1.5849624*log 2) ≤ (c:ℝ)*log 2 := by
      norm_num at H;linarith only [H,H']
    apply le_of_mul_le_mul_right _ (mul_pos Kpos h2)
    dsimp [A,T,R]
    convert hh using 1 <;> field_simp <;> ring
  have h15K : 0 < 15/K := by positivity
  have htU : T < 0.471 := by linarith only [hata,hb,hR',h15K]
  exact ⟨hn,hR,hR',hT,htU,hata,hb⟩

/-- Only the analytic upper estimate is now missing, expressed without
the vertical transport minimizer and with the exact c remainder. -/
def Techo15Sharp : Prop :=
  ∀ {n t q c : ℕ} {B : ℤ}, 339 ≤ n → 1152*n ≤ c → c < 1152*(n+1) →
    1 < q → (B=(q:ℤ) ∨ B=-(q:ℤ)) →
    (t:ℝ)*log 3 < log q →
    15*log q + ((t:ℝ)+15)/2*log 3 ≤ (c:ℝ)*log 2 →
    ∀ (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ),
      (∀ j,m j < heights n (l j)) →
      Function.Injective (fun j => ((l j).val,m j)) →
      (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0 →
      ∀ τ : Equiv.Perm (Id7 n),
      (∀ σ,dotAny e (fun j => (l j).val) σ ≤ dotAny e (fun j => (l j).val) τ) →
      log |(inter e (fun j => t*(l j).val+15*(shifts n (l j)+m j))
        (fun j => (B:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j))).det|+
        (dotAny e (fun j => (l j).val) τ:ℝ)*log q ≤
      (70.4395*(100*n:ℝ)^2+1.245*(100*n:ℝ)*((c:ℝ)-1152*n))*log 2

theorem quince_condicional31 (H : Techo15Sharp) {p q a b c d t : ℕ}
    (s : Baja23 p q a b c d t 15) : False := by
  let n := c/1152
  obtain ⟨B,e,l,m,τ,hn,hc,hB,hm,hi,hd,hmax,hlo⟩ := preparedSharp15 s
  have hcU : c < 1152*(n+1) := by dsimp [n];omega
  obtain ⟨_,_,hz,_,_,_,_,_,_,_⟩ := s.altos26 (by decide)
  have hcp := s.copla27
  norm_num only [Nat.cast_ofNat] at hcp
  have hup := H hn hc hcU s.hq.one_lt hB hz hcp e l m hm hi hd τ hmax
  exact not_lt_of_ge hup hlo

end Cubic850.N31
#print axioms Cubic850.N31.parameter15
#print axioms Cubic850.N31.quince_condicional31
