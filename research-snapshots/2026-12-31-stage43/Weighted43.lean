import Effective42
import SquareLink42
import Mathlib.NumberTheory.Multiplicity

namespace Erdos850.N43
open Real
set_option maxHeartbeats 2000000

/-- Arithmetic reduction and the 2-adic LTE step. -/
theorem dyadicSize {a c b d t u p q : ℕ}
    (hu : u=5 ∨ u=7) (ha : 2≤a) (hac : a≤c) (ht : u<t)
    (htp : t<2*p)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    2^a < 8*p := by
  let T := t-u
  have hT : 0<T := by dsimp [T]; omega
  have hTc : T+u=t := by dsimp [T]; omega
  have E : 2^c*p^d+1=3^T*(2^a*p^b+1)^u := by
    rw [H1,mul_pow,←mul_assoc,←pow_add,hTc]
    exact H2
  have F : 3^T≡1 [MOD 2^a] := by
    have H1m : 2^a*p^b+1 ≡ 1 [MOD 2^a] := by
      unfold Nat.ModEq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)]
      simp
    have H2m : 2^c*p^d+1 ≡ 1 [MOD 2^a] := by
      unfold Nat.ModEq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hac) _)]
      simp
    have Q := (Nat.ModEq.refl (3^T)).mul (H1m.pow u)
    rw [one_pow,Nat.mul_one,←E] at Q
    exact Q.symm.trans H2m
  have Fd : 2^a∣3^T-1 := Nat.modEq_iff_dvd' (one_le_pow₀ (by decide) : 1≤(3:ℕ)^T) |>.mp F.symm
  have TO := Erdos850.N42.oddT hu ha (by omega) H1 H2
  have hEven : Even T := by
    rw [even_iff_two_dvd]
    apply Nat.dvd_of_mod_eq_zero
    dsimp [T]
    rcases hu with rfl|rfl <;> omega
  have hNZ : 3^T-1≠0 := by
    have hh : 3^1≤(3:ℕ)^T := pow_le_pow_right₀ (by decide) hT
    omega
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := (padicValNat_dvd_iff_le hNZ).mp Fd
  have HL := padicValNat.pow_two_sub_pow (x:=3) (y:=1) (by decide) (by decide)
    (by decide) (by omega : T≠0) hEven
  simp only [one_pow, Nat.reduceAdd, Nat.reduceSub] at HL
  have h4 : padicValNat 2 4=2 := padicValNat.prime_pow 2
  have h2 : padicValNat 2 2=1 := padicValNat.self (by decide)
  rw [h4,h2] at HL
  have HV : a≤2+padicValNat 2 T := by omega
  have HD : (2:ℕ)^padicValNat 2 T ≤ T := Nat.le_of_dvd hT pow_padicValNat_dvd
  calc
    _ ≤ 2^(2+padicValNat 2 T) := pow_le_pow_right₀ (by decide) HV
    _ = 4*2^padicValNat 2 T := by rw [pow_add]; rfl
    _ ≤ 4*T := Nat.mul_le_mul_left _ HD
    _ < 8*p := by dsimp [T]; omega

/-- A rounded rational specialization of Matveev 2000, Theorem 2.1.
    The weighted coefficient parameter B, not the unweighted maximum,
    is essential. This is a literature hypothesis, not a Lean axiom. -/
def WeightedMatveev : Prop :=
  ∀ (p e T M : ℕ) (B : ℝ), p.Prime → 5≤p → 0<M → 1≤B →
    (e:ℝ)*Real.log 2≤B*Real.log p →
    (T:ℝ)*Real.log 3≤B*Real.log p →
    (M:ℝ)≤B →
    0<(e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p →
    -(20000000000:ℝ)*Real.log p*Real.log (5*B) <
      Real.log ((e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p)

/-- A positive logarithm is bounded by the relative gap. The exact
    two-equation substitution is made before any estimates. -/
theorem positiveForm {a b c d t u p q : ℕ}
    (hu : u=5 ∨ u=7) (hp : 101≤p) (hb : 1≤b) (hd : d<b)
    (ht : u<t)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    a*u<c ∧ 0< b*u-d ∧
    0<((c-a*u:ℕ):ℝ)*Real.log 2-((t-u:ℕ):ℝ)*Real.log 3-
        ((b*u-d:ℕ):ℝ)*Real.log p ∧
    ((c-a*u:ℕ):ℝ)*Real.log 2-((t-u:ℕ):ℝ)*Real.log 3-
        ((b*u-d:ℕ):ℝ)*Real.log p ≤ 7/((2:ℝ)^a*(p:ℝ)^b) := by
  let A : ℕ := 2^a*p^b
  let T := t-u
  have hT : 0<T := by dsimp [T]; omega
  have hu0 : 0<u := by omega
  have hu7 : u≤7 := by omega
  have hbM : d<b*u := by
    have HB : b≤b*u := Nat.le_mul_of_pos_right _ hu0
    omega
  have hA : 0<A := by dsimp [A]; positivity
  have H : 2^c*p^d+1=3^T*(A+1)^u := by
    dsimp [A]
    rw [H1,mul_pow,←mul_assoc,←pow_add,show T+u=t by dsimp [T]; omega]
    exact H2
  have hpow : A^u<(A+1)^u := Nat.pow_lt_pow_left (by omega) (by omega)
  have h3 : 1<3^T := one_lt_pow₀ (by decide) (by omega)
  have hsmall : 3^T*A^u < 2^c*p^d := by
    have h := Nat.mul_le_mul_left (3^T) (by omega : A^u+1≤(A+1)^u)
    rw [Nat.mul_add,Nat.mul_one,←H] at h
    omega
  have hlarge : 2^c*p^d<3^T*(A+1)^u := by omega
  have hpR : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have HA : (0:ℝ)<A := by exact_mod_cast hA
  have Ls : Real.log ((3:ℝ)^T*(A:ℝ)^u)<Real.log ((2:ℝ)^c*(p:ℝ)^d) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hsmall)
  have Ll : Real.log ((2:ℝ)^c*(p:ℝ)^d)<Real.log ((3:ℝ)^T*((A:ℝ)+1)^u) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hlarge)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at Ls Ll
  have LA : Real.log (A:ℝ)=(a:ℝ)*Real.log 2+(b:ℝ)*Real.log p := by
    dsimp [A]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hlogp : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<p))
  have hdR : (d:ℝ)<(b:ℝ)*(u:ℝ) := by exact_mod_cast hbM
  have Hpos : 0<((c:ℝ)-(a:ℝ)*u)*Real.log 2-(T:ℝ)*Real.log 3-
      ((b:ℝ)*u-d)*Real.log p := by
    rw [LA] at Ls
    nlinarith
  have haR : (a:ℝ)*u<c := by
    by_contra! h
    have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hlog2.le
    have h2 : 0≤(T:ℝ)*Real.log 3 := mul_nonneg (by positivity) hlog3.le
    have h3 : 0≤((b:ℝ)*u-d)*Real.log p := mul_nonneg (sub_nonneg.mpr hdR.le) hlogp.le
    linarith
  have hac : a*u<c := by exact_mod_cast haR
  have LR : Real.log ((A:ℝ)+1)-Real.log (A:ℝ)≤1/(A:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0<((A:ℝ)+1)/(A:ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have E : ((A:ℝ)+1)/(A:ℝ)-1=1/(A:ℝ) := by field_simp <;> ring
    linarith
  have HL : ((c:ℝ)-(a:ℝ)*u)*Real.log 2-(T:ℝ)*Real.log 3-
      ((b:ℝ)*u-d)*Real.log p ≤ 7/(A:ℝ) := by
    have h1 : (u:ℝ)*(Real.log ((A:ℝ)+1)-Real.log (A:ℝ)) ≤
        (u:ℝ)*(1/(A:ℝ)) := mul_le_mul_of_nonneg_left LR (by positivity)
    have h2 : (u:ℝ)*(1/(A:ℝ))≤7/(A:ℝ) := by
      calc
        _ = (u:ℝ)/(A:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hu7) HA.le
    have h3 : ((c:ℝ)-(a:ℝ)*u)*Real.log 2-(T:ℝ)*Real.log 3-
       ((b:ℝ)*u-d)*Real.log p ≤
       (u:ℝ)*(Real.log ((A:ℝ)+1)-Real.log (A:ℝ)) := by
      rw [LA]
      nlinarith
    exact h3.trans (h1.trans h2)
  refine ⟨hac,by omega,?_,?_⟩
  · push_cast [Nat.cast_sub hac.le,Nat.cast_sub hbM.le]
    exact Hpos
  · push_cast [Nat.cast_sub hac.le,Nat.cast_sub hbM.le]
    simpa [A] using HL

/-- Uniform real inequality b < 1+2e10 log(60 b) forces b < 1e12.
    The proof uses the elementary tangent bound for log. -/
theorem invertBound {b : ℝ} (hb : 0<b)
    (H : b<1+20000000000*Real.log (60*b)) : b<1000000000000 := by
  by_contra! hn
  let N : ℝ := 1000000000000
  have hN : 0<N := by norm_num [N]
  have Hlog : Real.log (60*N)≤46 := by
    have hle : (60*N:ℝ)≤2^46 := by norm_num [N]
    have h := Real.log_le_log (by positivity : 0<60*N) hle
    rw [Real.log_pow] at h
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h h2
    norm_num [N]
    linarith
  have Hratio := Real.log_le_sub_one_of_pos (show 0<b/N by positivity)
  have Hlog' : Real.log (60*b)≤46+b/N-1 := by
    have E : 60*b=(60*N)*(b/N) := by field_simp
    rw [E,Real.log_mul (by positivity) (by positivity)]
    calc
      _ ≤ 46+(b/N-1) := add_le_add Hlog Hratio
      _ = _ := by ring
  dsimp [N] at Hlog'
  linarith

end Erdos850.N43
#print axioms Erdos850.N43.dyadicSize
#print axioms Erdos850.N43.positiveForm
#print axioms Erdos850.N43.invertBound
