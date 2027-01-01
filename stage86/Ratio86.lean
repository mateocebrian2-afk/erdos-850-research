import Bases86
namespace Stage86
open Real Stage85
set_option maxHeartbeats 1500000
variable {p d M E T H : ℕ}

theorem prime86 (h : Narrow85 p d M E T) : 3<p := by
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ)<p by exact_mod_cast h.hp.pos)
  exact_mod_cast (show (3:ℝ)<p by linarith only [hp,h.hpL])

private theorem signedLogs86 (a : ℕ) (_ha : 0<a) (k : ℤ) :
    log (↑(a^(-k).toNat):ℝ)-log (↑(a^k.toNat):ℝ) = -(k:ℝ)*log a ∧
    log (↑(a^(-k).toNat):ℝ)+log (↑(a^k.toNat):ℝ) = |(k:ℝ)| *log a := by
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  rcases le_total 0 k with hk|hk
  · have hh : (0:ℝ)≤k := by exact_mod_cast hk
    have hh' : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
    simp [Int.toNat_eq_zero.mpr (neg_nonpos.mpr hk), hh',abs_of_nonneg hh]
  · have hh : (k:ℝ)≤0 := by exact_mod_cast hk
    have hh' : ((-k).toNat : ℝ) = -(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hk)
    simp [Int.toNat_eq_zero.mpr hk, hh',abs_of_nonpos hh]

private theorem normalize86 {a b c : ℤ} {U V M : ℕ} (ha : a≠0)
    (he : a*U+b*V=c*M) :
    ∃ B C : ℤ, B.natAbs=b.natAbs ∧
      (a.natAbs:ℝ)*U+(B:ℝ)*V=(C:ℝ)*M := by
  have hh : (a:ℝ)*U+(b:ℝ)*V=(c:ℝ)*M := by exact_mod_cast he
  rw [Int.cast_natAbs, Int.cast_abs]
  rcases lt_or_gt_of_ne ha with h|h
  · refine ⟨-b,-c,by simp,?_⟩
    rw [abs_of_neg (by exact_mod_cast h : (a:ℝ)<0),Int.cast_neg,Int.cast_neg]
    linarith
  · exact ⟨b,c,rfl,by rw [abs_of_pos (by exact_mod_cast h : (0:ℝ)<a)];exact hh⟩

/-- Clear the signed exponents using numerator and denominator separately.
    Reduction to lowest terms is unnecessary because every removed factor
    is already prime to p. -/
theorem signedBases86 (h : Narrow85 p d M E T)
    {A B U S : ℕ} (hA : 0<A) (hAp : A<p) (hB : 0<B) (hBp : B<p)
    {α β γ : ℤ} (hα : α≠0) (hα' : α.natAbs≤H) 
    (hr : α*U+β*S=γ*M) (hg : Nat.gcd M S ≤ 3*H)
    (hl : (U:ℝ)*log A+S*log B=E*log 2+T*log 3)
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : a+b≤3.82) (hbc : b*(1+c)≤1.81) (hc' : c≤1.46)
    (hS : (S:ℝ)≤c*M*log p)
    (hx : (U:ℝ)*log A*H+S*log A*(β.natAbs:ℝ) ≤ (a-1)*M*log p*H)
    (hy : (H:ℝ)*log B+β.natAbs*log A ≤ b*H) :
    Nonempty (Bases86 p M E T H) := by
  letI : Fact p.Prime := ⟨h.hp⟩
  obtain ⟨u,v,hu,he⟩ := normalize86 hα hr
  let j := α.natAbs
  have hj : 0<j := Int.natAbs_pos.mpr hα
  have hjH : (j:ℝ)≤H := by exact_mod_cast hα'
  have hp0 : 0 < log p := by linarith only [h.hpL]
  have hm : (0:ℝ)<M := by exact_mod_cast h.hm
  have ha0 : 0 ≤ log A := log_nonneg (by exact_mod_cast hA)
  have hb0 : 0 ≤ log B := log_nonneg (by exact_mod_cast hB)
  have hza : (A:ZMod p) ≠ 0 :=
    fun hu => Nat.not_dvd_of_pos_of_lt hA hAp ((ZMod.natCast_eq_zero_iff _ _).mp hu)
  have hzb : (B:ZMod p) ≠ 0 :=
    fun hu => Nat.not_dvd_of_pos_of_lt hB hBp ((ZMod.natCast_eq_zero_iff _ _).mp hu)
  have hu' : |(u:ℝ)| = (β.natAbs:ℝ) := by rw [← hu,Int.cast_natAbs,Int.cast_abs]
  have hu1 := signedLogs86 A hA u
  have hv1 := signedLogs86 A hA v
  refine ⟨⟨S,j,A^(-v).toNat,A^v.toNat,B^j*A^(-u).toNat,A^u.toNat,
    a,b,c,ha,hb,hc,hab,hbc,hc',hj,hα',hg,hS,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [Nat.cast_pow];exact pow_ne_zero _ hza
  · rw [Nat.cast_pow];exact pow_ne_zero _ hza
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ hzb) (pow_ne_zero _ hza)
  · rw [Nat.cast_pow];exact pow_ne_zero _ hza
  · have hh := abs_add_le ((j:ℝ)*U) ((u:ℝ)*S)
    change (j:ℝ)*U+(u:ℝ)*S=(v:ℝ)*M at he
    rw [he, abs_mul, abs_of_pos hm, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) U), abs_mul, hu', abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S)] at hh
    have hcost : |(v:ℝ)| * log A ≤ (a-1)*log p*H := by
      apply le_of_mul_le_mul_right _ hm
      linarith only [mul_le_mul_of_nonneg_right hh ha0, hx,
        mul_le_mul_of_nonneg_right hjH (show 0≤(U:ℝ)*log A by positivity)]
    linarith only [hv1.2,hcost,mul_le_mul_of_nonneg_right hjH hp0.le]
  · rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity), Nat.cast_pow B j,log_pow]
    have hu2 := hu1.2
    rw [hu'] at hu2
    linarith only [hu2,hy,mul_le_mul_of_nonneg_right hjH hb0]
  · rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity), Nat.cast_pow B j,log_pow]
    change (j:ℝ)*U+(u:ℝ)*S=(v:ℝ)*M at he
    field_simp
    linarith only [congrArg (fun t : ℝ => t*log A) he,
      congrArg (fun t : ℝ => t*M) hv1.1, congrArg (fun t : ℝ => t*S) hu1.1,
      congrArg (fun t : ℝ => t*j) hl]

end Stage86
#print axioms Stage86.signedBases86
