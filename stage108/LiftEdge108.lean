import SupportEdge108

/-! A common linear lift for both endpoints and a quadratic lift for the center. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2200000

theorem rowLiftEdge108 {a b p U V : ℕ} (ha : 0<a) (hb : 0<b)
    (hp : p.Prime) (hv : 4*a.factorization p < b.factorization p)
    {z : ℤ} (hz : z^2=(a:ℤ)^2)
    (he : 2*(V:ℤ)*b=(a:ℤ)^2*(4*(U:ℤ)-3*V+z*(8*U-V)+5*U*z^2+U*z^3) ∨
      2*(V:ℤ)*b=-((a:ℤ)^2*(4*(U:ℤ)-3*V+z*(8*U-V)+5*U*z^2+U*z^3))) :
    let k := a.factorization p
    (p:ℤ)^k ∣ 4*(U:ℤ)-3*V ∧
    (p:ℤ)^(2*k) ∣ 2*(4*(U:ℤ)-3*V)+(z^2+2*z)*(8*U-V) := by
  let k := a.factorization p
  let F : ℤ := 4*(U:ℤ)-3*V
  let D : ℤ := 8*(U:ℤ)-V
  let S : ℤ := F+z*D+5*U*z^2+U*z^3
  have hh : 2*V*b=a^2*S.natAbs := by
    rcases he with he|he <;> simpa [Int.natAbs_mul,Int.natAbs_pow,S,F,D] using congrArg Int.natAbs he
  have ha' : (p:ℤ)^k∣(a:ℤ) := by
    exact_mod_cast (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_refl k)
  have hz' : (p:ℤ)^k∣z := by
    apply Int.natAbs_dvd_natAbs.mp
    have hu : z.natAbs=a := by
      have h := congrArg Int.natAbs hz
      simp only [Int.natAbs_pow,Int.natAbs_natCast] at h
      exact Nat.pow_left_injective (by decide : 2≠0) h
    rw [hu]
    simpa using Int.natAbs_dvd_natAbs.mpr ha'
  have h2 : (p:ℤ)^(2*k)∣z^2 := by rw [mul_comm 2,pow_mul];exact pow_dvd_pow_of_dvd hz' _
  have hs : (p:ℤ)^(2*k) ∣ S := by
    by_cases h : S.natAbs=0
    · rw [Int.natAbs_eq_zero.mp h];exact dvd_zero _
    have hu : 4*k ≤ (a^2*S.natAbs).factorization p := by
      rw [←hh]
      by_cases h0 : V=0
      · rw [h0,mul_zero,zero_mul] at hh
        have : 0<a^2*S.natAbs := by have := Nat.pos_of_ne_zero h;positivity
        omega
      rw [Nat.factorization_mul (by positivity) hb.ne',Finsupp.add_apply]
      unfold k
      omega
    rw [Nat.factorization_mul (by positivity) h,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hu
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact (hp.pow_dvd_iff_le_factorization h).mpr (by unfold k at *;omega)
  have hd : (p:ℤ)^(2*k)∣F+z*D := by
    have h3 := h2.trans (pow_dvd_pow z (by decide : 2≤3))
    exact (dvd_add_left (dvd_mul_of_dvd_right h2 (5*(U:ℤ)))).mp
      ((dvd_add_left (dvd_mul_of_dvd_right h3 (U:ℤ))).mp hs)
  refine ⟨(dvd_add_left (dvd_mul_of_dvd_left hz' D)).mp
    ((pow_dvd_pow _ (by omega : k≤2*k)).trans hd),?_⟩
  change (p:ℤ)^(2*k) ∣ 2*F+(z^2+2*z)*D
  rw [show 2*F+(z^2+2*z)*D=2*(F+z*D)+z^2*D by ring]
  exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left h2 _)

theorem liftCenterEdge108 {x y U V B q : ℕ} (hB : 0<B) (hb : y+1=(x+1)*B)
    (he : 2*V*B+(2*U+V)*(x+1)^2=U+3*V+U*(x+1)^4)
    (hq : rise106 x y 1 q 6) :
    let k := (x+1).factorization q
    q^(2*k)∣U+3*V ∧ U+3*V ≡ (2*U+V)*(x+1)^2 [MOD q^(4*k)] := by
  let k := (x+1).factorization q
  have hv := hq.2.2
  rw [hb,Nat.factorization_mul (by omega) hB.ne',Finsupp.add_apply] at hv
  have hqB : q^(4*k)∣B := (hq.1.pow_dvd_iff_le_factorization hB.ne').mpr (by unfold k;omega)
  have hx : q^k∣x+1 := (hq.1.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mpr le_rfl
  have hx4 : q^(4*k)∣(x+1)^4 := by rw [mul_comm 4,pow_mul];exact pow_dvd_pow_of_dvd hx _
  have hc : U+3*V ≡ (2*U+V)*(x+1)^2 [MOD q^(4*k)] := by
    rw [add_comm (2*V*B)] at he
    exact Nat.ModEq.add_right_cancel ((dvd_mul_of_dvd_right hx4 U).modEq_zero_nat.trans
      (dvd_mul_of_dvd_right hqB (2*V)).zero_modEq_nat) (he ▸ Nat.ModEq.refl _)
  refine ⟨(hc.dvd_iff (pow_dvd_pow q (show 2*k≤4*k by omega))).mpr ?_,hc⟩
  rw [mul_comm 2 k,pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx _) _

end Stage108
