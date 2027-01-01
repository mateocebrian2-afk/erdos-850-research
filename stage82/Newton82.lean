import Newton21

/-! Lift the ternary interpolation parameter modulo 3^(2c).
The linear correction shares a common factor k in each row.
Adapted from the archive's Lift21 and the dyadic expansion of Lift20. -/
namespace Stage82
open Cubic850.N21
set_option maxHeartbeats 1500000

private theorem inv (u : ℕ) (hu : ¬ 3 ∣ u) (ho : Odd u) (L : ℕ) :
    ∃ j a : ℕ, u*j = 1 + (2*3^L)*a := by
  let M := 2*3^L
  have hc : u.Coprime M := (Nat.coprime_two_right.mpr ho).mul_right
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hu).symm.pow_right L)
  have hp : 0 < M.totient := Nat.totient_pos.mpr (by unfold M; positivity)
  have hu' : 0 < u := by obtain ⟨k,hk⟩ := ho; omega
  have h := (Nat.ModEq.pow_totient hc).symm
  have hm := (Nat.modEq_iff_dvd' (show 1 ≤ u^M.totient from Nat.one_le_pow _ _ hu')).mp h
  obtain ⟨a,ha⟩ := hm
  refine ⟨u^(M.totient-1),a,?_⟩
  rw [←pow_succ',Nat.sub_add_cancel hp]
  change u^M.totient = 1 + M*a
  have := Nat.one_le_pow M.totient u hu'
  omega

private theorem unit (x : ℤ) (hx : ¬ (3:ℤ) ∣ x) (L : ℕ) :
    x^(2*3^L:ℕ) ≡ 1 [ZMOD (3:ℤ)^L] := by
  have h : ¬ 3 ∣ x.natAbs := fun hd => hx (Int.natAbs_dvd_natAbs.mp hd)
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h).symm.pow_right (L+1)
  have he := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime_pow_succ Nat.prime_three, show 3-1=2 by rfl, mul_comm, pow_mul] at he
  have he' := Int.natCast_modEq_iff.mpr he
  push_cast at he'
  rw [sq_abs] at he'
  rw [pow_mul]
  exact he'.of_dvd (pow_dvd_pow _ (Nat.le_succ L))

theorem lift82 {B : ℤ} {t u c : ℕ} (hb : ¬ (3:ℤ) ∣ B) (hu : ¬ 3 ∣ u) (huodd : Odd u)
    (h : B^u * (-2:ℤ)^t ≡ 1 [ZMOD (3:ℤ)^c]) :
    ∃ T r : ℤ, T ≡ 1 [ZMOD 3] ∧ T^u ≡ -2 [ZMOD (3:ℤ)^(2*c)] ∧
      B*T^t = 1+3^c*r := by
  obtain ⟨j,a,ha⟩ := inv u hu huodd (2*c)
  have he (x : ℤ) (hx : ¬ (3:ℤ) ∣ x) : (x^u)^j ≡ x [ZMOD (3:ℤ)^(2*c)] := by
    rw [←pow_mul,ha,pow_add,pow_one,pow_mul x]
    simpa only [one_pow,mul_one] using ((unit x hx (2*c)).pow a).mul_left x
  have hh := h.pow j
  rw [mul_pow,one_pow,←pow_mul ((-2:ℤ)),mul_comm t j,pow_mul] at hh
  have hh' := (he B hb).of_dvd (pow_dvd_pow (3:ℤ) (show c ≤ 2*c by omega))
  obtain ⟨r,hr⟩ := (((hh'.symm.mul_right _).trans hh).symm).dvd
  refine ⟨(-2)^j,r,?_,?_,by linear_combination hr⟩
  · simpa only [one_pow] using (show (-2:ℤ) ≡ 1 [ZMOD 3] by decide).pow j
  · rw [←pow_mul,mul_comm j u,pow_mul (-2:ℤ)]
    exact he (-2) (by norm_num)

private theorem truncate (r : ℤ) (c n : ℕ) : (1+(3:ℤ)^c*r)^n ≡
    1+n*3^c*r [ZMOD (3:ℤ)^(2*c)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply (ih.mul_right _).trans
    apply Int.modEq_iff_dvd.mpr
    rw [two_mul,pow_add]
    exact ⟨-(n:ℤ)*r^2,by push_cast;ring⟩
theorem entry82 {B T r : ℤ} {t u c : ℕ}
    (hu : T^u ≡ -2 [ZMOD (3:ℤ)^(2*c)]) (hr : B*T^t=1+3^c*r)
    (l m f k Z : ℕ) (hk : k ≤ Z) :
    ∃ y : ℤ, (3:ℤ)^f * (((t*l+u*m).choose f:ℤ) * B^(l*(Z-k)) * (-2:ℤ)^(m*k)) =
    v T (t*l+u*m) k f * B^(l*Z)*(1-l*k*3^c*r)+(3:ℤ)^(2*c)*y := by
  let A := (3:ℤ)^f * (((t*l+u*m).choose f:ℤ) * B^(l*(Z-k)))
  have he : v T (t*l+u*m) k f * B^(l*Z) =
      A * (T^u)^(m*k) * (B*T^t)^(l*k) := by
    unfold A v
    rw [mul_pow,←pow_mul T,←pow_mul T,←pow_mul T,
        show k*(t*l+u*m) = u*(m*k)+t*(l*k) by ring,pow_add T,
        show l*Z=l*(Z-k)+l*k by rw [←mul_add,Nat.sub_add_cancel hk],pow_add B]
    ring
  have hh : (1+((l*k:ℕ):ℤ)*3^c*r)*(1-l*k*3^c*r) ≡ 1 [ZMOD (3:ℤ)^(2*c)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [two_mul,pow_add]
    exact ⟨(l*k*r)^2,by push_cast;ring⟩
  have hn := ((hu.pow (m*k)).mul_left A).mul
    (((truncate r c (l*k)).mul_right _).trans hh)
  rw [he,hr,mul_assoc (A*_)]
  rw [mul_one] at hn
  obtain ⟨y,hy⟩ := hn.dvd
  refine ⟨y,?_⟩
  rw [←hy]
  unfold A
  ring

end Stage82

#print axioms Stage82.lift82
#print axioms Stage82.entry82
