import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Restrictions on prime divisors of the half-period.
    If h divides p−1, reducing the cubic equation at a prime divisor
    of h removes p. For primes congruent to 2 modulo 3, the cube map
    has trivial kernel. For primes congruent to 1, use the cubic character. -/
namespace Stage83
set_option maxHeartbeats 800000
variable {p a d h ℓ : ℕ}

theorem halfReduction83
    (hh : h%3=2) (ho : Odd h) (hd : h ∣ p-1)
    (he : 3^(2*h)*(1+2^a*p^6)^3=8*p^d+1)
    (hl : ℓ.Prime) (hlh : ℓ ∣ h) :
    5 ≤ ℓ ∧ (9:ZMod ℓ)^h * (1+2^a)^3 = 9 := by
  have hp : 1 ≤ p := by
    by_contra! hsmall
    have hu := Nat.pow_le_pow_left (show p≤1 by omega) d
    rw [one_pow] at hu
    have hlower : 3^4 ≤ 3^(2*h)*(1+2^a*p^6)^3 :=
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 4≤2*h)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have hl5 : 5 ≤ ℓ := by
    have hodd := Nat.odd_iff.mp ho
    have hl2 := hl.two_le
    rcases (show ℓ=2 ∨ ℓ=3 ∨ ℓ=4 ∨ 5≤ℓ by omega) with rfl|rfl|rfl|h5
    · omega
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hl |>.elim
    · exact h5
  have hp1 : (p:ZMod ℓ)=1 := by
    have hz := (ZMod.natCast_eq_zero_iff (p-1) ℓ).mpr (hlh.trans hd)
    rwa [Nat.cast_sub hp,Nat.cast_one,sub_eq_zero] at hz
  have hcast := congrArg (fun n : ℕ => (n:ZMod ℓ)) he
  push_cast at hcast
  rw [hp1,one_pow,one_pow,mul_one,mul_one,pow_mul] at hcast
  exact ⟨hl5,by norm_num at hcast; exact hcast⟩

theorem notFrob83
    (hh : h%3=2) (ho : Odd h) (hd : h ∣ p-1)
    (he : 3^(2*h)*(1+2^a*p^6)^3=8*p^d+1)
    (hl : ℓ.Prime) (hlh : ℓ ∣ h) (hr : ℓ%3=2) :
    (9:ZMod ℓ)^h ≠ 9 := by
  letI : Fact ℓ.Prime := ⟨hl⟩
  obtain ⟨hl5,hred⟩ := halfReduction83 hh ho hd he hl hlh
  have h2 : (2:ZMod ℓ)≠0 := by
    exact_mod_cast (show (↑(2:ℕ):ZMod ℓ) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod ℓ)≠0 := by
    exact_mod_cast (show (↑(3:ℕ):ZMod ℓ) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h9 : (9:ZMod ℓ)≠0 := by
    rw [show (9:ZMod ℓ)=3^2 by norm_num]
    exact pow_ne_zero _ h3
  intro hf
  let x := (1:ZMod ℓ)+2^a
  have hx : x^3=1 := by
    apply mul_left_cancel₀ h9
    rw [mul_one]
    rw [hf] at hred
    exact hred
  have hx0 : x≠0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hx
    exact zero_ne_one hx
  have hxl := ZMod.pow_card_sub_one_eq_one hx0
  rw [show ℓ-1=3*(ℓ/3)+1 by omega,pow_succ,pow_mul,hx,one_pow,one_mul] at hxl
  exact pow_ne_zero a h2 (add_left_cancel (show (1:ZMod ℓ)+2^a=1+0 by simpa [x] using hxl))

/-- A prime congruent to 2 modulo 3 dividing the half-period
    cannot have its order of nine dividing h−1. -/
theorem orderObstruction83
    (hh : h%3=2) (ho : Odd h) (hd : h ∣ p-1)
    (he : 3^(2*h)*(1+2^a*p^6)^3=8*p^d+1)
    (hl : ℓ.Prime) (hlh : ℓ ∣ h) (hr : ℓ%3=2) :
    ¬ orderOf (9:ZMod ℓ) ∣ h-1 := by
  intro hj
  apply notFrob83 hh ho hd he hl hlh hr
  have hv := orderOf_dvd_iff_pow_eq_one.mp hj
  nth_rw 1 [← Nat.sub_add_cancel (by omega : 1≤h)]
  rw [pow_succ,hv,one_mul]

/-- Iterated Frobenius excludes every prime power as the half-period. -/
theorem notPrimePower83
    (hh : h%3=2) (ho : Odd h) (hd : h ∣ p-1)
    (he : 3^(2*h)*(1+2^a*p^6)^3=8*p^d+1)
    (hl : ℓ.Prime) (n : ℕ) : h ≠ ℓ^n := by
  intro hn
  have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero] at hn; omega
  have hlh : ℓ ∣ h := hn.symm ▸ dvd_pow_self ℓ hn0
  have hr : ℓ%3=2 := by
    rcases (show ℓ%3=0 ∨ ℓ%3=1 ∨ ℓ%3=2 by omega) with h0|h1|h2
    · have h3 := (Nat.dvd_iff_mod_eq_zero.mpr h0).trans hlh
      omega
    · rw [hn,Nat.pow_mod,h1,one_pow] at hh
      omega
    · exact h2
  letI : Fact ℓ.Prime := ⟨hl⟩
  apply notFrob83 hh ho hd he hl hlh hr
  rw [hn,ZMod.pow_card_pow]

/-- A prime congruent to 1 modulo 3 dividing the half-period
    must pass the cubic character test for three. -/
theorem cubicCharacter83
    (hh : h%3=2) (ho : Odd h) (hd : h ∣ p-1)
    (he : 3^(2*h)*(1+2^a*p^6)^3=8*p^d+1)
    (hl : ℓ.Prime) (hlh : ℓ ∣ h) (hr : ℓ%3=1) :
    (3:ZMod ℓ)^((ℓ-1)/3)=1 := by
  letI : Fact ℓ.Prime := ⟨hl⟩
  obtain ⟨hl5,hred⟩ := halfReduction83 hh ho hd he hl hlh
  have h3 : (3:ZMod ℓ)≠0 := by
    exact_mod_cast (show (↑(3:ℕ):ZMod ℓ) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h9 : (9:ZMod ℓ)≠0 := by
    rw [show (9:ZMod ℓ)=3^2 by norm_num]
    exact pow_ne_zero _ h3
  have hx : (1:ZMod ℓ)+2^a ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide),mul_zero] at hred
    exact h9 hred.symm
  let s := (ℓ-1)/3
  let y := (3:ZMod ℓ)^s
  have hs : 3*s=ℓ-1 := by unfold s; omega
  have hy : y^3=1 := by
    unfold y
    rw [←pow_mul,mul_comm,hs,ZMod.pow_card_sub_one_eq_one h3]
  have hconn := congrArg (fun z : ZMod ℓ => z^s) hred
  dsimp only at hconn
  rw [mul_pow,←pow_mul _ 3,hs,ZMod.pow_card_sub_one_eq_one hx,mul_one,
    show (9:ZMod ℓ)=3^2 by norm_num,←pow_mul,←pow_mul,←pow_mul,
    ←mul_assoc 2 h s,mul_comm (2*h) s,pow_mul,mul_comm 2 s,pow_mul (3:ZMod ℓ) s 2] at hconn
  change y^(2*h)=y^2 at hconn
  rw [show 2*h=3*((2*h)/3)+1 by omega,pow_succ,pow_mul,hy,one_pow,one_mul,pow_two] at hconn
  exact mul_left_cancel₀ (show y≠0 from pow_ne_zero s h3)
    (show y*y=y*1 by rw [mul_one]; exact hconn.symm)

end Stage83

#print axioms Stage83.orderObstruction83
#print axioms Stage83.notPrimePower83
#print axioms Stage83.cubicCharacter83
