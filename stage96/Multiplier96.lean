import Abc95
import Gap95
import Mathlib.Data.Nat.Log

/-! The upper block alone fixes the radical R. Write the gap as m R.
    This file does not require the reverse inclusion of prime supports. -/

namespace Stage96
open Stage95
set_option maxHeartbeats 1200000

def edge96 (x : ℕ) := Nat.gcd x 2

def residual96 (x y : ℕ) := block95 x / (edge96 x * upperRad95 y)

private theorem paired {a c d : ℕ} (ha : 0 < a) (hd : Nat.gcd a c ∣ d) :
    Nat.gcd (a*c) (Nat.gcd a c * d) = Nat.gcd a d * Nat.gcd c d := by
  let e := Nat.gcd a c
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ ha
  have huv := Nat.coprime_div_gcd_div_gcd he
  let u := a/e
  let v := c/e
  have hu : e*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : e*v=c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  change Nat.gcd (a*c) (e*d) = _
  obtain ⟨w,hw⟩ := hd
  change d=e*w at hw
  change u.Coprime v at huv
  rw [←hu,←hv,hw,mul_mul_mul_comm e u e v,←mul_assoc e e w,
    Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left,
    Nat.gcd_comm (u*v),huv.gcd_mul,Nat.gcd_comm w u,Nat.gcd_comm w v]
  ring

/-- The factor 2 is needed precisely for two even endpoints. -/
theorem massBlock96 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hd : 2 ∣ y-x) :
    mass95 x y = Nat.gcd (block95 x) (edge96 x * (y-x)) := by
  have ha : x.Coprime (x+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  have hc : (x+2).Coprime (x+1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))).symm
  have he : (edge96 x).Coprime (x+1) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (dvd_refl _) ha
  have hg : Nat.gcd x (x+2) = edge96 x := Nat.gcd_self_add_right _ _
  have hp := paired (a:=x) (c:=x+2) (d:=y-x) hx
    (by rw [hg]; exact (Nat.gcd_dvd_right _ _).trans hd)
  rw [hg] at hp
  have h (i : ℕ) : Nat.gcd (x+i) (y+i) = Nat.gcd (x+i) (y-x) := by
    rw [show y+i=x+i+(y-x) by omega,Nat.gcd_self_add_right]
  unfold mass95 block95
  rw [show x*(x+1)*(x+2)=x*(x+2)*(x+1) by ring,
    Nat.gcd_comm _ (edge96 x * _), (ha.mul_left hc).gcd_mul,
    he.gcd_mul_left_cancel,Nat.gcd_comm _ (x*(x+2)),hp,Nat.gcd_comm (y-x) (x+1),
    h 1,h 2,show Nat.gcd x y = Nat.gcd x (y-x) from h 0]
  ring

private theorem radLift {p y : ℕ} (hy : 0 < y) (hp : p.Prime)
    (hd : p ∣ block95 y) : p ∣ upperRad95 y := by
  have hh : p ∈ (block95 y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,by unfold block95; positivity⟩
  exact Finset.dvd_prod_of_mem id hh

private theorem evenRad {y : ℕ} (hy : 0 < y) : 2 ∣ upperRad95 y := by
  apply radLift hy Nat.prime_two
  unfold block95
  rcases (by omega : 2 ∣ y ∨ 2 ∣ y+1) with h|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

private theorem changeBlock {x y p : ℕ} (hxy : x < y) (hd : p ∣ y-x) :
    p ∣ block95 x ↔ p ∣ block95 y := by
  have hm := (Nat.modEq_iff_dvd' hxy.le).mpr hd
  have h : block95 x ≡ block95 y [MOD p] := (hm.mul (hm.add_right 1)).mul (hm.add_right 2)
  rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
  exact ⟨h.symm.trans,h.trans⟩

private theorem lowerRad {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hr : upperRad95 y ∣ y-x) :
    edge96 x * upperRad95 y ∣ block95 x := by
  have he : edge96 x ∣ x := Nat.gcd_dvd_left _ _
  have he' : edge96 x ∣ x+2 := dvd_add he (Nat.gcd_dvd_right _ _)
  have hh : edge96 x * edge96 x ∣ block95 x :=
    mul_dvd_mul (dvd_mul_of_dvd_left he _) he'
  have ht : edge96 x ∣ block95 x := (dvd_mul_right _ _).trans hh
  have hp : 0 < edge96 x := Nat.gcd_pos_of_pos_left _ hx
  obtain ⟨t,ht⟩ := ht
  rw [ht] at hh ⊢
  have hz : 0 < t := Nat.pos_of_mul_pos_left (by rw [←ht]; unfold block95; positivity)
  have hd := Nat.dvd_of_mul_dvd_mul_left hp hh
  apply mul_dvd_mul (dvd_refl _)
  refine dvd_trans (Finset.prod_dvd_prod_of_subset (block95 y).primeFactors t.primeFactors id ?_)
    (Nat.prod_primeFactors_dvd t)
  intro p h
  have hpr := Nat.prime_of_mem_primeFactors h
  have hu := Nat.dvd_of_mem_primeFactors h
  have hl := (changeBlock hxy ((radLift (hx.trans hxy) hpr hu).trans hr)).mpr hu
  rw [ht] at hl
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hz.ne'⟩
  exact (hpr.dvd_mul.mp hl).elim (fun h => h.trans hd) id

/-- R divides the lower block even after the duplicate endpoint factor is removed. -/
theorem residualEq96 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hr : upperRad95 y ∣ y-x) :
    edge96 x * upperRad95 y * residual96 x y = block95 x :=
  Nat.mul_div_cancel' (lowerRad hx hxy hr)

/-- Exact multiplier identity for the denominator product, assuming only R ∣ Δ. -/
theorem multiplier96 {x y m : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = m * upperRad95 y) :
    tail95 x y 1 * Nat.gcd (residual96 x y) m = residual96 x y := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have hp : 0 < edge96 x := Nat.gcd_pos_of_pos_left _ hx
  have hu : 0 < upperRad95 y := Nat.pos_of_dvd_of_pos hr (by omega)
  have he := residualEq96 hx hxy hr
  have ht := splitGap95 x y
  rw [massBlock96 hx hxy ((evenRad (hx.trans hxy)).trans hr),←he,hm,
    show edge96 x * (m * upperRad95 y) = edge96 x * upperRad95 y * m by ring,
    Nat.gcd_mul_left] at ht
  apply Nat.mul_left_cancel (Nat.mul_pos hp hu)
  exact (mul_left_comm _ _ _).trans ht

/-- Q/R. -/
def upperQuot96 (y : ℕ) := block95 y / upperRad95 y

/-- Sieve computed from the upper triple and the multiplier, without factoring x. -/
def screen96 (y m : ℕ) :=
  Nat.gcd (y+1) (upperQuot96 y+m) *
  Nat.gcd (y*(y+2)) (upperQuot96 y-2*m)

private def slope (x y : ℕ) := x^2+x*y+y^2+3*x+3*y

private theorem expand96 {x y m : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = m * upperRad95 y) :
    upperQuot96 y = edge96 x * residual96 x y + m * slope x y + 2*m := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have he := residualEq96 hx hxy hr
  have hu : 0 < upperRad95 y := Nat.pos_of_dvd_of_pos hr (by omega)
  have hc : upperRad95 y * upperQuot96 y = block95 y :=
    Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd _)
  have hs : block95 y + x*(slope x y+2) = block95 x + y*(slope x y+2) := by
    unfold block95 slope
    ring
  have hy : y = x + m * upperRad95 y := by omega
  apply Nat.mul_left_cancel hu
  rw [hc]
  apply Nat.add_right_cancel (m:=x*(slope x y+2))
  rw [hs,←he]
  conv_lhs => arg 2; arg 1; rw [hy]
  ring

private theorem slopeMod {x y p : ℕ} (hxy : x < y) (hd : p ∣ y-x) :
    slope x y ≡ 3*(y*(y+2)) [MOD p] := by
  have hm := (Nat.modEq_iff_dvd' hxy.le).mpr hd
  have he : slope y y = 3*(y*(y+2)) := by unfold slope; ring
  rw [←he]
  unfold slope
  exact ((((hm.pow 2).add (hm.mul_right y)).add_right (y^2)).add
    (hm.mul_left 3)).add_right (3*y)

/-- For each prime dividing A, the two gcds test whether it divides the gap.
    The central residue is −m and the endpoint residue is 2m. -/
theorem screenPrime96 {x y m p : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = m * upperRad95 y) (hp : p.Prime) (ha : p ∣ residual96 x y) :
    p ∣ y-x ↔ p ∣ screen96 y m := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have hu : p ∣ block95 x := by rw [←residualEq96 hx hxy hr]; exact dvd_mul_of_dvd_right ha _
  have he := expand96 hx hxy hm
  have hf : p ∣ edge96 x * residual96 x y := dvd_mul_of_dvd_right ha _
  have hq : block95 y = (y+1)*(y*(y+2)) := by unfold block95; ring
  unfold screen96
  rw [hp.dvd_mul,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
  constructor
  · intro hd
    have hh := (changeBlock hxy hd).mp hu
    rw [hq] at hh
    have hv := slopeMod hxy hd
    rcases hp.dvd_mul.mp hh with hc|hc
    · left
      refine ⟨hc,?_⟩
      have hh' : p ∣ slope x y + 3 := by
        apply ((hv.add_right 3).dvd_iff (dvd_refl _)).mpr
        rw [show 3*(y*(y+2))+3=3*(y+1)*(y+1) by ring]
        exact dvd_mul_of_dvd_right hc _
      rw [he,show edge96 x*residual96 x y + m*slope x y + 2*m + m =
        edge96 x*residual96 x y + m*(slope x y+3) by ring]
      exact dvd_add hf (dvd_mul_of_dvd_right hh' _)
    · right
      refine ⟨hc,?_⟩
      rw [he,Nat.add_sub_cancel]
      have hh' := (hv.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right hc 3)
      exact dvd_add hf (dvd_mul_of_dvd_right hh' _)
  · intro h
    apply dvd_trans _ hr
    apply radLift (hx.trans hxy) hp
    rw [hq]
    exact hp.dvd_mul.mpr (h.imp And.left And.left)

/-- A missing prime survives division by gcd(A,m), and conversely. -/
theorem missingPrime96 {x y m p : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = m * upperRad95 y) (hp : p.Prime) :
    (p ∣ tail95 x y 1 ∧ ¬ p ∣ y-x) ↔
    (p ∣ residual96 x y ∧ ¬ p ∣ screen96 y m) := by
  have ht := multiplier96 hx hxy hm
  constructor
  · rintro ⟨hd,hnd⟩
    have ha : p ∣ residual96 x y := ht ▸ dvd_mul_of_dvd_left hd _
    exact ⟨ha,fun h => hnd ((screenPrime96 hx hxy hm hp ha).mpr h)⟩
  · rintro ⟨ha,hna⟩
    have hn : ¬ p ∣ y-x := fun h => hna ((screenPrime96 hx hxy hm hp ha).mp h)
    refine ⟨?_,hn⟩
    have hh : p ∣ tail95 x y 1 * Nat.gcd (residual96 x y) m := by rw [ht]; exact ha
    rcases hp.dvd_mul.mp hh with h|h
    · exact h
    apply False.elim (hn _)
    rw [hm]
    exact dvd_mul_of_dvd_left (h.trans (Nat.gcd_dvd_right _ _)) _

private theorem supportPower {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ c) :
    a ∣ c ^ Nat.log 2 a := by
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rcases Nat.eq_zero_or_pos (a.factorization p) with h|h
  · exact h.le.trans (Nat.zero_le _)
  have hd : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd ha hd))
  have hg := hp.factorization_pos_of_dvd hc.ne' (hs p hp (Nat.dvd_of_factorization_pos h.ne'))
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact hl.trans (Nat.le_mul_of_pos_right _ hg)

/-- The missing-prime criterion needs two gcds and modular powering. -/
theorem missingScreen96 {x y m : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = m * upperRad95 y) :
    (∃ p : ℕ, p.Prime ∧ p ∣ tail95 x y 1 ∧ ¬ p ∣ y-x) ↔
    ¬ residual96 x y ∣ (screen96 y m) ^ Nat.log 2 (residual96 x y) := by
  constructor
  · rintro ⟨p,hp,hd⟩ h
    obtain ⟨ha,hn⟩ := (missingPrime96 hx hxy hm hp).mp hd
    exact hn (hp.dvd_of_dvd_pow (ha.trans h))
  · intro h
    by_contra hn
    have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
    have ha : 0 < residual96 x y := Nat.pos_of_mul_pos_left
      (by rw [residualEq96 hx hxy hr]; unfold block95; positivity)
    have hy := hx.trans hxy
    have hc : 0 < screen96 y m := Nat.mul_pos
      (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by positivity))
    apply h (supportPower ha hc _)
    intro p hp hd
    by_contra hnd
    exact hn ⟨p,hp,(missingPrime96 hx hxy hm hp).mpr ⟨hd,hnd⟩⟩

/-- For odd divisors the two common parts gcd(A,Q/R) and gcd(A,m)
    agree, including multiplicities. At 2 a swap of endpoints can intervene. -/
theorem oddOverlap96 {x y m t : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = m * upperRad95 y) (ht : ¬ 2 ∣ t) :
    t ∣ Nat.gcd (residual96 x y) (upperQuot96 y) ↔
    t ∣ Nat.gcd (residual96 x y) m := by
  have he : upperQuot96 y = edge96 x * residual96 x y + m * (slope x y+2) := by
    rw [expand96 hx hxy hm]
    ring
  rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨ha,hu⟩
    have hc : t.Coprime (slope x y+2) := by
      apply Nat.coprime_of_dvd
      intro p hp hpt hs
      have hh : p ∣ block95 y := hpt.trans (hu.trans
        (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd _)))
      have hd : p ∣ y-x := by
        rw [hm]
        exact dvd_mul_of_dvd_right (radLift (hx.trans hxy) hp hh) _
      have hv := slopeMod hxy hd
      rw [show block95 y = (y+1)*(y*(y+2)) by unfold block95; ring] at hh
      rcases hp.dvd_mul.mp hh with h|h
      · have hh' : p ∣ slope x y+3 := by
          apply ((hv.add_right 3).dvd_iff (dvd_refl _)).mpr
          rw [show 3*(y*(y+2))+3=3*(y+1)*(y+1) by ring]
          exact dvd_mul_of_dvd_right h _
        exact hp.not_dvd_one ((Nat.dvd_add_right hs).mp hh')
      · have hh' := (hv.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right h 3)
        have h2 := (Nat.dvd_add_right hh').mp hs
        have hpe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
        exact ht (hpe ▸ hpt)
    rw [he] at hu
    exact ⟨ha,hc.dvd_of_dvd_mul_right
      ((Nat.dvd_add_right (dvd_mul_of_dvd_right ha _)).mp hu)⟩
  · rintro ⟨ha,h⟩
    rw [he]
    exact ⟨ha,dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_left h _)⟩

/-- At the first step, every odd prime of D is absent from Q/R. -/
theorem firstStep96 {x y p : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = upperRad95 y) (hp : p.Prime) (ho : ¬ 2 ∣ p)
    (hd : p ∣ tail95 x y 1) : ¬ p ∣ upperQuot96 y := by
  have hm' : y-x = 1 * upperRad95 y := by simpa using hm
  have ha : p ∣ residual96 x y := by
    rw [←multiplier96 hx hxy hm']
    exact dvd_mul_of_dvd_left hd _
  intro hu
  have hg := (oddOverlap96 hx hxy hm' ho).mp (Nat.dvd_gcd ha hu)
  exact hp.not_dvd_one (hg.trans (Nat.gcd_dvd_right _ _))

private theorem splitScreen {a b c d : ℕ} (h1 : a.Coprime b)
    (h2 : a.Coprime d) (h3 : b.Coprime c) :
    Nat.gcd (a*b) (c*d) = Nat.gcd a c * Nat.gcd b d := by
  rw [Nat.gcd_comm (a*b),h1.gcd_mul,h2.symm.gcd_mul_right_cancel,
    h3.symm.gcd_mul_left_cancel,Nat.gcd_comm c a,Nat.gcd_comm d b]

private theorem screenParity {y t δ : ℕ} (ht : t ∣ y*(y+2)) :
    Nat.gcd t (2*δ) = Nat.gcd t (edge96 y * δ) := by
  by_cases hy : 2 ∣ y
  · rw [edge96,Nat.gcd_eq_right hy]
  have hc : y.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; omega))
  have hc' : (y+2).Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; omega))
  have hd : t.Coprime 2 := Nat.Coprime.of_dvd ht (dvd_refl _) (hc.mul_left hc')
  rw [edge96,hc.gcd_eq_one,one_mul,hd.symm.gcd_mul_left_cancel_right]

/-- At fixed y, two screens have an exactly controlled intersection.
    In particular, consecutive multipliers cannot share odd primes. -/
theorem screenIntersection96 {y m n : ℕ} (hmn : m ≤ n) (hn : 2*n ≤ upperQuot96 y) :
    Nat.gcd (screen96 y m) (screen96 y n) =
    Nat.gcd (screen96 y m) (edge96 y * (n-m)) := by
  let a := Nat.gcd (y+1) (upperQuot96 y+m)
  let b := Nat.gcd (y*(y+2)) (upperQuot96 y-2*m)
  let c := Nat.gcd (y+1) (upperQuot96 y+n)
  let d := Nat.gcd (y*(y+2)) (upperQuot96 y-2*n)
  have ha : a ∣ y+1 := Nat.gcd_dvd_left _ _
  have hb : b ∣ y*(y+2) := Nat.gcd_dvd_left _ _
  have hc : c ∣ y+1 := Nat.gcd_dvd_left _ _
  have hd : d ∣ y*(y+2) := Nat.gcd_dvd_left _ _
  have hy : (y+1).Coprime y :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)).symm
  have hz : (y+1).Coprime (y*(y+2)) :=
    hy.mul_right (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+1)))
  have hab := Nat.Coprime.of_dvd ha hb hz
  have hae : (edge96 y).Coprime a :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) ha hy.symm
  have he : Nat.gcd a c = Nat.gcd a (n-m) := by
    obtain ⟨k,hk⟩ := (show a ∣ upperQuot96 y+m from Nat.gcd_dvd_right _ _)
    unfold c
    rw [←Nat.gcd_assoc,Nat.gcd_eq_left ha,show upperQuot96 y+n=(n-m)+a*k by omega,
      Nat.gcd_add_mul_left_right]
  have hf : Nat.gcd b d = Nat.gcd b (2*(n-m)) := by
    unfold d
    rw [←Nat.gcd_assoc,Nat.gcd_eq_left hb]
    have hv : b ∣ upperQuot96 y-2*n+2*(n-m) := by
      rw [show upperQuot96 y-2*n+2*(n-m) = upperQuot96 y-2*m by omega]
      exact Nat.gcd_dvd_right _ _
    apply Nat.dvd_antisymm
    · have h := Nat.gcd_dvd_left b (upperQuot96 y-2*n)
      exact Nat.dvd_gcd h ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (h.trans hv))
    · have h := Nat.gcd_dvd_left b (2*(n-m))
      exact Nat.dvd_gcd h ((Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp (h.trans hv))
  change Nat.gcd (a*b) (c*d) = Nat.gcd (a*b) _
  rw [splitScreen hab (Nat.Coprime.of_dvd ha hd hz) (Nat.Coprime.of_dvd hb hc hz.symm),
    he,hf,screenParity hb,Nat.gcd_comm (a*b),hab.gcd_mul,
    hae.gcd_mul_left_cancel,Nat.gcd_comm a,Nat.gcd_comm b]

end Stage96
