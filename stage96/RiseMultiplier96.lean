import Multiplier96

/-! The two endpoint numerators have the same first-order obstruction.
    The central numerator has a second-order obstruction. -/
namespace Stage96
open Stage95
set_option maxHeartbeats 1300000

def risePart96 (x y i j : ℕ) :=
  Nat.gcd (part95 (y+i) (x+i) 1) ((y-x)^j)

def scale96 (x y : ℕ) := edge96 x * tail95 x y 1

def reducedStep96 (x y m : ℕ) := m / Nat.gcd (residual96 x y) m

/-- Cancel the entire common part with m in the ratio Δ/P. -/
theorem scaleEq96 {x y m : ℕ} (hx : 0 < x) (hxy : x < y)
    (hm : y-x = m * upperRad95 y) :
    scale96 x y * (y-x) = reducedStep96 x y m * block95 x := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have ht := multiplier96 hx hxy hm
  have hu : reducedStep96 x y m * Nat.gcd (residual96 x y) m = m :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  unfold scale96
  rw [←residualEq96 hx hxy hr,hm]
  calc
    _ = edge96 x * tail95 x y 1 * ((reducedStep96 x y m *
            Nat.gcd (residual96 x y) m) * upperRad95 y) := by rw [hu]
    _ = reducedStep96 x y m * (edge96 x * upperRad95 y *
            (tail95 x y 1 * Nat.gcd (residual96 x y) m)) := by ring
    _ = _ := by rw [ht]

private theorem riseDvd (a b : ℕ) : part95 b a 1 ∣ b := by
  unfold part95
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private theorem riseCoeffs {a b s z : ℕ} (ha : 0<a)
    (h : s*b=a*z) : part95 b a 1 ∣ z := by
  let g := Nat.gcd b a
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ ha
  have ht : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hu : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have he : (b/g)*s=(a/g)*z := by
    apply Nat.mul_left_cancel hg
    rw [←mul_assoc,ht,←mul_assoc,hu,mul_comm b s,h]
  unfold part95
  rw [pow_one]
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    (by rw [←he]; exact dvd_mul_right _ _)

private theorem riseLower {x y : ℕ} (hxy : x<y) (i : ℕ) :
    risePart96 x y i 1 ∣ x+i := by
  have hh : risePart96 x y i 1 ∣ y+i :=
    (Nat.gcd_dvd_left _ _).trans (riseDvd _ _)
  have hd : risePart96 x y i 1 ∣ y-x := by
    unfold risePart96
    rw [pow_one]
    exact Nat.gcd_dvd_right _ _
  rw [show x+i = y+i-(y-x) by omega]
  exact Nat.dvd_sub hh hd

private theorem edgeCoprime {x y : ℕ} (hxy : x<y) :
    (risePart96 x y 0 1).Coprime (risePart96 x y 2 1) := by
  have h4 (i : ℕ) (h : 2 ∣ risePart96 x y i 1) : 4 ∣ y+i := by
    have hu := h.trans (riseLower hxy i)
    have hv : 2 ∣ part95 (y+i) (x+i) 1 := h.trans (Nat.gcd_dvd_left _ _)
    have hg := Nat.dvd_gcd (hv.trans (riseDvd _ _)) hu
    have hh := mul_dvd_mul hv hg
    unfold part95 at hh
    rw [pow_one,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hh
    exact hh
  apply Nat.coprime_of_dvd
  intro p hp h0 h2
  have ha : p ∣ x := h0.trans (riseLower hxy 0)
  have hb : p ∣ x+2 := h2.trans (riseLower hxy 2)
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_right ha).mp hb)
  subst p
  have := h4 0 h0
  have := h4 2 h2
  omega

/-- An arbitrary presentation Δ/P = t/s suffices.
    Endpoint factors can be multiplied without losing a factor of two. -/
theorem riseCongruences96 {x y s t : ℕ} (hx : 0<x) (hxy : x<y)
    (he : s*(y-x) = t*block95 x) :
    risePart96 x y 0 1 * risePart96 x y 2 1 ∣ s + 2*t ∧
    s ≡ t [MOD risePart96 x y 1 2] := by
  have h : s*y = s*x + t*(x*(x+1)*(x+2)) := by
    rw [←show block95 x=x*(x+1)*(x+2) by rfl,←he,←mul_add]
    congr 1
    omega
  have h0 : part95 y x 1 ∣ s+t*((x+1)*(x+2)) :=
    riseCoeffs hx (by rw [h]; ring)
  have h1 : part95 (y+1) (x+1) 1 ∣ s+t*(x*(x+2)) :=
    riseCoeffs (by omega) (by rw [mul_add,h]; ring)
  have h2 : part95 (y+2) (x+2) 1 ∣ s+t*(x*(x+1)) :=
    riseCoeffs (by omega) (by rw [mul_add,h]; ring)
  constructor
  · apply (edgeCoprime hxy).mul_dvd_of_dvd_of_dvd
    · have ha : risePart96 x y 0 1 ∣ x := riseLower hxy 0
      have hh : risePart96 x y 0 1 ∣ s+t*((x+1)*(x+2)) :=
        (Nat.gcd_dvd_left _ _).trans h0
      rw [show s+t*((x+1)*(x+2)) = s+2*t+x*(t*(x+3)) by ring] at hh
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left ha _)).mp hh
    · have ha := riseLower hxy 2
      have hh : risePart96 x y 2 1 ∣ s+t*(x*(x+1)) :=
        (Nat.gcd_dvd_left _ _).trans h2
      have hp := dvd_add hh (dvd_mul_of_dvd_left ha t)
      rw [show s+t*(x*(x+1))+(x+2)*t = s+2*t+(x+2)*(x*t) by ring] at hp
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left ha _)).mp hp
  · let k := risePart96 x y 1 2
    have ha : k ∣ s+t*(x*(x+2)) := (Nat.gcd_dvd_left _ _).trans h1
    have hb : k ∣ y+1 := (Nat.gcd_dvd_left _ _).trans (riseDvd _ _)
    have hc : k ∣ (y-x)^2 := Nat.gcd_dvd_right _ _
    have hd : k ∣ (x+1)^2 := by
      have hz := dvd_add hc (dvd_mul_of_dvd_left hb (2*(x+1)))
      have eq : (y-x)^2+(y+1)*(2*(x+1))=(x+1)^2+(y+1)*(y+1) := by
        have hxy' : y=x+(y-x) := by omega
        conv_lhs => arg 2; arg 1; arg 1; rw [hxy']
        conv_rhs => rw [hxy']
        ring
      rw [eq] at hz
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hb _)).mp hz
    have ha' := (Nat.modEq_zero_iff_dvd.mpr ha).add_right t
    have hd' := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd t)).add_left s
    rw [show s+t*(x*(x+2))+t=s+t*(x+1)^2 by ring,zero_add] at ha'
    rw [add_zero] at hd'
    exact hd'.symm.trans ha'

/-- Every reduced numerator contains a prime visible in the gap.
    A full match is unnecessary for this assertion. -/
theorem risePrime96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x) {i j : ℕ} (hi : i≤2) (hj : 0<j) :
    ∃ p : ℕ, p.Prime ∧ p ∣ risePart96 x y i j ∧ p ∣ x+i := by
  have hn : part95 (y+i) (x+i) 1 ≠ 1 := by
    intro he
    have hu : part95 (y+i) (x+i) 1 * Nat.gcd (y+i) (x+i) = y+i := by
      unfold part95
      rw [pow_one,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    rw [he,one_mul] at hu
    have ht := Nat.gcd_le_right (y+i) (by omega : 0<x+i)
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have hy : p ∣ y+i := hd.trans (riseDvd _ _)
  have ht : p ∣ block95 y := by
    unfold block95
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _
    exact dvd_mul_of_dvd_right hy _
  have hu : p ∈ (block95 y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,ht,by have := hx.trans hxy; unfold block95; positivity⟩
  have hg : p ∣ y-x := (show p ∣ upperRad95 y from Finset.dvd_prod_of_mem id hu).trans hr
  refine ⟨p,hp,Nat.dvd_gcd hd (hg.trans (dvd_pow_self _ hj.ne')),?_⟩
  rw [show x+i=y+i-(y-x) by omega]
  exact Nat.dvd_sub hy hg

/-- Two distinct primes are forced into s+2t by the endpoints. -/
theorem endpointPrimes96 {x y s t : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x) (he : s*(y-x)=t*block95 x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p ∣ x ∧ q ∣ x+2 ∧ p*q ∣ s+2*t := by
  obtain ⟨p,hp,hd,h0⟩ := risePrime96 hx hxy hr (i:=0) (j:=1) (by decide) (by decide)
  obtain ⟨q,hq,hf,h2⟩ := risePrime96 hx hxy hr (i:=2) (j:=1) (by decide) (by decide)
  refine ⟨p,q,hp,hq,?_,h0,h2,(mul_dvd_mul hd hf).trans (riseCongruences96 hx hxy he).1⟩
  rintro rfl
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (edgeCoprime hxy) hd hf)

private theorem edgeBound {x y s t : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x) (hs : 0<s) (he : s*(y-x)=t*block95 x) :
    (if 2 ∣ x then 6 else 15) ≤ s+2*t := by
  obtain ⟨p,q,hp,hq,hne,h0,h2,hd⟩ := endpointPrimes96 hx hxy hr he
  apply le_trans _ (Nat.le_of_dvd (by omega : 0<s+2*t) hd)
  have hpl := hp.two_le
  have hql := hq.two_le
  split
  · rcases lt_or_gt_of_ne hne with h|h
    · exact Nat.mul_le_mul hpl (by omega : 3≤q)
    exact Nat.mul_le_mul (by omega : 3≤p) hql
  · rename_i ho
    have hpo : ¬2 ∣ p := fun h => ho (h.trans h0)
    have hqo : ¬2 ∣ q := by
      intro h
      have hh := h.trans h2
      omega
    rcases lt_or_gt_of_ne hne with h|h
    · exact Nat.mul_le_mul (by omega : 3≤p) (by omega : 5≤q)
    exact Nat.mul_le_mul (by omega : 5≤p) (by omega : 3≤q)

/-- The normalized pair s,t avoids both the diagonal and a strip around it.
    The lower bounds are parity-sensitive and independent of height. -/
theorem stepAvoid96 {x y s t : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x) (hs : 0<s) (he : s*(y-x)=t*block95 x) :
    (if 2 ∣ x then 6 else 15) ≤ s+2*t ∧
    (s + (if 2 ∣ x then 3 else 2) ≤ t ∨ t + (if 2 ∣ x then 3 else 2) ≤ s) := by
  refine ⟨edgeBound hx hxy hr hs he,?_⟩
  have hne : s≠t := by
    rintro rfl
    have h := Nat.mul_left_cancel hs he
    have h' := edgeBound hx hxy hr (t:=1) (by decide : 0<1) (by rw [h])
    split at h' <;> omega
  obtain ⟨p,hp,hd,h1⟩ := risePrime96 hx hxy hr (i:=1) (j:=2) (by decide) (by decide)
  have hl : (if 2 ∣ x then 3 else 2) ≤ p := by
    have h2 := hp.two_le
    split
    · have hno : p≠2 := by rintro rfl; omega
      omega
    exact h2
  have hc := (riseCongruences96 hx hxy he).2
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := Nat.le_of_dvd (by omega : 0<t-s) (hd.trans ((Nat.modEq_iff_dvd' h.le).mp hc))
    left
    omega
  · have hh := Nat.le_of_dvd (by omega : 0<s-t)
      (hd.trans ((Nat.modEq_iff_dvd' h.le).mp hc.symm))
    right
    omega

/-- When m=1, D=A. An odd lower endpoint then requires D≥13. -/
theorem firstLower96 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=upperRad95 y) :
    (if 2 ∣ x then 2 else 13) ≤ tail95 x y 1 := by
  have h := scaleEq96 hx hxy (m:=1) (by simpa using hm)
  have hs : 0 < scale96 x y := Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ hx) (tailPos95 hx _ _)
  have hh := edgeBound hx hxy (dvd_of_eq hm.symm) hs h
  simp only [scale96,reducedStep96,Nat.gcd_one_right,Nat.div_one,edge96] at hh
  split
  · rename_i h2
    rw [if_pos h2,Nat.gcd_eq_right h2] at hh
    omega
  · rename_i h2
    have hc : x.Coprime 2 := Nat.coprime_two_right.mpr
      (Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact h2))
    rw [if_neg h2,hc.gcd_eq_one] at hh
    omega

/-- For an odd upper endpoint, m≤6 is enough to rule out an empty screen. -/
theorem missingSmall96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hy : ¬2 ∣ y) (hsmall : m≤6)
    (hempty : screen96 y m = 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ tail95 x y 1 ∧ ¬ p ∣ y-x := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have hev : 2 ∣ y+1 := by omega
  have he : 2 ∣ block95 y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hev _) _
  have hu : 2 ∈ (block95 y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,by have := hx.trans hxy; unfold block95; positivity⟩
  have hd : 2 ∣ y-x := (show 2 ∣ upperRad95 y from Finset.dvd_prod_of_mem id hu).trans hr
  have ho : ¬2 ∣ x := by omega
  have hc : x.Coprime 2 := Nat.coprime_two_right.mpr
    (Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact ho))
  have hs : 0 < scale96 x y := Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ hx) (tailPos95 hx _ _)
  have hh := edgeBound hx hxy hr hs (scaleEq96 hx hxy hm)
  rw [if_neg ho,scale96,edge96,hc.gcd_eq_one,one_mul] at hh
  have ht : reducedStep96 x y m ≤ m := Nat.div_le_self _ _
  have hn : tail95 x y 1 ≠ 1 := by omega
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hn
  have ha : p ∣ residual96 x y := by
    rw [←multiplier96 hx hxy hm]
    exact dvd_mul_of_dvd_left hp' _
  exact ⟨p,hp,(missingPrime96 hx hxy hm hp).mpr ⟨ha,by rw [hempty]; exact hp.not_dvd_one⟩⟩

/-- If every upper prime occurs at least twice in Q, an odd upper endpoint
    and a multiplier coprime to R leave an empty screen. -/
theorem screenPowerful96 {y m : ℕ} (hy : 0<y) (ho : ¬2 ∣ y)
    (hu : upperRad95 y ∣ upperQuot96 y) (hc : m.Coprime (upperRad95 y))
    (hm : 2*m ≤ upperQuot96 y) :
    screen96 y m = 1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  unfold screen96 at hd
  rw [hp.dvd_mul,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff] at hd
  have ht : p ∣ block95 y := by
    rw [show block95 y = (y+1)*(y*(y+2)) by unfold block95; ring]
    exact hp.dvd_mul.mpr (hd.imp And.left And.left)
  have hpr : p ∈ (block95 y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,ht,by unfold block95; positivity⟩
  have hr : p ∣ upperRad95 y := Finset.dvd_prod_of_mem id hpr
  have hv := hr.trans hu
  apply hp.ne_one
  apply Nat.eq_one_of_dvd_coprimes hc _ hr
  rcases hd with ⟨_,h⟩|⟨he,h⟩
  · exact (Nat.dvd_add_right hv).mp h
  have hh := (Nat.dvd_sub_iff_right hm hv).mp h
  rcases hp.dvd_mul.mp hh with h2|h2
  · have hh2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    rcases Nat.prime_two.dvd_mul.mp he with h|h <;> omega
  exact h2

/-- A direct missing-prime theorem for a family of upper triples and multipliers.
    This includes the first step of every odd powerful upper block. -/
theorem missingPowerful96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hy : ¬2 ∣ y) (hsmall : m≤6)
    (hu : upperRad95 y ∣ upperQuot96 y) (hc : m.Coprime (upperRad95 y)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ tail95 x y 1 ∧ ¬ p ∣ y-x := by
  apply missingSmall96 hx hxy hm hy hsmall
  apply screenPowerful96 (hx.trans hxy) hy hu hc
  have hr : 0<upperRad95 y := Nat.pos_of_mul_pos_left (by rw [←hm]; omega)
  apply Nat.le_of_mul_le_mul_right _ hr
  have he : upperQuot96 y * upperRad95 y = block95 y :=
    Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _)
  rw [mul_assoc,←hm,he]
  have hl : 2*y ≤ block95 y := by
    unfold block95
    rw [mul_comm 2 y,mul_assoc]
    apply Nat.mul_le_mul_left
    exact le_trans (by omega : 2 ≤ y+2) (Nat.le_mul_of_pos_left _ (by omega))
  omega

/-- For an empty screen and odd x, the exceptional case A=1 requires
    two distinct prime divisors of 2m+1. This gives an unbounded family
    of multipliers for which an empty screen forces a missing prime. -/
theorem missingPrimePower96 {x y m r k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ho : ¬2 ∣ x) (hempty : screen96 y m = 1)
    (hp : r.Prime) (hpow : 2*m+1=r^k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ tail95 x y 1 ∧ ¬ p ∣ y-x := by
  by_contra hn
  have ha : residual96 x y = 1 := by
    have hh := not_not.mp (mt (missingScreen96 hx hxy hm).mpr hn)
    rw [hempty,one_pow] at hh
    exact Nat.eq_one_of_dvd_one hh
  have hc : x.Coprime 2 := Nat.coprime_two_right.mpr
    (Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact ho))
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have he := residualEq96 hx hxy hr
  rw [ha,mul_one,edge96,hc.gcd_eq_one,one_mul] at he
  have hs : 1*(y-x)=m*block95 x := by rw [one_mul,hm,he]
  obtain ⟨p,q,hp',hq,hne,_,_,hd⟩ := endpointPrimes96 hx hxy hr hs
  rw [add_comm,hpow] at hd
  have hpr := hp'.dvd_of_dvd_pow ((dvd_mul_right p q).trans hd)
  have hqr := hq.dvd_of_dvd_pow ((dvd_mul_left q p).trans hd)
  exact hne (((Nat.prime_dvd_prime_iff_eq hp' hp).mp hpr).trans
    ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqr).symm)

end Stage96
