import ScaleDual97
import Block96

/-! Locating the required odd multiplicity change among the two
complementary pairs of linear forms. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

private theorem flip97 (x y : ℕ) : mass95 y x = mass95 x y := by
  unfold mass95
  rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]

theorem oddReduced97 {x y p : ℕ} (hx : 0<x) (hxy : x<y)
    (ho : (block95 x * block95 y).factorization p % 2 = 1) :
    ((tail95 x y 1).factorization p+(tail95 y x 1).factorization p)%2=1 := by
  have hp := tailPos95 hx y 1
  have hq := tailPos95 (hx.trans hxy) x 1
  have hg := Nat.pos_of_dvd_of_pos (massGap95 hxy) (by omega)
  rw [←splitGap95 x y,←splitGap95 y x,flip97 x y,
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul hp.ne' hg.ne',Nat.factorization_mul hq.ne' hg.ne',
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply] at ho
  omega

private theorem separated97 {p e D t : ℕ} (hp : p.Prime) (hl : 11≤p)
    (he : e ∣ 2) (hc : Nat.Coprime D t) :
    (p ∣ D → ¬ p ∣ riseFactors97 (e*D) t) ∧
    (p ∣ D * riseFactors97 (e*D) t → ¬ p ∣ t) ∧
    (p ∣ e*D+2*t → ¬ p ∣ sep97 (e*D) t) := by
  have h2 : ¬ p∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have h3 : ¬ p∣3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega
  have hd : p∣D → ¬p∣t := fun h k => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc h k)
  have he' : p∣e*D ↔ p∣D :=
    ⟨fun h => (hp.dvd_mul.mp h).resolve_left (fun g => h2 (g.trans he)),fun h => dvd_mul_of_dvd_right h _⟩
  have hsep : p ∣ sep97 (e*D) t → (p∣e*D ↔ p∣t) :=
    fun h => (sepDvd97.mp h).dvd_iff (dvd_refl _)
  have ht : p ∣ D * riseFactors97 (e*D) t → ¬ p ∣ t := by
    intro h k
    rcases hp.dvd_mul.mp h with u|u
    · exact hd u k
    rcases hp.dvd_mul.mp u with v|v
    · exact hd (he'.mp ((Nat.dvd_add_left (dvd_mul_of_dvd_right k 2)).mp v)) k
    exact hd (he'.mp ((hsep v).mpr k)) k
  refine ⟨?_,ht,?_⟩
  · intro h k
    rcases hp.dvd_mul.mp k with u|u
    · exact hd h ((hp.dvd_mul.mp ((Nat.dvd_add_right (he'.mpr h)).mp u)).resolve_left h2)
    exact hd h ((hsep u).mp (he'.mpr h))
  · intro h k
    have hu := (sepDvd97.mp k).add_right (2*t)
    have hv := (hu.dvd_iff (dvd_refl _)).mp h
    rw [show t+2*t=3*t by ring] at hv
    exact ht (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _) ((hp.dvd_mul.mp hv).resolve_left h3)

/-- Every active prime above 7 avoids t. Its change has one of two
orientations. In the increasing orientation the endpoint and middle
forms are mutually exclusive. -/
theorem classify97 {x y m p : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y)
    (hp : p.Prime) (hl : 11≤p) (hg : p∣y-x) (h : p∣tail95 x y 1 ∨ p∣tail95 y x 1) :
    let D := tail95 x y 1
    let N := tail95 y x 1
    let s := scale96 x y
    let u := upperScale97 x y
    let t := reducedStep96 x y m
    ¬p∣t ∧
      ((p∣D ∧ ¬p∣N ∧ p∣(u+t)*(u-2*t) ∧ ¬p∣riseFactors97 s t) ∨
       (p∣N ∧ ¬p∣D ∧ p∣riseFactors97 s t ∧ ¬(p∣s+2*t ∧ p∣sep97 s t))) := by
  let D := tail95 x y 1
  let N := tail95 y x 1
  let s := scale96 x y
  let u := upperScale97 x y
  let t := reducedStep96 x y m
  have he : edge96 x ∣ 2 := Nat.gcd_dvd_right _ _
  obtain ⟨hd,ht,hsep⟩ := separated97 hp hl he (reducedCoprime97 hx hxy hm)
  have hr : p∣N → p∣riseFactors97 s t :=
    fun hn => (Nat.dvd_gcd hn hg).trans (riseFactorsDvd97 hx hxy (scaleEq96 hx hxy hm))
  rcases h with ha|ha
  · have hh : p∣(u+t)*(u-2*t)^2 :=
      (Nat.dvd_gcd ha (hg.trans (dvd_pow_self _ (by decide : 2≠0)))).trans
        (dualScales97 hx hxy hm).1
    exact ⟨ht (dvd_mul_of_dvd_left ha _), Or.inl ⟨ha,fun hn => hd ha (hr hn),
      hp.dvd_mul.mpr ((hp.dvd_mul.mp hh).imp_right hp.dvd_of_dvd_pow),hd ha⟩⟩
  exact ⟨ht (dvd_mul_of_dvd_right (hr ha) _),Or.inr ⟨ha,fun v => hd v (hr ha),hr ha,
    fun z => hsep z.1 z.2⟩⟩

/-- An escape, or an odd shared change detected by the two scales. -/
theorem oddScales97 {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    let D := tail95 x y 1
    let N := tail95 y x 1
    let s := scale96 x y
    let u := upperScale97 x y
    let t := reducedStep96 x y m
    Found96 x y ∨
    ∃ p : ℕ, p.Prime ∧ 11≤p ∧ p∣block95 y ∧ ¬p∣t ∧
      ((D.factorization p % 2 = 1 ∧ ¬p∣N ∧ p∣(u+t)*(u-2*t) ∧ ¬p∣riseFactors97 s t) ∨
       (N.factorization p % 2 = 1 ∧ ¬p∣D ∧ p∣riseFactors97 s t ∧ ¬(p∣s+2*t ∧ p∣sep97 s t))) := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  rcases oddBlock96 hx hxy hr with hf|⟨p,hp,hl,hq,ho⟩
  · exact Or.inl hf
  have hy := hx.trans hxy
  have hu : p∈(block95 y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hq,by unfold block95; positivity⟩
  have hg : p∣y-x := (show p∣upperRad95 y from Finset.dvd_prod_of_mem id hu).trans hr
  have hv := oddReduced97 hx hxy ho
  have hh : p∣tail95 x y 1 ∨ p∣tail95 y x 1 := by
    by_cases hd : p∣tail95 x y 1
    · exact Or.inl hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at hv
    exact Or.inr (Nat.dvd_of_factorization_pos (by omega))
  obtain ⟨ht,hh'⟩ := classify97 hx hxy hm hp hl hg hh
  refine Or.inr ⟨p,hp,hl,hq,ht,?_⟩
  rcases hh' with ⟨_,hn,h1⟩|⟨_,hd,h2⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hv
    exact Or.inl ⟨hv,hn,h1⟩
  rw [Nat.factorization_eq_zero_of_not_dvd hd,zero_add] at hv
  exact Or.inr ⟨hv,hd,h2⟩

end Stage97
