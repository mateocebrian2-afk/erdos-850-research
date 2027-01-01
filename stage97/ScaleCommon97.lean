import ScaleOdd97
import Residue96

/-! The reduced multiplier is the full common divisor of the three
reduced differences, including the prime two. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

def localStep97 (x y i : ℕ) := part95 (y+i) (x+i) 1 - part95 (x+i) (y+i) 1

private theorem slot {x y : ℕ} (hx : 0<x) (hxy : x<y) (i : ℕ) :
    Nat.gcd (x+i) (y+i) * localStep97 x y i = y-x ∧
    (part95 (y+i) (x+i) 1).Coprime (localStep97 x y i) := by
  let g := Nat.gcd (x+i) (y+i)
  let d := part95 (x+i) (y+i) 1
  let n := part95 (y+i) (x+i) 1
  have hd : g*d = x+i := by
    unfold g d part95
    rw [pow_one, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hn : g*n = y+i := by
    unfold g n part95
    rw [pow_one, Nat.gcd_comm (y+i) (x+i), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hc : d.Coprime n := by
    unfold d n part95
    rw [pow_one,pow_one,Nat.gcd_comm (y+i) (x+i)]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
  have hl : d≤n := by
    by_contra! h
    have := Nat.mul_le_mul_left g h.le
    omega
  change g*(n-d)=y-x ∧ n.Coprime (n-d)
  constructor
  · rw [Nat.mul_sub,hn,hd]; omega
  apply Nat.eq_one_of_dvd_coprimes hc _ (Nat.gcd_dvd_left n (n-d))
  simpa only [show n-(n-d)=d by omega] using
    Nat.dvd_sub (Nat.gcd_dvd_left n (n-d)) (Nat.gcd_dvd_right n (n-d))

private theorem lcmMass {x y : ℕ} (hp : 2∣x ↔ 2∣y) :
    edge96 x * Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x+2) (y+2)))
      (Nat.gcd (x+1) (y+1)) = mass95 x y := by
  let a := Nat.gcd x y
  let b := Nat.gcd (x+1) (y+1)
  let c := Nat.gcd (x+2) (y+2)
  have he : Nat.gcd a c = edge96 x := by
    apply Nat.dvd_antisymm
    · have h : Nat.gcd a c ∣ Nat.gcd x (x+2) := Nat.dvd_gcd ((Nat.gcd_dvd_left a c).trans (Nat.gcd_dvd_left x y)) ((Nat.gcd_dvd_right a c).trans (Nat.gcd_dvd_left (x+2) (y+2)))
      rw [Nat.gcd_self_add_right] at h
      exact h
    have hx : edge96 x ∣ x := Nat.gcd_dvd_left _ _
    have ht : edge96 x ∣ 2 := Nat.gcd_dvd_right _ _
    have hy : edge96 x ∣ y := by
      by_cases h : 2 ∣ x
      · exact ht.trans (hp.mp h)
      have hu : edge96 x = 1 := Nat.coprime_two_right.mpr
        (Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact h))
      rw [hu]; exact one_dvd y
    exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) (Nat.dvd_gcd (dvd_add hx ht) (dvd_add hy ht))
  have h1 : a.Coprime b := Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))
  have h2 : c.Coprime b := Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))).symm
  have h3 : (Nat.lcm a c).Coprime b :=
    Nat.Coprime.of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) (h1.mul_left h2)
  change edge96 x * Nat.lcm (Nat.lcm a c) b = a*b*c
  rw [Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr h3)),←mul_assoc,←he,Nat.gcd_mul_lcm]
  ring

theorem commonStep97 {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    Nat.gcd (Nat.gcd (localStep97 x y 0) (localStep97 x y 2)) (localStep97 x y 1) =
      reducedStep96 x y m := by
  have hh := upperRadMod96 (hx.trans hxy)
  have hd : 2∣y-x := by rw [hm]; exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
  let L := Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x+2) (y+2))) (Nat.gcd (x+1) (y+1))
  have hl : edge96 x * L = mass95 x y := lcmMass (by omega)
  have he := scaleEq96 hx hxy hm
  rw [←splitGap95 x y,scale96,mul_comm (edge96 x),mul_assoc,
      mul_left_comm (reducedStep96 x y m)] at he
  have hu := Nat.mul_left_cancel (tailPos95 hx y 1) he
  rw [←hl,mul_left_comm (reducedStep96 x y m)] at hu
  have ht := Nat.mul_left_cancel (show 0<edge96 x from Nat.gcd_pos_of_pos_left _ hx) hu
  have hL : 0<L := Nat.pos_of_mul_pos_left (show 0<reducedStep96 x y m * L by rw [←ht]; omega)
  have aux (k i : ℕ) : k∣localStep97 x y i ↔ k*Nat.gcd (x+i) (y+i) ∣ y-x := by
    rw [←(slot hx hxy i).1,mul_comm k,Nat.mul_dvd_mul_iff_left
      (Nat.gcd_pos_of_pos_left _ (by omega : 0<x+i))]
  have all (k : ℕ) :
      k∣Nat.gcd (Nat.gcd (localStep97 x y 0) (localStep97 x y 2)) (localStep97 x y 1) ↔
      k∣reducedStep96 x y m := by
    rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,aux,aux,aux,←Nat.lcm_dvd_iff,←Nat.lcm_dvd_iff,
       Nat.lcm_mul_left,Nat.lcm_mul_left,add_zero,add_zero,ht]
    exact Nat.mul_dvd_mul_iff_right hL
  exact Nat.dvd_antisymm ((all _).mp (dvd_refl _)) ((all _).mpr (dvd_refl _))

theorem commonCoprime97 {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    (tail95 x y 1 * tail95 y x 1).Coprime (reducedStep96 x y m) := by
  apply Nat.Coprime.mul_left (reducedCoprime97 hx hxy hm)
  rw [←commonStep97 hx hxy hm]
  unfold tail95
  refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
  · exact Nat.Coprime.of_dvd_right ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      (slot hx hxy 0).2
  · exact Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) (slot hx hxy 1).2
  exact Nat.Coprime.of_dvd_right ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    (slot hx hxy 2).2

private theorem piece {x y i : ℕ} (hi : i≤2) : part95 (x+i) (y+i) 1 ∣ tail95 x y 1 := by
  unfold tail95
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact dvd_mul_left _ _

/-- Each prime of the reduced step has unchanged valuation in each position.
The prime two is included even when both endpoints are even. -/
theorem frozen97 {x y m p : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y)
    (hp : p.Prime) (ht : p∣reducedStep96 x y m) {i : ℕ} (hi : i≤2) :
    (x+i).factorization p = (y+i).factorization p := by
  have hc := commonCoprime97 hx hxy hm
  have hl : ¬p∣part95 (x+i) (y+i) 1 :=
    fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (dvd_mul_of_dvd_left (h.trans (piece hi)) _) ht)
  have hr : ¬p∣part95 (y+i) (x+i) 1 :=
    fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (dvd_mul_of_dvd_right (h.trans (piece hi)) _) ht)
  have val {a b : ℕ} (ha : 0<a) (hh : ¬p∣part95 a b 1) :
      a.factorization p = (Nat.gcd a b).factorization p := by
    have hg := Nat.gcd_pos_of_pos_left b ha
    have he : part95 a b 1 * Nat.gcd a b = a := by
      unfold part95
      rw [pow_one,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    have hv := congrArg (fun z : ℕ => z.factorization p) he
    dsimp only at hv
    rw [Nat.factorization_mul (partPos95 ha b 1).ne' hg.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hh,zero_add] at hv
    exact hv.symm
  rw [val (by omega) hl,val (by omega) hr,Nat.gcd_comm]

/-- A sufficient criterion for escape using the lower side and the
multiplier. At large common primes, only the parity of the decreases
and the two linear forms are needed. -/
theorem scaleMissing97 {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y)
    (hd : ∀ p : ℕ, p.Prime → 11≤p → p∣y-x → (tail95 x y 1).factorization p % 2 = 0)
    (hr : ∀ p : ℕ, p.Prime → 11≤p → p∣y-x → ¬p∣riseFactors97 (scale96 x y) (reducedStep96 x y m)) :
    Found96 x y := by
  rcases oddScales97 hx hxy hm with h|⟨p,hp,hl,hq,_,h⟩
  · exact h
  have hy := hx.trans hxy
  have hu : p∈(block95 y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hq,by unfold block95; positivity⟩
  have hg : p∣y-x := by
    rw [hm]
    exact dvd_mul_of_dvd_right (show p∣upperRad95 y from Finset.dvd_prod_of_mem id hu) _
  rcases h with ⟨ho,_⟩|⟨_,_,hv,_⟩
  · have := hd p hp hl hg
    omega
  exact False.elim (hr p hp hl hg hv)

end Stage97
