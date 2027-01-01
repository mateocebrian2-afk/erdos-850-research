import DetJacobi99
import RankEquiv99

namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

theorem oddComparable99 {x y : ℕ} (h : proportional99 x y) :
    oddPart99 x ∣ oddPart99 y ∨ oddPart99 y ∣ oddPart99 x := by
  obtain ⟨r,s,hr,hs,he⟩ := h
  rcases le_total r s with h|h
  · right
    apply (Nat.pow_dvd_pow_iff hr.ne').mp
    rw [he]
    exact pow_dvd_pow _ h
  left
  apply (Nat.pow_dvd_pow_iff hs.ne').mp
  rw [←he]
  exact pow_dvd_pow _ h

private theorem eqOdd {x : ℕ} (hx : x%4=2) : x=2*oddPart99 x := by
  have hh : x.factorization 2 = 1 := by
    have ha := Nat.prime_two.factorization_pos_of_dvd (show x≠0 by omega)
      (by omega : 2∣x)
    have hb : ¬2≤x.factorization 2 := by
      intro h
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (show x≠0 by omega)).mpr h
      omega
    omega
  have := oddFactor99 x
  rwa [hh,pow_one,eq_comm] at this

private theorem eqGcd {x y : ℕ} (hx : x%4=2) (hy : 0<y) (he : 2∣y) :
    x.gcd y=2*Nat.gcd (oddPart99 x) (oddPart99 y) := by
  have hh := Nat.prime_two.factorization_pos_of_dvd hy.ne' he
  let k := y.factorization 2-1
  have hk : y=2*(2^k * oddPart99 y) := by
    rw [←mul_assoc, ←pow_succ',show k+1=y.factorization 2 by unfold k; omega,oddFactor99]
  have hc : (2^k).Coprime (oddPart99 x) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr
      (Nat.odd_iff.mpr (by have := oddIsOdd99 (show 0<x by omega); omega)))
  calc
    _ = Nat.gcd (2*oddPart99 x) (2*(2^k * oddPart99 y)) := congrArg₂ Nat.gcd (eqOdd hx) hk
    _ = _ := by
      rw [Nat.gcd_mul_left,Nat.gcd_comm (oddPart99 x),hc.gcd_mul_left_cancel,Nat.gcd_comm]

theorem gcdSide99 {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (hf : (x%4=2 ∧ y%4=0) ∨ (x%4=0 ∧ y%4=2)) (h : proportional99 x y) :
    x.gcd y=2*oddPart99 x ∨ x.gcd y=2*oddPart99 y := by
  have he : x.gcd y=2*Nat.gcd (oddPart99 x) (oddPart99 y) := by
    rcases hf with ⟨h0,_⟩|⟨_,h0⟩
    · exact eqGcd h0 hy (by omega)
    rw [Nat.gcd_comm,Nat.gcd_comm (oddPart99 x)]
    exact eqGcd h0 hx (by omega)
  rw [he]
  exact (oddComparable99 h).imp (fun h => by rw [Nat.gcd_eq_left h])
    (fun h => by rw [Nat.gcd_eq_right h])

theorem rankGcd99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : relation99 x y) :
    x.gcd y%8=6 ∧ (x+2).gcd (y+2)%8=2 := by
  have hc := rankResidues99 hx hxy hs hr
  have h8 := Stage96.residues96 hs
  obtain ⟨h1,h2,h3,h4⟩ := flipCharacters99 hx (hx.trans hxy) hs (by omega)
  obtain ⟨h0,ht⟩ := relationProportional99 hx hxy hs hr
  have ha := gcdSide99 hx (hx.trans hxy) (by omega) h0
  have hb := gcdSide99 (by omega : 0<x+2) (by omega : 0<y+2) (by omega) ht
  omega

end Stage99
