import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace Stage65
set_option maxHeartbeats 0

/-- The q-side determinant pair fixes the missing reduced denominator.
    This is exact, not a heuristic search over divisors of b. -/
theorem recoverB65 (a b c d g B D J : Nat)
    (hb : b=g*B) (hd : d=g*D) (hcd : c.Coprime d)
    (hJ : J+c*B=a*D) :
    b.gcd (a*D-J)=B := by
  have he : a*D-J=c*B := by omega
  have hgc : g.Coprime c := hcd.symm.coprime_dvd_left ⟨D,hd⟩
  rw [hb,he,Nat.gcd_mul_right,hgc,one_mul]

theorem recoverTuple65 (a b c d g B D J : Nat)
    (hg : 0<g) (hB : 0<B)
    (hb : b=g*B) (hd : d=g*D) (hcd : c.Coprime d)
    (hJ : J+c*B=a*D) :
    let E := a*D-J
    let B' := b.gcd E
    let g' := b/B'
    B'=B ∧ g'=g ∧ E/B'=c ∧ g'*D=d := by
  dsimp only
  have H := recoverB65 a b c d g B D J hb hd hcd hJ
  rw [H]
  have hg' : b/B=g := by rw [hb,Nat.mul_div_cancel _ hB]
  have hc : (a*D-J)/B=c := by
    have hh : a*D-J=c*B := by omega
    rw [hh,Nat.mul_div_cancel _ hB]
  exact ⟨rfl,hg',hc,by rw [hg',hd]⟩

/-- Primitive normalization also preserves all factors 2 and 3 of b. -/
theorem primitiveSix65 (b d g B D : Nat)
    (hb : b=g*B) (hd : d=g*D)
    (h6 : 6∣b) (hd6 : d.Coprime 6) :
    6∣B ∧ D.Coprime 6 ∧ g.Coprime 6 := by
  have hg6 : g.Coprime 6 := hd6.coprime_dvd_left ⟨D,hd⟩
  have hD6 : D.Coprime 6 := hd6.coprime_dvd_left ⟨g,by rw [hd,mul_comm]⟩
  rw [hb] at h6
  exact ⟨hg6.symm.dvd_of_dvd_mul_left h6,hD6,hg6⟩

/-- The determinant's other coprimality follows from the first exponent
    being primitive. Together with Stage64.qPrimitive64 it gives
    gcd(J,BD)=1 and in particular gcd(J,6)=1. -/
theorem detCoprimeB65 (a b g B D c J : Nat)
    (hb : b=g*B) (hab : a.Coprime b) (hBD : B.Coprime D)
    (hJ : J+c*B=a*D) : B.Coprime J := by
  have hBa : B.Coprime a := hab.symm.coprime_dvd_left ⟨g,by rw [hb,mul_comm]⟩
  have H := hBa.mul_right hBD
  rw [←hJ] at H
  exact (Nat.coprime_add_mul_right_right B J c).mp H

/-- A direct upper bound on u reconstructed from the q-side normalized
    pair and the already established inverse orientation inequality. -/
theorem qUpperU65 (b d g B D u : Nat)
    (hg : 0<g) (hB : 0<B)
    (hb : b=g*B) (hd : d=g*D)
    (hbd : (u+2)*b<d) :
    (u+2)*B<D := by
  rw [hb,hd] at hbd
  have H : g*((u+2)*B)<g*D := by simpa [mul_assoc,mul_left_comm,mul_comm] using hbd
  exact Nat.lt_of_mul_lt_mul_left H

#print axioms Stage65.recoverB65
#print axioms Stage65.recoverTuple65
#print axioms Stage65.primitiveSix65
#print axioms Stage65.detCoprimeB65
#print axioms Stage65.qUpperU65
end Stage65
