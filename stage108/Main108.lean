import Rank108
import FixedSmallK108
import FullStrip108

/-! A prime outside the entire lower triple. Only the step identity and
one central divisibility are needed in the rank-deficient case. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

theorem sides108 {x y t : ℕ} (hxy : x<y) (ht : 2*(y-x)=t*block95 x) :
    x∣y ∧ x+2∣y+2 := by
  have he : 2*y=2*x+t*(x*(x+1)*(x+2)) := by unfold block95 at ht;omega
  have pair (a : ℕ) : 2∣a*(a+1) := by
    rcases (show 2∣a ∨ 2∣a+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  obtain ⟨u,hu⟩ := pair (x+1)
  obtain ⟨v,hv⟩ := pair x
  constructor
  · exact ⟨1+t*u,by linarith only [he,congrArg (t*x* ·) hu]⟩
  exact ⟨1+t*v,by linarith only [he,congrArg (t*(x+2)* ·) hv]⟩

theorem outside108 {x y : ℕ} (hxy : x<y) (hm : monotone106 x y)
    (hf : ¬ (∀ i : ℕ, i≤2 → same98 (x+i) (y+i))) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x := by
  unfold same98 at hf
  push Not at hf
  obtain ⟨i,hi,p,hp,hbad⟩ := hf
  rcases hbad with ⟨hl,hu⟩|⟨hx,hy⟩
  · exact (hu (hl.trans (hm i hi))).elim
  have hq : p∣(y+i)/(x+i) :=
    (hp.dvd_mul.mp (show p∣(x+i)*((y+i)/(x+i)) by rw [Nat.mul_div_cancel' (hm i hi)];exact hy)).resolve_left hx
  refine ⟨i,p,hi,hp,hq,hy,?_⟩
  intro hd
  have hgap (j : ℕ) (hj : j≤2) (hdj : p∣x+j) : p∣y-x := by
    rw [show y-x=y+j-(x+j) by omega]
    exact Nat.dvd_sub (hdj.trans (hm j hj)) hdj
  have h : p∣y-x := by
    unfold block95 at hd
    rcases hp.dvd_mul.mp hd with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact hgap 0 (by decide) h
      exact hgap 1 (by decide) h
    exact hgap 2 (by decide) h
  have := Nat.dvd_sub hy h
  rw [show y+i-(y-x)=x+i by omega] at this
  exact hx this

theorem newPrime108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hc : (x+1)^2∣y+1)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x := by
  obtain ⟨h0,h2⟩ := sides108 hxy ht
  have hm : monotone106 x y := by
    intro i hi
    interval_cases i
    · exact h0
    · exact (dvd_pow_self _ (by decide : 2≠0)).trans hc
    exact h2
  exact outside108 hxy hm fun hs =>
    hn (squareRank108 hx hxy hs ((denominator106 hx hxy).mpr hm) ht hred hc)

theorem newPrimeProduct108 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hc : (x+1)^3∣2*(y+1))
    (hdiv : t+1∣(y/x)*((y+2)/(x+2))) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x := by
  obtain ⟨h0,h2⟩ := sides108 hxy ht
  have h1 : x+1∣y+1 := by
    by_cases h : 2∣x+1
    · have h' : 2*(x+1)∣(x+1)^3 :=
        (mul_dvd_mul h (dvd_refl _)).trans (by rw [←pow_two];exact pow_dvd_pow _ (by decide))
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (h'.trans hc)
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).dvd_of_dvd_mul_left
      ((dvd_pow_self _ (by decide : 3≠0)).trans hc)
  have hm : monotone106 x y := by
    intro i hi
    interval_cases i
    · exact h0
    · exact h1
    exact h2
  exact outside108 hxy hm fun hs =>
    escapeEdge108 hx hxy hs ((denominator106 hx hxy).mpr hm) ht hdiv hc
end Stage108
