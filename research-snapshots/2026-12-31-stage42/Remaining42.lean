import Effective42
import Bennett42
import SquareLink42
namespace Erdos850.N42

/-- Combined residual description of the descending quintic/septic class.
    The two external mathematical results are explicit arguments.
    The parity exclusion itself is entirely elementary and unconditional. -/
theorem descendingResidual (superelliptic : SuperellipticInputs) (bennett : Bennett23)
    {u a b c d t p q : ℕ} (hu : u=5 ∨ u=7) (hp : 101≤p) (hpo : Odd p)
    (hb : 2≤b) (hbe : b%2=0) (hd : 3≤d) (ha : 2≤a) (hc : 2≤c)
    (ht : u≤t) (htq : 3^t<q)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    d%2=1 ∧ ¬u∣d ∧ (d:ℝ)≤(2:ℝ)^9015 ∧
      Real.log (c:ℝ)<(2:ℝ)^28000*Real.log 2 := by
  have hq : 1<q := by
    have H : 1≤(3:ℕ)^t := one_le_pow₀ (by decide)
    omega
  have hdo : d%2=1 := by
    by_contra hn
    have hde : d%2=0 := by omega
    exact excludeEvenOriginal hu hp hb (by omega) ha hc ht htq hbe hde H1 H2
  have hnd : ¬u∣d := fun H => excludeMultiple bennett (by omega) (by omega)
    (by omega) hq H H2
  obtain ⟨D,C⟩ := effectiveUniform superelliptic hu hd (by omega) hpo (by omega) (by omega) H2
  exact ⟨hdo,hnd,D,C⟩
end Erdos850.N42
#print axioms Erdos850.N42.descendingResidual
