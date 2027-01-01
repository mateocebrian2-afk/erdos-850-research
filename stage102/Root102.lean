import OddSquare102
import EvenSquare102

/-! Small support forces at least one endpoint with exactly two primes.
For an odd prime exponent, each side of the root uses fewer primes. -/
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1500000

theorem fourShape102 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+2)).primeFactors.card≤4) :
    (x.primeFactors.card=2 ∨ (x+2).primeFactors.card=2) ∧
    (Odd x → x.primeFactors.card=2 ∧ (x+2).primeFactors.card=2) := by
  have two (i : ℕ) (h : i≤2) : 2≤(x+i).primeFactors.card := by
    obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := twoPrimes98 hx hxy hs h
    exact Finset.one_lt_card.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩,
      q,Nat.mem_primeFactors.mpr ⟨hq,hq',by omega⟩,hne⟩
  have h0 : 2≤x.primeFactors.card := two 0 (by decide)
  have h2 := two 2 (by decide)
  rcases Nat.even_or_odd x with he|ho
  · have hx2 := even_iff_two_dvd.mp he
    have hx2' := (Nat.dvd_add_right hx2).mpr (dvd_refl 2)
    have hcap : x.primeFactors ∩ (x+2).primeFactors = {2} := by
      ext p
      rw [Finset.mem_inter,Finset.mem_singleton,Nat.mem_primeFactors,Nat.mem_primeFactors]
      refine ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1.1 Nat.prime_two).mp
        ((Nat.dvd_add_right h.1.2.1).mp h.2.2.1),?_⟩
      rintro rfl
      exact ⟨⟨Nat.prime_two,hx2,hx.ne'⟩,⟨Nat.prime_two,hx2',by omega⟩⟩
    rw [Nat.primeFactors_mul hx.ne' (by omega)] at h6
    have hc' := Finset.card_union_add_card_inter x.primeFactors (x+2).primeFactors
    rw [hcap,Finset.card_singleton] at hc'
    exact ⟨by omega,fun h => by rw [Nat.odd_iff] at h; omega⟩
  have hop : x.Coprime (x+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
  rw [hop.primeFactors_mul,Finset.card_union_of_disjoint hop.disjoint_primeFactors] at h6
  exact ⟨Or.inl (by omega),fun _ => ⟨by omega,by omega⟩⟩

theorem smallShape102 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+1)*(x+2)).primeFactors.card≤6) :
    (x.primeFactors.card=2 ∨ (x+2).primeFactors.card=2) ∧
    (Odd x → x.primeFactors.card=2 ∧ (x+2).primeFactors.card=2) := by
  have two (i : ℕ) (h : i≤2) : 2≤(x+i).primeFactors.card := by
    obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := twoPrimes98 hx hxy hs h
    exact Finset.one_lt_card.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩,
      q,Nat.mem_primeFactors.mpr ⟨hq,hq',by omega⟩,hne⟩
  have h1 := two 1 (by decide)
  have next (n : ℕ) : Nat.Coprime n (n+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hc : Nat.Coprime (x*(x+2)) (x+1) := (next x).mul_left (next (x+1)).symm
  rw [mul_right_comm,hc.primeFactors_mul,Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h6
  exact fourShape102 hx hxy hs (by omega)

private theorem sqFour102 {x Z : ℕ} (he : 2∣x) (hz : x+1=Z^2) : x%4=0 := by
  have hm : Z^2%4=0 ∨ Z^2%4=1 := by
    rw [Nat.pow_mod]
    rcases (show Z%4=0 ∨ Z%4=1 ∨ Z%4=2 ∨ Z%4=3 by omega) with h|h|h|h <;> rw [h] <;> decide
  omega

theorem squareFive102 {x y Z W : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hz : x+1=Z^2) (hw : y+1=W^2) :
    5≤(x*(x+2)).primeFactors.card := by
  by_contra! h
  obtain ⟨h0,h1⟩ := fourShape102 hx hxy hs (by omega)
  rcases Nat.even_or_odd x with he|ho
  · rcases h0 with hc|hc
    · exact evenSquare102 hx hxy hs he hc hz hw
    have h2 := even_iff_two_dvd.mp he
    have hx4 := sqFour102 h2 hz
    have hy4 := sqFour102 ((hs 0 (by decide) 2 Nat.prime_two).mp h2) hw
    obtain ⟨p,q,hp,hq,hpq,hp2,hq2,hd,hf⟩ := twoOdd98 hx hxy hs (i:=2)
      (Or.inr rfl) (by omega) (by omega)
    obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp hc
    have aux {l : ℕ} (hl : l.Prime) (hld : l∣x+2) : l=a ∨ l=b := by
      have hm := Nat.mem_primeFactors.mpr ⟨hl,hld,by omega⟩
      rw [hab] at hm
      simpa using hm
    have := aux hp hd
    have := aux hq hf
    have := aux Nat.prime_two (by omega)
    omega
  exact oddSquare102 hx hxy hs ho (h1 ho).1 hz hw


private theorem oneRoot102 {n m : ℕ} (hn : 1<n) (hm : 1<m) (h : n∣m)
    (hc : m.primeFactors.card=2) (hnot : ¬contained98 m n) :
    n.primeFactors.card=1 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hpos := Finset.card_pos.mpr
    (show n.primeFactors.Nonempty from ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,(show n≠0 by omega)⟩⟩)
  by_contra hne
  have hh := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono h (show m≠0 by omega)) (by omega)
  apply hnot
  intro p hp hd
  have ha := Nat.mem_primeFactors.mpr ⟨hp,hd,(show m≠0 by omega)⟩
  rw [←hh] at ha
  exact (Nat.mem_primeFactors.mp ha).2.1

theorem rootSides102 {Z k : ℕ} (hz : 2<Z) (hk : 1<k) (ok : Odd k)
    (hm : (Z^k-1).primeFactors.card=2) (hp : (Z^k+1).primeFactors.card=2) :
    (Z-1).primeFactors.card=1 ∧ (Z+1).primeFactors.card=1 := by
  have hz' : 1<Z := by omega
  have hh := Nat.le_self_pow (by omega : k≠0) Z
  have := Nat.odd_iff.mp ok
  constructor
  · refine oneRoot102 (by omega) (by omega) ?_ hm ?_
    · simpa using Nat.pow_sub_one_dvd_pow_sub_one Z (one_dvd k)
    intro hs
    have := squareIndex98 (a:=1) hz' (by decide) hk (by simpa using hs)
    omega
  refine oneRoot102 (by omega) (by omega) ?_ hp ?_
  · simpa using ok.nat_add_dvd_pow_add_pow Z 1
  intro hs
  have := plusBound98 hz' hk (fun p hq hd => (hs p hq hd).trans (sqDv98 hz'))
  omega

end Stage102
