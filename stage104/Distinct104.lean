import Width104
import SamePrime104
import CrossCase104
import OddBand104

/-! The two ratios can be taken at distinct primes. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103
set_option maxHeartbeats 1500000

theorem distinct104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    apart104 x y := by
  by_contra hn
  obtain ⟨i,j,p,q,hi,hj,hp,hq,ha,hb,hw⟩ := width104 hx hxy hs
  by_cases he : p=q
  swap
  · exact hn ⟨i,j,p,q,hi,hj,hp,hq,ha,hb,he,hw⟩
  subst q
  obtain ⟨rfl,he,hl,hg,hcase⟩ := samePrime104 hx hxy hs hi hj hp ha hb hw
  have ho := oddBand104 hx hxy hs hi hj ha hb hg hl hn
  have neu : i≠j := by
    rintro rfl
    rw [add_mul] at hw
    omega
  have ht : (x+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have ht' : (y+1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (show ¬2∣x+1 by omega)
      ((hs 1 (by decide) 2 hp).mpr h))

  have dvd (k : ℕ) (hk : k≤2) (h2 : (x+k).factorization 2 ≤ (y+k).factorization 2) :
      x+k ∣ y+k := by
    by_contra hh
    obtain ⟨p,hp',_,hv⟩ := witness103 (by omega : 0<x+k) (by omega : 0<y+k)
      (show ¬(x+k)^1∣(y+k)^1 by simpa)
    by_cases h : p=2
    · subst p; omega
    have := (ho k p hk hp' h).1
    omega
  have hd := dvd i hi (by omega)
  have hc := dvd 1 (by decide) (by omega)
  have hu : y+1 ∣ (x+1)^4 := by
    by_contra hh
    obtain ⟨p,hp',_,hv⟩ := witness103 (by omega : 0<y+1) (by omega : 0<x+1)
      (show ¬(y+1)^1∣(x+1)^4 by simpa)
    by_cases h : p=2
    · subst p; omega
    have := (ho 1 p (by decide) hp' h).2.1
    omega
  rcases hcase with h|h
  · apply crossCase104 hx hxy hs he hd hc
    rcases le_or_gt 6 ((y+i).factorization 2) with hv|hv
    · refine Or.inr ⟨?_,hu⟩
      by_contra hh
      obtain ⟨p,hp',_,hf⟩ := witness103 (by omega : 0<x+1) (by omega : 0<y+1)
        (show ¬(x+1)^3∣(y+1)^1 by simpa)
      by_cases h' : p=2
      · subst p; omega
      have := (ho 1 p (by decide) hp' h').2.2 (by omega)
      omega
    left
    apply (belowFive95 hx hxy hs ?_).2.1
    intro k hk
    by_contra hh
    obtain ⟨p,hp',hpy,hf⟩ := witness103 (by omega : 0<y+k) (by omega : 0<x+k)
      (show ¬(y+k)^1∣(x+k)^5 by simpa)
    by_cases h' : p=2
    · subst p
      have hpx := (hs k hk 2 hp').mpr hpy
      have hpos := hp'.factorization_pos_of_dvd (by omega) hpx
      rcases (show k=i ∨ k=j by omega) with rfl|rfl <;> omega
    have := (ho k p hk hp' h').2.1
    omega
  have hj' := dvd j hj (by omega)
  apply centerFour104 (k:=0) hx hxy hs _ _ (by simp) hu
  · rcases (show i=0 ∨ j=0 by omega) with h0|h0
    · subst i; exact hd
    subst j; exact hj'
  rcases (show i=2 ∨ j=2 by omega) with h0|h0
  · subst i; exact hd
  subst j; exact hj'
end Stage104
