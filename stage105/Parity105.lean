import Different105
import ParityOne105
import ParitySize105
import ParityCube105
import SamePrime104

/-! Eliminate the only possible common prime of two different rows. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage103 Stage104
set_option maxHeartbeats 2400000

def separate105 (x y : ℕ) :=
  ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
    (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization q

private theorem fromVals105 {a b k e : ℕ} (ha : 0<a) (hb : 0<b)
    (h : ∀ p : ℕ, p.Prime → p∣a → k*a.factorization p ≤ e*b.factorization p) :
    a^k ∣ b^e := by
  by_contra ht
  obtain ⟨p,hp,hd,hu⟩ := witness103 ha hb ht
  exact (h p hp hd).not_gt hu

private theorem evenLo105 {x y i j : ℕ} (hx : 0<x)
    (hi : i≤2) (ha : 2∣x+i) (hn : ¬separate105 x y)
    (hj : j≤2) (hne : j≠i)
    {r : ℕ} (hr : r*(x+i).factorization 2 ≤ (y+i).factorization 2)
    (p : ℕ) (hp : p.Prime) (hd : p∣x+j) (h2 : p≠2) :
    r*(x+j).factorization p ≤ 3*(x+j).factorization p + (y+j).factorization p := by
  have H := Nat.prime_two.factorization_pos_of_dvd (by omega : x+i≠0) ha
  apply Nat.le_of_mul_le_mul_right _ H
  rw [mul_right_comm]
  apply le_trans (Nat.mul_le_mul_right _ hr)
  exact le_of_not_gt (fun h => hn ⟨i,j,2,p,hi,hj,hne.symm,Nat.prime_two,hp,ha,hd,h2.symm,h⟩)

private theorem evenHi105 {x y i j : ℕ} (hx : 0<x)
    (hj : j≤2) (hb : 2∣x+j) (hn : ¬separate105 x y)
    (hi : i≤2) (hne : i≠j) {k : ℕ}
    (hk : k*(y+j).factorization 2 ≤ (x+j).factorization 2)
    (p : ℕ) (hp : p.Prime) (hd : p∣x+i) (h2 : p≠2) :
    k*(y+i).factorization p ≤ (3*k+1)*(x+i).factorization p := by
  have H := Nat.prime_two.factorization_pos_of_dvd (by omega : x+j≠0) hb
  have hh : (y+i).factorization p*(x+j).factorization 2 ≤
      (3*(x+j).factorization 2+(y+j).factorization 2)*(x+i).factorization p :=
    le_of_not_gt (fun h => hn ⟨i,j,p,2,hi,hj,hne,hp,Nat.prime_two,hd,hb,h2,h⟩)
  apply Nat.le_of_mul_le_mul_right _ H
  linarith only [Nat.mul_le_mul_left k hh,Nat.mul_le_mul_right ((x+i).factorization p) hk]

private theorem lowFourth105 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hi : i≤2) (hj : j≤2)
    (hne : i≠j) (hl : (y+j).factorization 2=1)
    (ha : 2∣x+j) (hd : ¬ x+i∣y+i) (hn : ¬separate105 x y) :
    y+j∣((x+j).gcd (y+j))^4 := by
  obtain ⟨q,hq,hqx,hv⟩ := witness103 (by omega : 0<x+i) (by omega : 0<y+i)
    (show ¬(x+i)^1∣(y+i)^1 by simpa)
  have hy : 0<y+j := by omega
  have hx' : 0<x+j := by omega
  have hg := Nat.gcd_pos_of_pos_left (y+j) hx'
  by_contra hh
  obtain ⟨p,hp,hpy,hp'⟩ := witness103 hy hg (show ¬(y+j)^1∣((x+j).gcd (y+j))^4 by simpa)
  rw [Nat.factorization_gcd hx'.ne' hy.ne',Finsupp.inf_apply] at hp'
  have hpx := (hs j hj p hp).mpr hpy
  have h2 : p≠2 := by
    rintro rfl
    have := hp.factorization_pos_of_dvd hx'.ne' ha
    omega
  have hpq : p≠q := by
    rintro rfl
    have := hp.two_le
    rcases lt_or_gt_of_ne hne with h|h
    · have h' := Nat.dvd_sub hpx hqx
      rw [show x+j-(x+i)=j-i by omega] at h'
      have := Nat.le_of_dvd (show 0<j-i by omega) h'
      omega
    have h' := Nat.dvd_sub hqx hpx
    rw [show x+i-(x+j)=i-j by omega] at h'
    have := Nat.le_of_dvd (show 0 < i-j by omega) h'
    omega
  apply hn
  refine ⟨j,i,p,q,hj,hi,hne.symm,hp,hq,hpx,hqx,hpq,?_⟩
  have hpos := hq.factorization_pos_of_dvd (by omega : x+i≠0) hqx
  have hb : 4*(x+j).factorization p < (y+j).factorization p := by omega
  calc
    _ ≤ (4*(x+i).factorization q)*(x+j).factorization p := Nat.mul_le_mul_right _ (by omega)
    _ = (4*(x+j).factorization p)*(x+i).factorization q := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hb hpos


private theorem highSize105 {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (h2 : a.factorization 2=1) (h2' : b.factorization 2≤5)
    (hu : ∀ p : ℕ, p.Prime → p∣b → p≠2 → 2*b.factorization p ≤ 7*a.factorization p) :
    b^2 ≤ 8*(a.gcd b)^7 := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  apply Nat.le_of_dvd (by positivity)
  rw [show (8:ℕ)=2^3 by decide]
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  rw [Nat.factorization_mul (by decide) (by positivity)]
  simp only [Nat.factorization_pow,Nat.factorization_gcd ha.ne' hb.ne',Finsupp.smul_apply,
    Finsupp.add_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hn : p=2
    · subst p
      rw [Nat.prime_two.factorization_self]
      omega
    by_cases hd : p∣b
    · have := hu p hp hd hn
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  omega

theorem twoSites105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) : separate105 x y := by
  by_contra hn
  obtain ⟨i,j,p,q,hi,hj,hne,hp,hq,ha,hb,hw⟩ := different105 hx hxy hs
  by_cases he : p=q
  swap
  · exact hn ⟨i,j,p,q,hi,hj,hne,hp,hq,ha,hb,he,hw⟩
  subst q
  obtain ⟨rfl,hei,hl,hg,hcase⟩ := samePrime104 hx hxy hs hi hj hp ha hb hw
  have hej : j=0 ∨ j=2 := by omega
  have hi1 : 1≠i := by omega
  have hj1 : 1≠j := by omega
  have hmid : ¬2∣x+1 := by omega
  have hmid' : ¬2∣y+1 := fun h => hmid ((hs 1 (by decide) 2 hp).mpr h)
  have hc : x+1∣y+1 := by
    suffices (x+1)^1∣(y+1)^1 by simpa
    apply fromVals105 (by omega) (by omega)
    intro r hr hrx
    have := evenLo105 hx hi ha hn (by decide : 1≤2) hi1 hg r hr hrx (by rintro rfl; contradiction)
    omega
  have hu : y+1∣(x+1)^4 := by
    suffices (y+1)^1∣(x+1)^4 by simpa
    apply fromVals105 (by omega) (by omega)
    intro r hr hry
    exact evenHi105 hx hj hb hn (by decide : 1≤2) hj1 (k:=1)
      (by have := hp.factorization_pos_of_dvd (by omega : x+j≠0) hb; omega)
      r hr ((hs 1 (by decide) r hr).mpr hry) (by rintro rfl; contradiction)
  have hd : ¬x+i∣y+i := fun h => endpointCenterFour105 hx hxy hs hei h hc hu
  have hv := lowFourth105 hx hxy hs hi hj hne hl hb hd hn
  have hj2 : 2≤(x+j).factorization 2 := by
    by_contra! h
    apply endpointCenterFour105 hx hxy hs hej _ hc hu
    suffices (x+j)^1∣(y+j)^1 by simpa
    apply fromVals105 (by omega) (by omega)
    intro r hr hrx
    by_cases hh : r=2
    · subst r; omega
    have := evenLo105 hx hi ha hn hj hne.symm hg r hr hrx hh
    omega
  have hi2 : (x+i).factorization 2=1 := by omega
  have hb' (k : ℕ) (hk : k≤2) (hk' : k≠j) (r : ℕ) (hr : r.Prime) (hry : r∣y+k)
      (hr2 : r≠2) : 2*(y+k).factorization r ≤ 7*(x+k).factorization r :=
    evenHi105 hx hj hb hn hk hk' (k:=2) (by omega) r hr ((hs k hk r hr).mpr hry) hr2
  have hv' := Nat.le_of_dvd (show 0<((x+j).gcd (y+j))^4 from
    pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)) _) hv
  rcases le_or_gt 6 ((y+i).factorization 2) with h6|h6
  · apply parityCube105 hx hxy hs hej _ _ hv'
    · suffices (x+1)^3 ∣ (y+1)^1 by simpa
      apply fromVals105 (by omega) (by omega)
      · intro r hr hrx
        have := evenLo105 hx hi ha hn (by decide : 1≤2) hi1
          (show 6*(x+i).factorization 2≤(y+i).factorization 2 by omega) r hr hrx
          (by rintro rfl; contradiction)
        omega
    apply fromVals105 (by omega) (by omega)
    intro r hr hry
    exact hb' 1 (by decide) hj1 r hr hry (by rintro rfl; contradiction)
  have hf : y+i ∣ (x+i)^5 := by
    suffices (y+i)^1 ∣ (x+i)^5 by simpa
    apply fromVals105 (by omega) (by omega)
    intro r hr hry
    by_cases h : r=2
    · subst r; omega
    have := hb' i hi hne r hr hry h
    omega
  have hi5 (k : ℕ) (hk : k≤2) : y+k∣(x+k)^5 := by
    rcases (show k=i ∨ k=j ∨ k=1 by omega) with rfl|rfl|rfl
    · exact hf
    · exact hv.trans ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 4).trans
        (pow_dvd_pow _ (by decide : 4≤5)))
    exact hu.trans (pow_dvd_pow _ (by decide : 4≤5))
  obtain ⟨hx',ht,_⟩ := belowFive95 hx hxy hs hi5
  exact paritySize105 hx' hxy hei hej hne hc ht
    (highSize105 (by omega) (by omega) hi2 (by omega) (hb' i hi hne)) hv'

end Stage105
