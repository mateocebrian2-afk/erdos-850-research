import Rows112
import Outer112

/-! Simultaneous disjoint supports, including the shared endpoint prime 2. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem numPrime112 {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hp : p.Prime) :
    p∣num112 x y i ↔ rise106 x y i p 1 := by
  have hn : num112 x y i≠0 := by
    unfold num112 den112 part95
    rw [pow_one]
    exact (Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))).ne'
  rw [hp.dvd_iff_one_le_factorization hn]
  simp only [num112,den112,part95,pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd (by omega : y+i≠0) (by omega : x+i≠0),Finsupp.tsub_apply,Finsupp.inf_apply]
  constructor
  · intro h
    have hpy := (hp.dvd_iff_one_le_factorization (by omega : y+i≠0)).mpr (by omega)
    exact ⟨hp,(hs i hi p hp).mpr hpy,by omega⟩
  intro h
  have := h.2.2
  omega

theorem support112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {i p : ℕ} (hi : i≤2)
    (hp : p.Prime) (hpn : p∣num112 x y i) :
    p∣x+i ∧ p∣y+i ∧ (i=1 → p∣u-v+(v-u)) ∧ (i≠1 → p∣2*u+v) := by
  have hr := (numPrime112 hx hxy hs hi hp).mp hpn
  refine ⟨hr.2.1,(hs i hi p hp).mp hr.2.1,?_,?_⟩
  · rintro rfl
    exact middleOuter112 hx hxy hv he hr
  intro h
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := row112 hx hxy hs hu hv hc he hi
  have hpz : p∣poly112 x u v i := by rw [←hz];exact dvd_mul_of_dvd_right hpn _
  have hpx := hr.2.1
  rcases (show i=0 ∨ i=2 by omega) with rfl|rfl
  · rw [show poly112 x u v 0=u*((x+0)*(x+3))+(2*u+v) by norm_num [poly112];ring] at hpz
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpx _) _)).mp hpz
  rw [show poly112 x u v 2=u*((x+2)*(x-1))+(2*u+v) by
        norm_num [poly112]
        linarith only [congrArg (fun z => u*(x+2)*z) (show x-1+1=x by omega)]] at hpz
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpx _) _)).mp hpz

theorem separate112 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hj : j≤2) (hne : i≠j) :
    (num112 x y i).Coprime (num112 x y j) ∧ (den112 x y i).Coprime (den112 x y j) := by
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hpi hpj
    exact risesSeparate106 hx hxy hi hj hne (by decide : 0<1) (by decide : 0<1)
      ((numPrime112 hx hxy hs hi hp).mp hpi) ((numPrime112 hx hxy hs hj hp).mp hpj) rfl
  have four (a p : ℕ) (ha : a≤2) (hp : p.Prime) (h : p∣den112 x y a) : p^2∣x+a := by
    have hd : den112 x y a≠0 := by
      unfold den112 part95
      rw [pow_one]
      exact (Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))).ne'
    have hh := hp.factorization_pos_of_dvd hd h
    simp only [den112,part95,pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (by omega : x+a≠0) (by omega : y+a≠0),Finsupp.tsub_apply,Finsupp.inf_apply] at hh
    have hpX := (hp.dvd_iff_one_le_factorization (by omega : x+a≠0)).mpr (by omega)
    have := hp.factorization_pos_of_dvd (by omega : y+a≠0) ((hs a ha p hp).mp hpX)
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have h1 := four i p hi hp hpi
  have h2 := four j p hj hp hpj
  have h4 := Nat.pow_le_pow_left hp.two_le 2
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.le_of_dvd (by omega : 0<x+j-(x+i)) (Nat.dvd_sub h2 h1)
    omega
  have := Nat.le_of_dvd (by omega : 0<x+i-(x+j)) (Nat.dvd_sub h1 h2)
  omega

end Stage112
