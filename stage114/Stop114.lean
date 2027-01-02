import Layer114

/-! A residue with no saturated prime is exact below the modulus.
A false positive of small size must consume at least one full prime power. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

theorem saturation114 {B M t : ℕ} (ht : 0<t) (htM : t<M)
    (hs : screen114 B M t) (hnd : ¬t∣M) :
    ∃ p : ℕ, p.Prime ∧ p∣B ∧ p∣t.gcd M ∧ p.Coprime (M/(t.gcd M)) := by
  let g := t.gcd M
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ht
  have hgt : g∣t := Nat.gcd_dvd_left _ _
  have hgM : g∣M := Nat.gcd_dvd_right _ _
  have hgl := Nat.le_of_dvd ht hgt
  have hm := Nat.div_pos (Nat.le_of_dvd (show 0<M by omega) hgM) hg
  obtain ⟨hb,w,hw,ew⟩ := hs
  obtain ⟨a,ha,hac,ea⟩ := fromImage114 hm hw
  have hne : a≠1 := by
    intro he
    have hh := (ZMod.natCast_eq_natCast_iff a (t/g) (M/g)).mp (ea.symm.trans ew)
    have h1 := hh.mul_left' g
    rw [he,mul_one,Nat.mul_div_cancel' hgt,Nat.mul_div_cancel' hgM] at h1
    have h2 := h1.eq_of_lt_of_lt (by omega) htM
    exact hnd (h2 ▸ hgM)
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hne
  have hpg := ha.2 p hp hpa
  exact ⟨p,hp,hb.2 p hp hpg,hpg,hac.of_dvd_left hpa⟩

theorem stop114 {B M t h : ℕ} (ht : 0<t) (htM : t<M)
    (hs : screen114 B M t) (hBM : B^h∣M) (hsize : t<2^h) :
    t∣M := by
  by_contra hn
  obtain ⟨p,hp,hpb,_,hco⟩ := saturation114 ht htM hs hn
  have hh : p^h∣(t.gcd M)*(M/(t.gcd M)) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact (pow_dvd_pow_of_dvd hpb h).trans hBM
  have hpt := ((hco.pow_left h).dvd_of_dvd_mul_right hh).trans (Nat.gcd_dvd_left _ _)
  exact hsize.not_ge ((Nat.pow_le_pow_left hp.two_le h).trans (Nat.le_of_dvd ht hpt))

theorem recoverRow114 {x y u v i M : ℕ} (hxy : x<y)
    (he : v*(y-x)=u*block95 x) (hi : i≤2)
    (hvM : v∣M) (ht : target114 x u v i∣M)
    (hs : ∀ p : ℕ, p.Prime → p∣M → (p∣x+i ↔ p∣y+i)) :
    same98 (x+i) (y+i) := by
  have hgt : poly112 x u v i∣v*target114 x u v i := by
    let g := (poly112 x u v i).gcd v
    have h1 : g*target114 x u v i=poly112 x u v i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    conv => lhs;rw [←h1]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _)
  have he' : v*y=u*block95 x+v*x := by rw [←he,←mul_add,Nat.sub_add_cancel hxy.le]
  have hr : v*(y+i)=(x+i)*poly112 x u v i := by
    unfold block95 at he'
    interval_cases i <;> norm_num [poly112] <;> linarith only [he']
  intro p hp
  by_cases h : p∣M
  · exact hs p hp h
  have hpv : ¬p∣v := fun h' => h (h'.trans hvM)
  have hpz : ¬p∣poly112 x u v i := fun h' =>
    h (((hp.dvd_mul.mp (h'.trans hgt)).resolve_left hpv).trans ht)
  constructor
  · intro h'
    exact (hp.dvd_mul.mp (show p∣v*(y+i) by rw [hr];exact dvd_mul_of_dvd_left h' _)).resolve_left hpv
  intro h'
  exact (hp.dvd_mul.mp (show p∣(x+i)*poly112 x u v i by rw [←hr];exact dvd_mul_of_dvd_right h' _)).resolve_right hpz

end Stage114
