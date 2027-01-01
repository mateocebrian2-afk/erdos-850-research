import Sync98

/-! A partial choice of signed exponents forces a single residue class
of the common multiplier. The three moduli multiply without a loss at 2. -/
namespace Stage98
open Stage95 Stage97
set_option maxHeartbeats 1500000

def rows98 (y F u : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i≤2 → step97 F (y+i) * u ≡ top97 F (y+i) [MOD c i]

def size98 (c : ℕ → ℕ) := c 0 * c 1 * c 2

theorem dropRows98 {x y F u : ℕ} (hx : 0<x) (hxy : x<y) (hu : y-x=F*u)
    {c : ℕ → ℕ} (hc : ∀ i : ℕ, i≤2 → c i ∣ part95 (x+i) (y+i) 1) :
    rows98 y F u c := by
  intro i hi
  have ha : 0<x+i := by omega
  have hab : x+i<y+i := by omega
  have hm : y+i-(x+i)=F*u := by omega
  exact (syncRow98 ha hab hm).mp ((hc i hi).trans (syncDvd98 ha hab hm))

private theorem slot {x y F u i c : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : y-x=F*u) (hf : 2∣F)
    (hc : step97 F (y+i) * u ≡ top97 F (y+i) [MOD c]) :
    c∣x+i ∧ (2∣c → 4∣x+i) ∧ c.Coprime (step97 F (y+i)) := by
  have ha : 0<x+i := by omega
  have hab : x+i<y+i := by omega
  have hm : y+i-(x+i)=F*u := by omega
  have hd := (syncRow98 ha hab hm).mpr hc
  have he := (syncBase98 ha hab hm).1
  have ht := hd.trans (show base98 F (x+i) (y+i) ∣ x+i by
    exact ⟨_,he.symm.trans (mul_comm _ _)⟩)
  refine ⟨ht,?_,?_⟩
  · intro h
    have hu' := hf.trans (show F∣y-x from ⟨_,hu⟩)
    have h2 := h.trans ht
    have hg := Nat.dvd_gcd hf (show 2∣y+i by omega)
    rw [←he]
    exact mul_dvd_mul hg (h.trans hd)
  · have hg := Nat.gcd_pos_of_pos_right F (by omega : 0<y+i)
    have hb : (step97 F (y+i)).Coprime (top97 F (y+i)) :=
      Nat.coprime_div_gcd_div_gcd hg
    apply Nat.coprime_of_dvd
    intro p hp hpc hps
    have hpt := (hc.dvd_iff hpc).mp (dvd_mul_of_dvd_left hps _)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hb hps hpt)

/-- Two multipliers meeting even a *partial* specification of the three
positions agree modulo the product of its three reduced parts. -/
theorem pack98 {x y F u v : ℕ} (hx : 0<x) (hxy : x<y) (hu : y-x=F*u)
    (hf : 2∣F) {c : ℕ → ℕ} (hc : rows98 y F u c) (hd : rows98 y F v c) :
    u ≡ v [MOD size98 c] := by
  have h (i : ℕ) (hi : i≤2) := slot hx hxy hu hf (hc i hi)
  have ha := h 0 (by decide)
  have hb := h 1 (by decide)
  have hz := h 2 (by decide)
  have h01 : (c 0).Coprime (c 1) := Nat.Coprime.of_dvd ha.1 hb.1
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))
  have h12 : (c 1).Coprime (c 2) := Nat.Coprime.of_dvd hb.1 hz.1
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1)))
  have h02 : (c 0).Coprime (c 2) := by
    apply Nat.coprime_of_dvd
    intro p hp h0 h2
    have hpx : p ∣ x := h0.trans ha.1
    have hp2 := (Nat.dvd_add_right hpx).mp (h2.trans hz.1)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst p
    have := ha.2.1 h0
    have := hz.2.1 h2
    omega
  have join {w : ℕ} (hw : ∀ i : ℕ, i≤2 → c i ∣ step97 F (y+i)*w) :
      size98 c ∣ w := by
    have h' (i : ℕ) (hi : i≤2) := (h i hi).2.2.dvd_of_dvd_mul_left (hw i hi)
    exact (h02.mul_left h12).mul_dvd_of_dvd_of_dvd
      (h01.mul_dvd_of_dvd_of_dvd (h' 0 (by decide)) (h' 1 (by decide))) (h' 2 (by decide))
  rcases le_total u v with hle|hle
  · apply (Nat.modEq_iff_dvd' hle).mpr
    apply join
    intro i hi
    rw [Nat.mul_sub]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp ((hc i hi).trans (hd i hi).symm)
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hle).mpr
    apply join
    intro i hi
    rw [Nat.mul_sub]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp ((hd i hi).trans (hc i hi).symm)

theorem spacing98 {x z y F u v : ℕ} (hx : 0<x) (hxz : x<z) (hzy : z<y)
    (hu : y-x=F*u) (hv : y-z=F*v) (hf : 2∣F)
    {c : ℕ → ℕ} (hc : rows98 y F u c) (hd : rows98 y F v c) :
    size98 c∣u-v ∧ F*size98 c∣z-x := by
  have hlt : F*v<F*u := by omega
  have hdv := (Nat.modEq_iff_dvd' (Nat.lt_of_mul_lt_mul_left hlt).le).mp
    (pack98 hx (hxz.trans hzy) hu hf hc hd).symm
  refine ⟨hdv,?_⟩
  rw [show z-x=F*(u-v) by rw [Nat.mul_sub]; omega]
  exact mul_dvd_mul (dvd_refl _) hdv

end Stage98
