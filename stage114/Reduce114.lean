import Image114

/-! No unit assumption on the initial residue. Every prime of B must
occur in M, but B need not divide M. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

def screen114 (B M t : ℕ) : Prop :=
  let g := t.gcd M
  supported114 B g ∧ ∃ w ∈ image114 (M/g) g, (w : ZMod (M/g))=↑(t/g)

theorem exactScreen114 {B M t : ℕ} (hM : 0<M)
    (hB : ∀ p : ℕ, p.Prime → p∣B → p∣M) :
    screen114 B M t ↔ ∃ n : ℕ, supported114 B n ∧ n ≡ t [MOD M] := by
  let g := t.gcd M
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hM
  have hgt : g∣t := Nat.gcd_dvd_left _ _
  have hgM : g∣M := Nat.gcd_dvd_right _ _
  have hm : 0<M/g := Nat.div_pos (Nat.le_of_dvd hM hgM) hg
  constructor
  · rintro ⟨hb,w,hw,ew⟩
    obtain ⟨a,ha,_,ea⟩ := fromImage114 hm hw
    have hh := (ZMod.natCast_eq_natCast_iff a (t/g) (M/g)).mp (ea.symm.trans ew)
    refine ⟨g*a,⟨Nat.mul_pos hg ha.1,?_⟩,?_⟩
    · intro p hp h
      exact hb.2 p hp ((hp.dvd_mul.mp h).elim id (ha.2 p hp))
    have hh' := hh.mul_left' g
    rwa [Nat.mul_div_cancel' hgt,Nat.mul_div_cancel' hgM] at hh'
  rintro ⟨n,hs,hn⟩
  have he : n.gcd M=g := hn.gcd_eq
  have hgn : g∣n := he ▸ Nat.gcd_dvd_left _ _
  have hc : (n/g).Coprime (M/g) := by
    rw [←he]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hM)
  have hs' : supported114 g (n/g) := by
    refine ⟨Nat.div_pos (Nat.le_of_dvd hs.1 hgn) hg,?_⟩
    intro p hp h
    have hpn := h.trans (Nat.div_dvd_of_dvd hgn)
    rw [←he]
    exact Nat.dvd_gcd hpn (hB p hp (hs.2 p hp hpn))
  obtain ⟨w,hw,ew⟩ := intoImage114 hs' hc
  have hh : n/g ≡ t/g [MOD M/g] := by
    apply Nat.ModEq.mul_left_cancel' hg.ne'
    rwa [Nat.mul_div_cancel' hgt,Nat.mul_div_cancel' hgM,Nat.mul_div_cancel' hgn]
  exact ⟨⟨hg,fun p hp h => hs.2 p hp (h.trans hgn)⟩,w,hw,
    ew.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hh)⟩

end Stage114
