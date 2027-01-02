import Main117

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def kernel118 (M t a : ℕ) :=
  supported114 (t.gcd M) a ∧ a ≡ 1 [MOD M/(t.gcd M)]

def rep118 (B M t n : ℕ) := supported114 B n ∧ n ≡ t [MOD M]

theorem split118 {B M t n : ℕ} (hm : 0<M) (hd : B∣M) (hn : rep118 B M t n) :
    let g := t.gcd M
    g∣n ∧ supported114 g (n/g) ∧ (n/g).Coprime (M/g) ∧ n/g ≡ t/g [MOD M/g] := by
  intro g
  have he : n.gcd M=g := hn.2.gcd_eq
  have hgn : g∣n := he ▸ Nat.gcd_dvd_left _ _
  have hg := Nat.gcd_pos_of_pos_right t hm
  refine ⟨hgn,⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hgn) hg,?_⟩,?_,?_⟩
  · intro p hp h
    have hpn := h.trans (Nat.div_dvd_of_dvd hgn)
    rw [←he]
    exact Nat.dvd_gcd hpn ((hn.1.2 p hp hpn).trans hd)
  · rw [←he]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hm)
  apply Nat.ModEq.mul_left_cancel' hg.ne'
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),Nat.mul_div_cancel' hgn,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact hn.2

theorem mult118 {B M t n a : ℕ} (hn : rep118 B M t n) (ha : kernel118 M t a) :
    rep118 B M t (n*a) := by
  have hd : t.gcd M∣n := by rw [←hn.2.gcd_eq];exact Nat.gcd_dvd_left _ _
  refine ⟨⟨Nat.mul_pos hn.1.1 ha.1.1,fun p hp h =>
    hn.1.2 p hp ((hp.dvd_mul.mp h).elim id (fun e => (ha.1.2 p hp e).trans hd))⟩,?_⟩
  have hh := ha.2.mul_left' (t.gcd M)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),mul_one] at hh
  apply Nat.ModEq.trans _ hn.2
  obtain ⟨c,hc⟩ := hd
  rw [hc,mul_comm _ c,mul_assoc]
  exact hh.mul_left c

theorem fiber118 {B M t n r C : ℕ} (hm : 0<M) (hd : B∣M)
    (hC : 0<C) (hc : M.Coprime C) (hn : rep118 B M t n) :
    (∃ w, rep118 B M t w ∧ w ≡ r [MOD C]) ↔
      ∃ a, kernel118 M t a ∧ n*a ≡ r [MOD C] := by
  refine ⟨?_,fun ⟨a,ha,he⟩ => ⟨_,mult118 hn ha,he⟩⟩
  rintro ⟨w,hw,he⟩
  let g := t.gcd M
  let L := M/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hm
  have hL : 0<L := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)) hg
  obtain ⟨hgn,hn',hnL,hnt⟩ := split118 hm hd hn
  obtain ⟨hgw,hw',_,hwt⟩ := split118 hm hd hw
  have hnC : (n/g).Coprime C := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpc
    apply hp.not_dvd_one
    rw [←hc.gcd_eq_one]
    exact Nat.dvd_gcd ((hn'.2 p hp hpn).trans (Nat.gcd_dvd_right _ _)) hpc
  let k := (L*C).totient-1
  have hi : n/g*(n/g)^k ≡ 1 [MOD L*C] := by
    rw [←pow_succ',show k+1=(L*C).totient from
      Nat.sub_add_cancel (Nat.totient_pos.mpr (Nat.mul_pos hL hC))]
    exact Nat.ModEq.pow_totient (hnL.mul_right hnC)
  refine ⟨w/g*(n/g)^k,⟨⟨Nat.mul_pos hw'.1 (pow_pos hn'.1 _),?_⟩,?_⟩,?_⟩
  · intro p hp h
    exact (hp.dvd_mul.mp h).elim (hw'.2 p hp) (fun d => hn'.2 p hp (hp.dvd_of_dvd_pow d))
  · exact ((hwt.trans hnt.symm).mul_right _).trans (hi.of_dvd (dvd_mul_right _ _))
  apply Nat.ModEq.trans _ he
  have hh := (hi.of_dvd (dvd_mul_left C L)).mul_left (w/g)
  rw [mul_one] at hh
  have ht := hh.mul_left g
  rw [Nat.mul_div_cancel' hgw,show g*(w/g*(n/g*(n/g)^k))=g*(n/g)*(w/g*(n/g)^k) by ring,
    Nat.mul_div_cancel' hgn] at ht
  exact ht

end Stage118
