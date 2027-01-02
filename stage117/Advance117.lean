import Row117
import ShiftAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem advance117 {u v A L p b d : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hne : u≠v) (hu4 : u≠4*v) (hA : 0<A)
    (hp : p.Prime) (hpa : p∣A) (hpL : ¬p∣L) (hL : supported114 A L)
    (hd : 4*b≤d) (hvld : valid117 u v A b) (hdm : pool114 u v∣L*p^d)
    (hf : anchors116 u v f) (hr : rooted116 u v f (L*p^d)) :
    rooted116 u v f (L*p^(d+1)) := by
  obtain ⟨z,hl,hz⟩ := hr
  have hm := Nat.mul_pos hL.1 (pow_pos hp.pos d)
  have hn := Nat.mul_pos hL.1 (pow_pos hp.pos (d+1))
  have hd' := hdm.trans (Nat.mul_dvd_mul (dvd_refl L) (pow_dvd_pow p (Nat.le_succ d)))
  have hb := hvld.2.1
  obtain ⟨n,hns⟩ := values116 hm hdm hl
  obtain ⟨w,hw,hh⟩ := shiftAnchor117 hu hv hne hu4 hp hvld.1 hb hpL hd hl
  have H (i : Fin 3) :
      screen114 (base114 u v i.val) (L*p^(d+1)) (target114 w u v i.val) ∧
      ∀ a : ℕ, (f i).val^a ∣ L*p^(d+1) → (f i).val^a ∣ target114 w u v i.val := by
    have hi : i.val≤2 := by omega
    obtain ⟨hq,hqb⟩ := hf.2 i
    have hqP := hqb.trans (baseDvd114 _ _ _)
    obtain ⟨h0,h1⟩ := hh _ hi
    have ht := row117 hA hL hpL hp hq hqb hb hd (hvld.2.2 _ hp hpa _ hq hqP)
      (hns _ hi).1 (hz i) (hns _ hi).2 (project114 hv hw).2 h0
      (fun he hu' => by rw [h1 he hu'])
    exact ⟨(exactScreen114 hn (fun _ _ h => h.trans ((baseDvd114 _ _ _).trans hd'))).mpr ht.1,
      ht.2⟩
  have hp' (e : ℕ) (he : 0<e) (q : ℕ) (hq : q.Prime) (h : q∣L*p^(d+1)) :
      q∣L*p^e :=
    (hq.dvd_mul.mp h).elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right (dvd_pow (hq.dvd_of_dvd_pow h) he.ne') _)
  exact ⟨w,changeLayer116 hn hd' hv (hp' d (by omega)) (hp' b hb) hw hl
    (fun i hi => (H ⟨i,by omega⟩).1),fun i => (H i).2⟩

end Stage117
