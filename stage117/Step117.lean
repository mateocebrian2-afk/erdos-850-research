import Advance117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem four117 {u v : ℕ} {f : triple116 u v}
    (hc : u.Coprime v) (hf : anchors116 u v f) : u≠4*v := by
  intro he
  rw [he,Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_right (dvd_mul_left _ _)] at hc
  subst v
  subst u
  have hh (i : Fin 3) (hi : i.val≠1) : (f i).val=3 := by
    obtain ⟨hp,hd⟩ := hf.2 i
    unfold base114 at hd
    rw [if_neg hi] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show (f i).val ∣ 3^2 from hd))
  have eq : f 0=f 2 := Fin.ext ((hh 0 (by decide)).trans (hh 2 (by decide)).symm)
  exact (by decide : (0 : Fin 3)≠2) (hf.1 eq)

theorem step117 {u v A M p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpa : p∣A)
    (hvld : valid117 u v A b) (hM : supported114 A M) (hm : A^(4*b)∣M)
    (hf : anchors116 u v f) (hr : rooted116 u v f M) :
    rooted116 u v f (M*p) := by
  let L := outside116 M p
  let d := M.factorization p
  have he : L*p^d=M := Nat.div_mul_cancel (Nat.ordProj_dvd M p)
  have hd' : 4*b≤d := (hp.pow_dvd_iff_le_factorization hM.1.ne').mp
    ((pow_dvd_pow_of_dvd hpa _).trans hm)
  have hb := hvld.2.1
  have hdm := hd.trans ((dvd_pow_self _ (by omega : 4*b≠0)).trans hm)
  have hL : supported114 A L := ⟨Nat.ordCompl_pos p hM.1.ne',
    fun q hq h => hM.2 q hq (h.trans (Nat.ordCompl_dvd M p))⟩
  rw [←he] at hr hdm ⊢
  rw [mul_assoc,←pow_succ]
  exact advance117 hu hv hne (four117 hc hf) hA hp hpa (Nat.not_dvd_ordCompl hp hM.1.ne')
    hL hd' hvld hdm hf hr

end Stage117
