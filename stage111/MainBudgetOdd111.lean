import PeriodBudgetOdd111
import ExternalFixed107
import MainOdd108

/-! A necessary divisor of the center exponent and a conditional upper bound
in terms of the two unchanged parts. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem divisorBudgetOdd111 {p q a b : ℕ} (hq : 1<q) (hb : 0<b)
    (hp : p.Prime) (hp2 : p≠2) (he : p∣q^a+3) (hu : p∣q^b-1) :
    1<b.gcd (p-1) ∧ p∣q^(b.gcd (p-1))-1 ∧ b.minFac<p ∧
    (b.Prime → b∣p-1) := by
  have hqb := Nat.one_lt_pow hb.ne' hq
  have hc : q.Coprime p :=
    Nat.Coprime.of_dvd_right hu (Nat.Coprime.of_dvd_left (dvd_pow_self _ hb.ne')
      ((Nat.coprime_self_sub_right hqb.le).mpr (Nat.coprime_one_right _)))
  have ht := (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<q))).mp
    (Nat.ModEq.pow_totient hc).symm
  rw [Nat.totient_prime hp] at ht
  have hv : p∣q^(b.gcd (p-1))-1 := by
    rw [←Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hu ht
  have hd : 1<b.gcd (p-1) := by
    by_contra hn
    have := Nat.gcd_pos_of_pos_left (p-1) hb
    rw [show b.gcd (p-1)=1 by omega,pow_one] at hv
    have ht' := hv.trans (show q-1∣q^a-1 by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd a))
    have hh := Nat.dvd_sub he ht'
    have hh' : 1≤q^a := Nat.pow_pos (by omega)
    rw [show q^a+3-(q^a-1)=2^2 by omega] at hh
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hh))
  have hl := Nat.minFac_le_of_dvd hd (Nat.gcd_dvd_left b (p-1))
  have hp1 := hp.one_lt
  have hg := Nat.gcd_le_right b (show 0<p-1 by omega)
  refine ⟨hd,hv,by omega,fun h => ?_⟩
  rcases (Nat.dvd_prime h).mp (Nat.gcd_dvd_left b (p-1)) with hh|hh
  · omega
  exact hh ▸ Nat.gcd_dvd_right b (p-1)

private theorem extractBudgetOdd111 {x y T B : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hB : y+1=(x+1)*B) (hr : T%48=3) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣T+1 ∧ p∣B-1 ∧ 20*p≤T+1 := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨s,r,l,hsp,hrp,hlp,hsr,hls,hlr,hs',hr',hh⟩ :=
    thirdStepFixed107 hx hxy hs hd ht
  have h1 : 1<B := Nat.lt_of_mul_lt_mul_left (show (x+1)*1<(x+1)*B by omega)
  have he : ∃ p t : ℕ, p.Prime ∧ p≠2 ∧ t.Prime ∧ t≠2 ∧ p*t∣T+1 ∧ p∣B-1 := by
    by_cases h : s=2
    · have hdy : r∣y+2 := hr'.trans (Nat.div_dvd_of_dvd (hm 2 (by decide)))
      have hdx := (hs 2 (by decide) r hrp).mpr hdy
      have hh' := Nat.dvd_sub (dvd_mul_of_dvd_left hdx B) hdy
      rw [show (x+2)*B-(y+2)=B-1 by rw [show (x+2)*B=(x+1)*B+B by ring];omega] at hh'
      exact ⟨r,l,hrp,by omega,hlp,by omega,
        (mul_dvd_mul_right (dvd_mul_left r s) l).trans hh,hh'⟩
    have hdy : s∣y := hs'.trans (Nat.div_dvd_of_dvd (hm 0 (by decide)))
    have hdx : s∣x := (hs 0 (by decide) s hsp).mpr hdy
    have hh' := Nat.dvd_sub hdy (dvd_mul_of_dvd_left hdx B)
    rw [show y-x*B=B-1 by rw [show (x+1)*B=x*B+B by ring] at hB;omega] at hh'
    by_cases h' : r=2
    · exact ⟨s,l,hsp,h,hlp,by omega,(mul_dvd_mul_right (dvd_mul_right s r) l).trans hh,hh'⟩
    exact ⟨s,r,hsp,h,hrp,h',(dvd_mul_right _ _).trans hh,hh'⟩
  obtain ⟨p,t,hp,hp2,hp',ht2,hpt,hb⟩ := he
  have hcop := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_left
    ((Nat.coprime_primes hp' Nat.prime_two).mpr ht2)
  have hv : p*t*4∣T+1 := (hcop.pow_right 2).mul_dvd_of_dvd_of_dvd hpt (by omega)
  have h5 : 5≤t := by
    have h3 := (dvd_mul_left t p).trans hpt
    have htp := hp'.two_le
    by_contra hn
    have h : t=3 ∨ t=4 := by omega
    rcases h with rfl|rfl
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hp'
  refine ⟨p,hp,hp2,(dvd_mul_right _ _).trans hpt,hb,?_⟩
  have hh' := Nat.le_of_dvd (by omega : 0<T+1) hv
  nlinarith

theorem mainBudgetOdd111 {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    ∃ q a b p : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ (y+1)/(x+1)=q^b ∧
      p.Prime ∧ p≠2 ∧ p∣T+1 ∧ 20*p≤T+1 ∧
      1<b.gcd (p-1) ∧ p∣q^(b.gcd (p-1))-1 ∧ 40*b.minFac<T+1 ∧
      (b.Prime → b∣p-1 ∧ 40*b<T+1) ∧
      ∀ l r : ℕ, fixedOdd111 (T+1) x ≤ q^l → fixedOdd111 (T+1) (x+2) ≤ q^r →
        (b-(2*a+4*l)) * (b-(2*a+4*r)) ≤ 128*(T+1) := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨B,hb,hB,he,_⟩ := central107 hx hxy hs hm ht
  have heq : 2*B+K=(K+2)*(x+1)^2 := by rw [hT] at he;omega
  have hk : 0<K := by omega
  have hkb : K<B := by
    have := Nat.mul_le_mul_left (K+2) (show 4≤(x+1)^2 by nlinarith)
    omega
  have hh : ∃ q a b : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ B=q^b := by
    rcases hc with ⟨h3,hn⟩|⟨p,a,hp,ha,hk'⟩
    · rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hn
      exact rankOdd108 hx hxy hs hd ht hT ho h3 hB hn
    obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
    obtain ⟨_,_,_,b,_,hB'⟩ := oddCenter107 hx hxy hs hm ht ho hq hp ha (by rwa [←hk'])
    have hbb := Nat.mul_left_cancel (show 0<x+1 by omega) (hB.symm.trans hB')
    exact ⟨p,a,b,hp.one_lt,ha,(Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rwa [←hk',←hbb]),hk',hbb⟩
  obtain ⟨q,a,b,hq,ha,hab,hk',rfl⟩ := hh
  obtain ⟨⟨w,Z,hw,hz,hcop,_⟩,hp⟩ := splitOdd108 hq ha hab hk' (by omega) heq
  have h48 := modulusOdd108 hw hp
  obtain ⟨p,hpr,hp2,hpe,hpu,hp20⟩ := extractBudgetOdd111 hx hxy hs hd ht hB (by omega)
  obtain ⟨hg,hp',_,hprime⟩ := divisorBudgetOdd111 (a:=a) hq (by omega) hpr hp2
    (by rw [show q^a+3=T+1 by omega];exact hpe) hpu
  have hp5 : 5≤p := by
    have := hpr.two_le
    by_contra hn
    have h : p=3 ∨ p=4 := by omega
    rcases h with rfl|rfl
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hpr
  have hm' : 2*b.minFac<p := by
    by_cases h2 : 2∣b
    · have := Nat.minFac_le_of_dvd (by decide : 2≤2) h2
      omega
    have hgg := Nat.gcd_dvd_left b (p-1)
    have hodd : ¬2∣b.gcd (p-1) := fun h => h2 (h.trans hgg)
    have hpodd := hpr.eq_two_or_odd.resolve_left hp2
    have hc' := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : b.gcd (p-1)%2=1))
    have hh := Nat.le_of_dvd (show 0<p-1 by omega)
      (hc'.mul_dvd_of_dvd_of_dvd (show 2∣p-1 by omega)
        (Nat.gcd_dvd_right b (p-1)))
    have := Nat.minFac_le_of_dvd hg hgg
    omega
  refine ⟨q,a,b,p,hq,ha,hab,hk',?_,hpr,hp2,hpe,hp20,hg,hp',by omega,?_,?_⟩
  · rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  · intro h
    rw [h.minFac_eq] at hm'
    exact ⟨hprime h,by omega⟩
  rw [show T+1=q^a+3 by omega]
  have := Nat.one_lt_pow ha.ne' hq
  rw [hk'] at heq
  exact exponentBudgetOdd111 hq (by omega) (by omega) hx heq (by omega)

end Stage111
