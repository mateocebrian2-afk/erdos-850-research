import Cross111

/-! A single slope for all the primes of B / gcd(B,K), with no restriction
on the powers of 3 in the step or the lower center. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem ratio111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let N := B/(B.gcd K)
    ∃ q : ℕ, q.Prime ∧ q∣N ∧ 3*(x+1).factorization q<N.factorization q ∧
      (∀ p : ℕ, p.Prime → p∣N →
        p∣x+1 ∧ K.factorization p=2*(x+1).factorization p ∧ (p=3 ↔ q=3) ∧
        N.factorization p*(x+1).factorization q=N.factorization q*(x+1).factorization p) := by
  obtain ⟨B,hb,hB,he,hpr⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  have hbe : (y+1)/(x+1)=B := by rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  rw [hbe]
  dsimp only
  let N := B/(B.gcd K)
  obtain ⟨hj,_,hc,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨s,hjs,heq⟩ : ∃ s : ℕ, J=K+s ∧ s*B+K=J*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h] at he
      exact ⟨1,h',by linarith only [he,h']⟩
    rw [h] at he
    exact ⟨2,h',by omega⟩
  have hnB : N∣B := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left B K)
  have hnpos : 0<N := Nat.div_pos (Nat.gcd_le_left K (by omega)) (Nat.gcd_pos_of_pos_left K (by omega))
  have hv (p : ℕ) : N.factorization p=B.factorization p-K.factorization p := by
    unfold N
    rw [Nat.factorization_div (Nat.gcd_dvd_left B K),Finsupp.tsub_apply,
      Nat.factorization_gcd (by omega) hk.ne',Finsupp.inf_apply]
    omega
  have hpk (p : ℕ) (hp : p.Prime) (hpb : p∣B) : p∣K := by
    have h := dvd_mul_of_dvd_right (dvd_pow (hpr p hp hpb) (by decide : 2≠0)) J
    rw [←heq] at h
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hpb _)).mp h
  have dataP (p : ℕ) (hp : p.Prime) (hpn : p∣N) :
      p∣x+1 ∧ p∣K ∧ K.factorization p=2*(x+1).factorization p ∧
      K.factorization p<B.factorization p := by
    have h := hp.factorization_pos_of_dvd hnpos.ne' hpn
    rw [hv] at h
    have hpd := hpk p hp (hpn.trans hnB)
    exact ⟨hpr p hp (hpn.trans hnB),hpd,
      (balance111 (by omega) (by omega) (by omega) hk hc hjs heq hp hpd).2 (by omega),by omega⟩
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hdq := hq.2.2
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hdq
  have hqb := (hq.1.dvd_iff_one_le_factorization (by omega : B≠0)).mpr (by omega)
  have hqk := hpk q hq.1 hqb
  have hqgt : K.factorization q<B.factorization q := by
    have := (balance111 (by omega) (by omega) (by omega) hk hc hjs heq hq.1 hqk).1
    omega
  have hqn : q∣N := (hq.1.dvd_iff_one_le_factorization hnpos.ne').mpr (by rw [hv];omega)
  obtain ⟨_,_,hkq,_⟩ := dataP q hq.1 hqn
  refine ⟨q,hq.1,hqn,?_,?_⟩
  · change 3*(x+1).factorization q<N.factorization q
    rw [hv]
    omega
  intro p hp hpn
  obtain ⟨hpx,hpd,hkp,hpgt⟩ := dataP p hp hpn
  have notMix (r l : ℕ) (hr : r.Prime) (hl : l.Prime) (hrn : r∣N) (hln : l∣N)
      (hr3 : r=3) : l=3 := by
    subst r
    obtain ⟨h3,_,hk3,hlt⟩ := dataP 3 hr hrn
    obtain ⟨_,hlk,_,hlgt⟩ := dataP l hl hln
    have h9 : 9∣K := by
      have := hr.factorization_pos_of_dvd (by omega : x+1≠0) h3
      exact (hr.pow_dvd_iff_le_factorization (k:=2) hk.ne').mpr (by omega)
    have hsg := (signs111 hx hxy hs hd ht hred hn (cross111 hx hxy hs hd ht hred h3 h9 hn)).2
    rw [hbe] at hsg
    by_contra h3l
    rcases hsg with ⟨_,h⟩|⟨h,_⟩
    · exact (h l hl hlk h3l).not_ge hlgt.le
    omega
  have iff3 := Iff.intro (notMix p q hp hq.1 hpn hqn) (notMix q p hq.1 hp hqn hpn)
  refine ⟨hpx,hkp,iff3,?_⟩
  by_cases hp3 : p=3
  · rw [iff3.mp hp3,hp3]
  have hdet : B.factorization p*K.factorization q=B.factorization q*K.factorization p := by
    by_contra hne
    apply hn
    intro i j k l m n r s u v w z h
    apply minorSymbol107 hx hxy hs hd ht hred hp hq.1 hpd hqk hp3 (mt iff3.mpr hp3) _ h
    rwa [hbe]
  change N.factorization p*(x+1).factorization q=N.factorization q*(x+1).factorization p
  have h1 : B.factorization p=N.factorization p+2*(x+1).factorization p := by rw [hv];omega
  have h2 : B.factorization q=N.factorization q+2*(x+1).factorization q := by rw [hv];omega
  rw [hkq,hkp,h1,h2] at hdet
  linarith only [hdet]

end Stage111
