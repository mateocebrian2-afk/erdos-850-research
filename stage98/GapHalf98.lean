import GapRank98

/-! Independence survives division by two at both even endpoints. -/
namespace Stage98
set_option maxHeartbeats 1500000

private theorem leftHalf {x y w z p a b : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (ex : x=2*w) (ey : y=2*z) (hp : 1<p) (ha : 0<a)
    (hc : Nat.Coprime a b) (ew : w=p^a) (ez : z=p^b) : False := by
  have hw : 1<w := by rw [ew]; exact Nat.one_lt_pow ha.ne' hp
  have hab := (Nat.pow_lt_pow_iff_right hp).mp (show p^a<p^b by omega)
  have he2 : contained98 (z+1) (w+1) := by
    intro q hq hd
    by_cases h : q=2
    · subst q
      have hp2 : ¬2∣p := by
        intro h
        have h2 := dvd_pow h (show b≠0 by omega)
        omega
      have hpo : ¬2∣p^a := fun h => hp2 (Nat.prime_two.dvd_of_dvd_pow h)
      omega
    have hu := (hs 2 (by decide) q hq).mpr
      (by rw [show y+2=2*(z+1) by omega]; exact dvd_mul_of_dvd_right hd _)
    rw [show x+2=2*(w+1) by omega] at hu
    exact (hq.dvd_mul.mp hu).resolve_left (fun h' =>
      h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h'))
  have hsup : contained98 (p^b+1) (p^2-1) := by
    intro q hq hd
    rw [←ez] at hd
    have ha' := (he2 q hq hd).trans (sqDv98 hw)
    have hb' := hd.trans (sqDv98 (by omega))
    rw [ew,←pow_mul,mul_comm a 2,pow_mul] at ha'
    rw [ez,←pow_mul,mul_comm b 2,pow_mul] at hb'
    have hh := Nat.dvd_gcd ha' hb'
    rw [Nat.pow_sub_one_gcd_pow_sub_one,hc.gcd_eq_one,pow_one] at hh
    exact hh
  rcases plusBound98 hp (by omega : 1<b) hsup with hb|⟨hb,rfl⟩
  · have hh (q : ℕ) (hq : q.Prime) (hd : q∣x+2) : q=2 := by
      have hy := (hs 2 (by decide) q hq).mp hd
      rw [show y+2=2*(z+1) by omega,ez] at hy
      rcases hq.dvd_mul.mp hy with ht|ht
      · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
      have ht' := hsup q hq ht
      rw [hb] at ht
      have hd' := Nat.dvd_sub ht ht'
      rw [show p^2+1-(p^2-1)=2 by have := Nat.one_lt_pow (by decide : 2≠0) hp; omega] at hd'
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd'
    obtain ⟨r,s,hr,hs',hne,hr',hs''⟩ := twoPrimes98 hx hxy hs (by decide : 2≤2)
    exact hne ((hh r hr hr').trans (hh s hs' hs'').symm)
  exact noBase98 hx hxy hs (by decide : 0≤2) hp (by omega : 0<a+1)
    (by rw [pow_succ',←ew]; omega)
    (by rw [pow_succ' 2 b,←ez]; omega : y+0=2^(b+1))

private theorem rightHalf {x y w z p a b : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (ex : x+2=2*w) (ey : y+2=2*z) (hp : 1<p) (ha : 0<a)
    (ew : w=p^a) (ez : z=p^b) : False := by
  have hab := (Nat.pow_lt_pow_iff_right hp).mp (show p^a<p^b by omega)
  have he2 : contained98 (p^b-1) (p^a-1) := by
    rw [←ew,←ez]
    intro q hq hd
    by_cases h : q=2
    · subst q
      have hp2 : ¬2∣p := by
        intro h
        have h2 := dvd_pow h (show b≠0 by omega)
        omega
      have hpo : ¬2∣p^a := fun h => hp2 (Nat.prime_two.dvd_of_dvd_pow h)
      omega
    have hu := (hs 0 (by decide) q hq).mpr
      (by rw [show y+0=2*(z-1) by omega]; exact dvd_mul_of_dvd_right hd _)
    rw [show x+0=2*(w-1) by omega] at hu
    exact (hq.dvd_mul.mp hu).resolve_left (fun h' =>
      h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h'))
  have hb := squareIndex98 hp ha hab he2
  rw [hb,mul_comm 2 a,pow_mul,←ew] at ez
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show x+1≠1 by omega)
  have hy := (hs 1 (by decide) q hq).mp hq'
  have hu := Nat.dvd_sub (dvd_mul_of_dvd_left hq' (2*w+1)) (dvd_mul_of_dvd_right hy 2)
  have he : (x+1)*(2*w+1)=2*(y+1)+1 := by nlinarith
  rw [he,Nat.add_sub_cancel_left] at hu
  exact hq.not_dvd_one hu


/-- Both even endpoints remain independent after division by 2.
In particular, no congruence modulo 4 is required here. -/
theorem rankHalf98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i : ℕ} (hi : i=0 ∨ i=2) (he : 2∣x+i)
    {r s : ℕ} (hr : 0<r) (hsp : 0<s) :
    ((x+i)/2)^r ≠ ((y+i)/2)^s := by
  intro h
  have he' := (hs i (by omega) 2 Nat.prime_two).mp he
  have hg := Nat.gcd_pos_of_pos_left s hr
  have ha := Nat.div_pos (Nat.gcd_le_left s hr) hg
  have hb := Nat.div_pos (Nat.gcd_le_right r hsp) hg
  have hm : ((x+i)/2)^(r/Nat.gcd r s)=((y+i)/2)^(s/Nat.gcd r s) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left r s),
      Nat.div_mul_cancel (Nat.gcd_dvd_right r s),h]
  obtain ⟨p,hp,ex,ey⟩ := commBase98 (by omega) (by omega) ha hb
    (Nat.coprime_div_gcd_div_gcd hg) hm
  rcases hi with rfl|rfl
  · exact leftHalf hx hxy hs (by omega) (by omega) hp hb
      (Nat.coprime_div_gcd_div_gcd hg).symm ex ey
  exact rightHalf hx hxy hs (by omega) (by omega) hp hb ex ey

private theorem halves {a b : ℕ} (hs : same98 a b) (ha : a%4=2) (hb : b%4=2) :
    same98 (a/2) (b/2) := by
  intro q hq
  by_cases h : q=2
  · subst q
    omega
  have hm (n : ℕ) (hn : n%4=2) : q∣n ↔ q∣n/2 := by
    have hu : n=2*(n/2) := by omega
    conv_lhs => rw [hu]
    exact ⟨fun hd => (hq.dvd_mul.mp hd).resolve_left (fun h' =>
      h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')),fun hd => dvd_mul_of_dvd_right hd _⟩
  rw [←hm a ha,←hm b hb,hs q hq]

/-- At the endpoint with both entries twice an odd number, at least
two distinct odd primes occur, in addition to the shared factor 2. -/
theorem twoOdd98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i : ℕ} (hi : i=0 ∨ i=2) (ha : (x+i)%4=2) (hb : (y+i)%4=2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p≠2 ∧ q≠2 ∧ p∣x+i ∧ q∣x+i := by
  let w := (x+i)/2
  let z := (y+i)/2
  have hw : x+i=2*w := by unfold w; omega
  have hz : y+i=2*z := by unfold z; omega
  have ho : ¬2∣w := by omega
  have hh : same98 w z := halves (hs i (by omega)) ha hb
  obtain ⟨p,hp,hpz⟩ := Nat.exists_prime_and_dvd (show z≠1 by omega)
  have hpw := (hh p hp).mpr hpz
  have hp2 : p≠2 := by intro h; subst p; contradiction
  by_contra! hn
  have hu (q : ℕ) (hq : q.Prime) (hd : q∣w) : q=p := by
    by_contra h
    have hq2 : q≠2 := by intro e; subst q; contradiction
    exact hn p q hp hq (Ne.symm h) hp2 hq2
      (by rw [hw]; exact dvd_mul_of_dvd_right hpw _)
      (by rw [hw]; exact dvd_mul_of_dvd_right hd _)
  have hm := Nat.le_of_dvd (show 0<w by omega) hpw
  have := hp.one_lt
  obtain ⟨a,ha',ea⟩ := pureSupport98 (show 1<w by omega) hu
  obtain ⟨b,hb',eb⟩ := pureSupport98 (show 1<z by omega)
    (fun q hq hd => hu q hq ((hh q hq).mpr hd))
  apply rankHalf98 hx hxy hs hi (by omega) hb' ha'
  change w^b=z^a
  rw [ea,eb,←pow_mul,←pow_mul,mul_comm a b]


/-- For every specified prime in the support, another one witnesses a
nonzero two-by-two minor of the valuation matrix. -/
theorem rankMinor98 {w z : ℕ} (hw : 0<w) (hz : 0<z) (hs : same98 w z)
    (hr : ∀ a b : ℕ, 0<a → 0<b → w^a≠z^b)
    {p : ℕ} (hp : p.Prime) (hd : p∣w) :
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣w ∧
      z.factorization p*w.factorization q ≠ w.factorization p*z.factorization q := by
  by_contra! h
  apply hr (z.factorization p) (w.factorization p)
    (hp.factorization_pos_of_dvd hz.ne' ((hs p hp).mp hd))
    (hp.factorization_pos_of_dvd hw.ne' hd)
  apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
  rw [Nat.factorization_pow,Nat.factorization_pow]
  intro q
  simp only [Finsupp.smul_apply,smul_eq_mul]
  by_cases hq : q.Prime
  · by_cases hqp : q=p
    · subst q; exact mul_comm _ _
    by_cases hqw : q∣w
    · exact h q hq hqp hqw
    have hqz : ¬q∣z := fun h' => hqw ((hs q hq).mpr h')
    rw [Nat.factorization_eq_zero_of_not_dvd hqw,Nat.factorization_eq_zero_of_not_dvd hqz,
      mul_zero,mul_zero]
  rw [Nat.factorization_eq_zero_of_not_prime _ hq,Nat.factorization_eq_zero_of_not_prime _ hq,
    mul_zero,mul_zero]

/-- At the endpoint twice odd, the minor can be taken entirely away
from 2, the only prime potentially shared with the other endpoint. -/
theorem oddMinor98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i : ℕ} (hi : i=0 ∨ i=2) (ha : (x+i)%4=2) (hb : (y+i)%4=2)
    {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hd : p∣x+i) :
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q≠2 ∧ q∣x+i ∧
      (y+i).factorization p*(x+i).factorization q ≠
      (x+i).factorization p*(y+i).factorization q := by
  let w := (x+i)/2
  let z := (y+i)/2
  have hw : x+i=2*w := by unfold w; omega
  have hz : y+i=2*z := by unfold z; omega
  have ho : ¬2∣w := by omega
  have hh : same98 w z := halves (hs i (by omega)) ha hb
  have he : p∣w := by
    rw [hw] at hd
    exact (hp.dvd_mul.mp hd).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  obtain ⟨q,hq,hne,hqw,hmin⟩ := rankMinor98 (by omega) (by omega) hh
    (fun _ _ hr hsp => rankHalf98 hx hxy hs hi (by omega) hr hsp) hp he
  have hq2 : q≠2 := by intro h; subst q; contradiction
  refine ⟨q,hq,hne,hq2,by rw [hw]; exact dvd_mul_of_dvd_right hqw _,?_⟩
  have hu (a b r : ℕ) (e : a=2*b) (ha' : 0<a) (hr : r.Prime) (hr2 : r≠2) :
      a.factorization r=b.factorization r := by
    have hn : ¬r∣2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    rw [e,Nat.factorization_mul (by decide : 2≠0) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,zero_add]
  rw [hu _ _ _ hz (by omega) hp hp2,hu _ _ _ hw (by omega) hq hq2,
    hu _ _ _ hw (by omega) hp hp2,hu _ _ _ hz (by omega) hq hq2]
  exact hmin

end Stage98
