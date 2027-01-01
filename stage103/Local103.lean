import Growth103

/-! A rejection test involving only two positions. The local
multiplicative independence needs only the inclusion from above. -/
namespace Stage103
open Stage98 Stage95 Stage96
set_option maxHeartbeats 1500000

theorem upperRightRank103 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y ∣ y-x) {r s : ℕ} (hr : 0<r) (hsp : 0<s) :
    (x+2)^r ≠ (y+2)^s := by
  intro h
  have hd := (upperInclusion95 hxy).mpr hu
  have hg := Nat.gcd_pos_of_pos_left s hr
  have ha := Nat.div_pos (Nat.gcd_le_left s hr) hg
  have hb := Nat.div_pos (Nat.gcd_le_right r hsp) hg
  have he : (x+2)^(r/Nat.gcd r s)=(y+2)^(s/Nat.gcd r s) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left r s),
      Nat.div_mul_cancel (Nat.gcd_dvd_right r s),h]
  obtain ⟨p,hp,ex,ey⟩ := commBase98 (by omega) (by omega) ha hb
    (Nat.coprime_div_gcd_div_gcd hg) he
  have hab := (Nat.pow_lt_pow_iff_right hp).mp
    (show p^(s/Nat.gcd r s)<p^(r/Nat.gcd r s) by omega)
  have hc : contained98 (p^(r/Nat.gcd r s)-1) (p^(s/Nat.gcd r s)-1) := by
    rw [←ex,←ey,show x+2-1=x+1 by omega,show y+2-1=y+1 by omega]
    exact hd 1 (by decide)
  have hs : y+2=(x+2)^2 := by
    rw [ey,squareIndex98 hp hb hab hc,mul_comm 2,pow_mul,←ex]
  have hy : y=x*(x+4)+2 := by nlinarith
  obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
  have hqx : q∣x := hd 0 (by decide) q hq hqy
  rw [hy] at hqy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    ((Nat.dvd_add_right (dvd_mul_of_dvd_left hqx _)).mp hqy)
  have hv : y+1=(x+1)*(x+3) := by nlinarith
  obtain ⟨w,hw,hw'⟩ := Nat.exists_prime_and_dvd (show x+3≠1 by omega)
  have h1 := hd 1 (by decide) w hw (by rw [hv]; exact dvd_mul_of_dvd_right hw' _)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp
    ((Nat.dvd_add_right h1).mp hw')
  omega

theorem localEscape103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y ∣ y-x) (hr : 0<r)
    (hc : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ (y+1).factorization p)
    (hb : ∀ p : ℕ, p.Prime → p∣y+2 →
      n*(x+2).factorization p ≤ r*(y+2).factorization p ∧
      r*(y+2).factorization p ≤ (n+3)*(x+2).factorization p) :
    ∃ i p : ℕ, (i=1 ∨ i=2) ∧ p∣x+i ∧ ¬p∣y+i ∧ Escape96 x y p := by
  by_contra hn
  have hd {i p : ℕ} (hi : i=1 ∨ i=2) (hp : p.Prime) (he : p∣x+i) : p∣y+i := by
    by_contra hv
    exact hn ⟨i,p,hi,he,hv,siteEscape96 hxy (by omega) hp he hv⟩
  have h1 : x+1 ∣ y+1 := by
    by_contra h
    obtain ⟨p,hp,he,hj⟩ := witness103 (by omega : 0<x+1) (by omega : 0<y+1)
      (show ¬(x+1)^1 ∣ (y+1)^1 by simpa)
    rw [one_mul,one_mul] at hj
    exact (hc p hp (hd (Or.inl rfl) hp he)).not_gt hj
  have h2 : (x+2)^n ∣ (y+2)^r := by
    by_contra h
    obtain ⟨p,hp,he,hj⟩ := witness103 (by omega) (by omega) h
    exact (hb p hp (hd (Or.inr rfl) hp he)).1.not_gt hj
  have h3 : (y+2)^r ∣ (x+2)^(n+3) := by
    by_contra h
    obtain ⟨p,hp,he,hj⟩ := witness103 (by omega) (by omega) h
    exact (hb p hp he).2.not_gt hj
  have hi := nextLoss103 (by omega : 0<x+1) (by omega : x+1<y+1)
    (fun _ _ h h' => upperRightRank103 hx hxy hu h h') hr h2
  have ht := (hi.2 h3).1
  rw [loss103,Nat.gcd_eq_left h1,Nat.div_self (by omega)] at ht
  omega

/-- No hypothesis on prime supports, no bound on either start, and
no restrictions on the exponents apart from positivity of r. -/
theorem absoluteBand103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r)
    (hl : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r)
    (hu : ∀ i : ℕ, i≤2 → (y+i)^r ∣ (x+i)^(n+3)) : False := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · apply noCube103 hx hxy
    intro i hi
    exact (dvd_pow_self _ hr.ne').trans (hu i hi)
  have hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i) := by
    intro i hi p hp
    constructor
    · intro hd
      exact hp.dvd_of_dvd_pow ((hd.trans (dvd_pow_self _ hn.ne')).trans (hl i hi))
    intro hd
    exact hp.dvd_of_dvd_pow ((hd.trans (dvd_pow_self _ hr.ne')).trans (hu i hi))
  exact noBand103 hx hxy hs hr hl hu

/-- Every pair with the upper radical condition has a strict increase
by a factor greater than three, whether or not a lower prime is missing. -/
theorem upperJump103 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hu : upperRad95 y ∣ y-x) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
        3*(x+i).factorization p < (y+i).factorization p := by
  by_contra hn
  apply noCube103 hx hxy
  intro i hi
  by_contra h
  obtain ⟨p,hp,hd,hj⟩ := witness103 (by omega : 0<y+i) (by omega : 0<x+i)
    (show ¬(y+i)^1 ∣ (x+i)^3 by simpa)
  rw [one_mul] at hj
  exact hn ⟨i,p,hi,hp,(upperInclusion95 hxy).mpr hu i hi p hp hd,hj⟩
end Stage103
