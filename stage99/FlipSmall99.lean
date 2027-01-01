import FlipParity99

/-! Exclude common indices four and six by factoring a square minus one. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

private theorem residue (p a : ℕ) (hp : p=3 ∨ p=5 ∨ p=7) :
    p^a%8=1 ∨ p^a%8=p := by
  induction a with
  | zero => exact Or.inl (by rw [pow_zero]; decide)
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases hp with rfl|rfl|rfl <;> rcases ih with h|h <;> rw [h] <;> decide

private theorem small {C D W t : ℕ} (ht : t=5 ∨ t=7)
    (hw : 8<W) (hw8 : 8∣W) (hc : C=(W-1)*(W+1)) (hd : D%8=1)
    (hs : same98 C D) (hG : Nat.gcd C D∣3^2*t) : False := by
  have ht' : Nat.Prime t := by rcases ht with rfl|rfl <;> decide
  have supp {p : ℕ} (hp : p.Prime) (hd : p∣C) : p=3 ∨ p=t := by
    have := (Nat.dvd_gcd hd ((hs p hp).mp hd)).trans hG
    rcases hp.dvd_mul.mp this with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    exact .inr ((Nat.prime_dvd_prime_iff_eq hp ht').mp h)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show W-1≠1 by omega)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show W+1≠1 by omega)
  have both {r : ℕ} (hr : r.Prime) (ha : r∣W-1) : r≠q ∧ (r=3 ∨ r=t) := by
    have s := supp hr (by rw [hc]; exact dvd_mul_of_dvd_left ha _)
    refine ⟨?_,s⟩
    rintro rfl
    have := Nat.le_of_dvd (show 0<W+1-(W-1) by omega) (Nat.dvd_sub hq' ha)
    omega
  have hpq := both hp hp'
  have sq := supp hq (by rw [hc]; exact dvd_mul_of_dvd_right hq' _)
  obtain ⟨k,hk,hk'⟩ := pureSupport98 (show 1<W-1 by omega)
    (p:=p) (fun r hr h => by have := both hr h; omega)
  have := residue p k (by omega)
  have hp7 : p=7 := by omega
  subst p
  have h7 : t=7 := by omega
  subst t
  have hkk : 2≤k := by
    by_contra! h
    rw [show k=1 by omega,pow_one] at hk'
    omega
  have hD : 7∣D := (hs 7 hp).mp (by rw [hc]; exact dvd_mul_of_dvd_left hp' _)
  have h49 : 7^2∣C := by
    rw [hc,hk']
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hkk) _
  obtain ⟨n,hn⟩ := hD
  have he {r : ℕ} (hr : r.Prime) (hh : r∣n) : r=3 := by
    have hh' : r∣D := by rw [hn]; exact dvd_mul_of_dvd_right hh _
    rcases supp hr ((hs r hr).mpr hh') with h|h
    · exact h
    subst r
    have h49' : 7^2∣D := by rw [hn,pow_two]; exact Nat.mul_dvd_mul_left _ hh
    exact ((by decide : ¬7^2∣3^2*7) ((Nat.dvd_gcd h49 h49').trans hG)).elim
  obtain ⟨j,_,hj⟩ := pureSupport98 (show 1<n by omega) (fun _ => he)
  have := residue 3 j (Or.inl rfl)
  omega

theorem flipEight99 {X Y A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (hA2 : Odd A) (hB2 : Odd B) (hc : 0<c)
    (hu : 0<u) (hv : 0<v) (hcd : Nat.Coprime c d)
    (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b) (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d)
    (hs : ∀ i : ℕ, i≤2 → same98 (X+i) (Y+i)) :
    8≤flipIndex99 a b c d u v := by
  obtain ⟨_,ha,hb,_,hu',_⟩ := normalSigns99 hA2 hB2 hu hcd ex ey ex2 ey2 hs
  obtain ⟨he,hf⟩ := normalEquations99 ex ey ex2 ey2
  have hp := flipIndexPos99 hA hB hu hv he hf
  let g := flipIndex99 a b c d u v
  have hg : Nat.gcd (X+1) (Y+1) ∣ 2^g-1 := by
    rw [ex,show Y+1=2*B^d-1 by omega]
    exact (flipOrder99 hA2 hB2 ha hb he hf).2.2
  have h8 : 8∣Y := by
    rw [ey]
    exact dvd_mul_of_dvd_left (show 2^3∣2^(u+1) from pow_dvd_pow _ (by omega)) _
  have hx : 0<X := by rw [ex]; positivity
  have hy : 0<Y := by rw [ey]; positivity
  have h6 := Nat.odd_iff.mp (hA2.pow (n:=a))
  have hne : X≠Y := by omega
  have htwo : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣X+1 ∧ q∣X+1 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact twoPrimes98 hx h hs (by decide : 1≤2)
    obtain ⟨p,q,hp,hq,hne',hp',hq'⟩ := twoPrimes98 hy h
      (fun i hi p hp => (hs i hi p hp).symm) (by decide : 1≤2)
    exact ⟨p,q,hp,hq,hne',(hs 1 (by decide) p hp).mpr hp',(hs 1 (by decide) q hq).mpr hq'⟩
  have hcomp : ¬(2^g-1).Prime := by
    obtain ⟨p,q,hp',hq',hn,hpc,hqc⟩ := htwo
    have H (r : ℕ) (hr : r.Prime) (hd : r∣X+1) :=
      (Nat.dvd_gcd hd ((hs 1 (by decide) r hr).mp hd)).trans hg
    intro ht
    exact hn (((Nat.prime_dvd_prime_iff_eq hp' ht).mp (H p hp' hpc)).trans
      ((Nat.prime_dvd_prime_iff_eq hq' ht).mp (H q hq' hqc)).symm)
  have h1 : g≠1 := by
    intro h
    obtain ⟨p,q,hp',_,_,hpc,_⟩ := htwo
    rw [h] at hg
    exact hp'.not_dvd_one ((Nat.dvd_gcd hpc ((hs 1 (by decide) p hp').mp hpc)).trans hg)
  by_contra! hlt
  have hcases : g=4 ∨ g=6 := by
    change 0<g at hp
    change g<8 at hlt
    have h : ∀ n : Fin 8, 0<n.val → n.val≠1 → ¬(2^n.val-1).Prime → n.val=4 ∨ n.val=6 := by decide
    exact h ⟨g,hlt⟩ hp h1 hcomp
  obtain ⟨_,ho,hc',_,hv',_⟩ := flipParity99 hA2 hB2 hc hu hcd ex ey ex2 ey2 hs
    (show 2∣g by omega)
  obtain ⟨r,hr⟩ := (show 2∣v+1 by have := Nat.odd_iff.mp ho; omega)
  obtain ⟨s,hk⟩ := even_iff_two_dvd.mp hc'
  let W := 2^r*B^s
  have hw : 8∣W := dvd_mul_of_dvd_left (show 2^3∣2^r from pow_dvd_pow _ (by omega)) _
  have hw' : 8<W := by
    have hs' := Nat.one_lt_pow (by omega : s≠0) hB
    have hr' := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤r)
    unfold W
    nlinarith
  have hwc : X+1=(W-1)*(W+1) := by
    have hh : W^2=X+2 := by
      unfold W
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm r,mul_comm s,←hr,←hk,←ex2]
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,←pow_two,hh]
    omega
  rcases hcases with h|h
  · rw [h] at hg
    exact small (t:=5) (Or.inl rfl) hw' hw hwc (by omega) (hs 1 (by decide)) (hg.trans (by decide))
  rw [h] at hg
  exact small (t:=7) (Or.inr rfl) hw' hw hwc (by omega) (hs 1 (by decide)) hg

end Stage99
