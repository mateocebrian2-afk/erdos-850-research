import Base109
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem shape109 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K) (h9 : ¬9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ q a c : ℕ, 1<q ∧ 0<a ∧ a<c ∧ ¬3∣q ∧ K=3*q^a ∧ (y+1)/(x+1)=3*q^c ∧ 5*a<2*c := by
  obtain ⟨B,hb,hB,he,hpr⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  obtain ⟨s,hs',hsb⟩ : ∃ s : ℕ, (s=1 ∨ s=2) ∧ s*B+K=(K+s)*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h,h'] at he
      exact ⟨1,Or.inl rfl,by linarith only [he]⟩
    rw [h,h'] at he
    exact ⟨2,Or.inr rfl,by omega⟩
  obtain ⟨_,p,_,_,_,_,_,hp,_⟩ := noLoss106 hx hxy hs hd
  have hv := hp.2.2
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
  have ha := hp.1.factorization_pos_of_dvd (by omega : x+1≠0) hp.2.1
  have hpk : p^2∣K := by
    have hpb := (hp.1.pow_dvd_iff_le_factorization (by omega : B≠0)).mpr
      (show 2≤B.factorization p by omega)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hpb s)).mp
    rw [hsb]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp.2.1 2) _
  have hp3 : p≠3 := by rintro rfl;exact h9 hpk
  have h9x : 9∣(x+1)^2 := pow_dvd_pow_of_dvd hX 2
  have h9b := dvd_mul_of_dvd_right h9x (K+s)
  rw [←hsb] at h9b
  have hB3 : 3∣B ∧ ¬9∣B := by rcases hs' with rfl|rfl <;> omega
  obtain ⟨b,hb'⟩ := hB3.1
  obtain ⟨k,hk'⟩ := hk3
  have hkb : K<B := by
    have hh' := Nat.mul_le_mul_left t (show 4≤(x+1)^2 by nlinarith)
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have heB : B=(y+1)/(x+1) := by rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  have hsup (l : ℕ) (hl : l.Prime) (hlb : l∣b) : l∣k := by
    have hbl : l∣B := by rw [hb'];exact dvd_mul_of_dvd_right hlb _
    have hlk : l∣K := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hbl s)).mp
      rw [hsb]
      exact dvd_mul_of_dvd_right (dvd_pow (hpr l hl hbl) (by decide)) _
    rw [hk'] at hlk
    apply (hl.dvd_mul.mp hlk).resolve_left
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h
    omega
  obtain ⟨q,a,c,hq,hap,hac,hka,hbc⟩ := strip109 hx hxy hs hd ht hred hk' hb'
    (by omega) (by omega) (by omega) (by omega) heB hsup (by rwa [heB])
  rw [hka] at hk'
  rw [hbc] at hb'
  refine ⟨q,a,c,hq,hap,hac,fun h => ?_,hk',heB.symm.trans hb',?_⟩
  · have := dvd_pow h hap.ne'
    omega
  have hpk' : p∣K := (dvd_pow_self _ (by decide : 2≠0)).trans hpk
  have hvK := (threshold107 hx hxy hs hd ht hred hn hp hp3 hp.1 hpk' hp3).1
  have hz := Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp hp3)
  rw [hk',Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,hz,zero_add,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hvK
  rw [hb',Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,hz,zero_add,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hv
  by_contra! h
  linarith only [hv,hvK,Nat.mul_le_mul_right (q.factorization p) h]
end Stage109
