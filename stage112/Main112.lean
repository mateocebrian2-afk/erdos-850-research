import Witness112

/-! No assumption on rank, losses of multiplicity, or the sizes of u and v. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem main112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    u≠v ∧ (u-v+(v-u)).gcd (2*u+v) ∣ 3 ∧
    ((∃ k : ℕ, 124≤k ∧ u*k<4*v ∧ (4*v-u*k)*(x+1)^2=k*(v-u) ∧
      4*(x+1)^3=(y+1)*k ∧ (4∣k ∨ 1159≤k)) ∨
     (∃ q a z : ℕ, q.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization q=2*a ∧
      x+1=q^a*z ∧ ¬q∣z ∧ u*z^2+(v-u)/q^(2*a) ≡ (u-v)/q^(2*a) [MOD q^(if q=2 then 3 else 1)] ∧
      q∣num112 x y 1 ∧
      (∀ i : ℕ, i=0 ∨ i=2 → (poly112 x u v i ≡ v [MOD q^a]) ∧
        ¬poly112 x u v i ≡ v [MOD q^(a+1)]) ∧
      (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p≠r ∧ p≠q ∧ r≠q ∧
        p∣num112 x y 0 ∧ r∣num112 x y 2 ∧ p*r∣2*u+v ∧
        (p=3 ∨ r=3 → 9∣2*u+v ∧ ∃ c : ℕ, c^2+4*u*v ≡ u^2 [MOD 729])) ∧
      (∃ l h : ℕ, l.Prime ∧ h.Prime ∧ l∣v*(2*u+v) ∧ h∣v*(2*u+v) ∧
        (l=h → l=2 ∧ 2∣v) ∧ ¬l^(q-1) ≡ 1 [MOD q^(a+1)] ∧
        ¬h^(q-1) ≡ 1 [MOD q^(a+1)]))) := by
  obtain ⟨hne,h⟩ := globalThree112 hx hxy hs hu hv hc he
  refine ⟨hne,gcd112 hc,?_⟩
  rcases h with h|⟨q,a,z,hq,ha,hD,hX,hz,hcon⟩
  · exact Or.inl h
  have hqD : q∣u-v+(v-u) := Nat.dvd_of_factorization_pos (by omega)
  have hquv : ¬q∣u ∧ ¬q∣v := by
    have hh : q∣u ↔ q∣v := by
      rcases le_total u v with hle|hle
      · rw [Nat.sub_eq_zero_of_le hle,zero_add] at hqD
        conv => rhs;rw [show v=v-u+u by omega,Nat.dvd_add_right hqD]
      rw [Nat.sub_eq_zero_of_le hle,add_zero] at hqD
      conv => lhs;rw [show u=u-v+v by omega,Nat.dvd_add_right hqD]
    have hnu : ¬q∣u := by
      intro h
      have := Nat.dvd_gcd h (hh.mp h)
      rw [hc.gcd_eq_one] at this
      exact hq.not_dvd_one this
    exact ⟨hnu,mt hh.mpr hnu⟩
  have hqx : q∣x+1 := by rw [hX];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hqn : q∣num112 x y 1 := by
    have hqz : q∣poly112 x u v 1 := by
      have h := dvd_mul_of_dvd_right (dvd_pow hqx (by decide : 2≠0)) u
      rcases le_total u v with hle|hle
      · rw [show poly112 x u v 1=u*(x+1)^2+(u-v+(v-u)) by
            norm_num [poly112];linarith only [show u-v+(v-u)+u=v by omega]]
        exact dvd_add h hqD
      have h' : u*(x+1)^2=poly112 x u v 1+(u-v+(v-u)) := by
        norm_num [poly112]
        linarith only [show u-v+(v-u)+v=u by omega]
      rwa [h',Nat.dvd_add_left hqD] at h
    obtain ⟨_,_,_,_,_,hdv,_,hw,_⟩ := row112 hx hxy hs hu hv hc he (i:=1) (by decide)
    rw [←hw] at hqz
    exact (hq.dvd_mul.mp hqz).resolve_left (fun h => hquv.2 (h.trans (Nat.div_dvd_of_dvd hdv)))
  refine Or.inr ⟨q,a,z,hq,ha,hD,hX,hz,hcon,hqn,(digits112 hq ha hX hz hquv.1).2.2,?_,?_⟩
  · obtain ⟨p,r,hp,hr,hpr,hE,h3,hdiff⟩ :=
      pairOuter112 hx hxy hs hv he (k:=5) (Or.inl le_rfl)
    exact ⟨p,r,hp.1,hr.1,hpr,(hdiff q hq hqx).1,(hdiff q hq hqx).2,
      (numPrime112 hx hxy hs (by decide) hp.1).mpr hp,
      (numPrime112 hx hxy hs (by decide) hr.1).mpr hr,hE,h3⟩
  obtain ⟨l,hl,_,hlx,hlv,hl'⟩ := witness112 hx hxy hs hu hv hc he hq ha hX hz hquv.1 hquv.2
    (i:=0) (Or.inl rfl)
  obtain ⟨r,hr,_,hrx,hrv,hr'⟩ := witness112 hx hxy hs hu hv hc he hq ha hX hz hquv.1 hquv.2
    (i:=2) (Or.inr rfl)
  refine ⟨l,r,hl,hr,hlv,hrv,?_,hl',hr'⟩
  rintro rfl
  have hl2 := (shared106 (by decide : 0≤2) (by decide : 2≤2) (by decide) hl hlx hrx).1
  subst l
  exact ⟨rfl,by rcases Nat.prime_two.dvd_mul.mp hlv with h|h <;> omega⟩

end Stage112
