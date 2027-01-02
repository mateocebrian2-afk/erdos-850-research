import MinusPell107
import GapIndependent98

/-! Common powers in the central multiplier and the reduced step. -/
namespace Stage107
open Stage96 Stage98
set_option maxHeartbeats 2000000

theorem evenIndex107 {q a b : ℕ} (hq : 1<q) (ha : 0<a)
    (hd : q^a+1∣q^b-1) : 2*a∣b := by
  let g := (2*a).gcd b
  have hh : q^a+1∣q^(2*a)-1 := by
    refine ⟨q^a-1,?_⟩
    rw [mul_comm 2 a,pow_mul,Nat.mul_sub]
    ring_nf
    omega
  have he := Nat.dvd_gcd hh hd
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at he
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hl := Nat.le_of_dvd (show 0<q^g-1 by have := Nat.one_lt_pow hg.ne' hq; omega) he
  have ht : a<g := (Nat.pow_lt_pow_iff_right hq).mp (by omega : q^a<q^g)
  have hd' : g∣2*a := Nat.gcd_dvd_left _ _
  have hg' : g=2*a := by
    obtain ⟨m,hm⟩ := hd'
    rcases (show m=0 ∨ m=1 ∨ 2≤m by omega) with rfl|rfl|hm' <;> nlinarith
  rw [←hg']
  exact Nat.gcd_dvd_right _ _

theorem commonStep107 {K X n : ℕ} (hk : 1<K) (hn : 0<n)
    (he : K^(2*n)+K=(K+1)*X^2) : X^2=K := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let l := 2*j+1
  have hl : 0<l := by unfold l; omega
  have h : K*(K^l+1)=(K+1)*X^2 := by
    rw [mul_add,mul_one,←pow_succ',show l+1=2*(1+j) by unfold l; omega]
    exact he
  have hp : 0<K := by omega
  have hc : K.Coprime (K+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hd : K+1∣K^l+1 := hc.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_right _ _)
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0<u := Nat.pos_of_mul_pos_left (a:=K+1) (by omega)
  have he' : K*u=X^2 := by
    apply Nat.mul_left_cancel (show 0<K+1 by omega)
    rw [mul_left_comm,←hu,h]
  have hcop : K.Coprime u := by
    have hh : K.Coprime (K^l+1) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (K^l))).of_dvd_left
        (dvd_pow_self _ hl.ne')
    rw [hu] at hh
    exact hh.of_dvd_right (dvd_mul_left _ _)
  obtain ⟨w,z,hw,hz,_⟩ := splitSquares96 hp hu0
    (show IsSquare (K*u) from ⟨X,by rw [he',pow_two]⟩)
  rw [hcop.gcd_eq_one,one_mul] at hw hz
  have hw1 : 1<w := by nlinarith
  by_cases hj : j=0
  · have h1 : l=1 := by unfold l; omega
    rw [h1,pow_one] at hu
    have hu1 : u=1 := Nat.mul_left_cancel (show 0<K+1 by omega) (by omega : (K+1)*u=(K+1)*1)
    rw [←he',hu1,mul_one]
  have heq : (w^l)^2+1=(w^2+1)*z^2 := by
    rw [←pow_mul,mul_comm l 2,pow_mul,←hw,←hz,hu]
  have hlt : w<w^l := by
    simpa using Nat.pow_lt_pow_right hw1 (show 1<l by unfold l; omega)
  obtain ⟨p,hp',hd',hn'⟩ := minusPell107 (by omega) hlt (dvd_pow_self _ hl.ne') heq
  exact (hn' (hp'.dvd_of_dvd_pow hd')).elim

theorem sameBaseStep107 {q a b X : ℕ} (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (he : q^b+q^a=(q^a+1)*X^2) : X^2=q^a := by
  have hd : q^a+1∣q^b-1 := by
    have ht := Nat.dvd_sub (show q^a+1∣q^b+q^a by rw [he]; exact dvd_mul_right _ _)
      (dvd_refl (q^a+1))
    rwa [show q^b+q^a-(q^a+1)=q^b-1 by omega] at ht
  obtain ⟨n,hn⟩ := evenIndex107 hq ha hd
  have hn0 := Nat.pos_of_mul_pos_left (a:=2*a) (show 0<2*a*n by omega)
  rw [hn,show 2*a*n=a*(2*n) by ring,pow_mul] at he
  exact commonStep107 (Nat.one_lt_pow ha.ne' hq) hn0 he
end Stage107
