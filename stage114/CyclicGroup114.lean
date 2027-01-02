import CoreGroup114
import Mathlib.Order.Preorder.Finite
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! A direct proof of finite cyclic separation, without scalar fields. -/
namespace Stage114
variable {G : Type*} [CommGroup G] [Finite G]

private theorem torsionGroup114 {h w : G} (hne : h≠1)
    (hh : ∀ a : G, a≠1 → h ∈ Subgroup.zpowers a) {p : ℕ} (hp : p.Prime)
    (hw : w^p=1) : w ∈ Subgroup.zpowers h := by
  by_cases hw1 : w=1
  · rw [hw1]
    exact Subgroup.one_mem _
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (hh w hw1))
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : k.Coprime (orderOf w) := by
    rw [orderOf_eq_prime hw hw1]
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨c,rfl⟩
    rw [pow_mul,hw,one_pow] at hk
    exact hne hk.symm
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hc
  rw [hk] at hm
  exact hm ▸ Subgroup.npow_mem_zpowers h m

/-- If every nontrivial cyclic subgroup contains the same nonidentity
element, a finite abelian group is cyclic. -/
theorem cyclicGroup114 {h : G} (hne : h≠1)
    (hh : ∀ a : G, a≠1 → h ∈ Subgroup.zpowers a) : IsCyclic G := by
  obtain ⟨z,hz⟩ := Monoid.exists_orderOf_eq_exponent (G:=G) Monoid.ExponentExists.of_finite
  have hn := orderOf_pos z
  have hpow (w : G) : w^orderOf z=1 := by rw [hz,Monoid.pow_exponent_eq_one]
  have hz1 : z≠1 := by
    intro he
    have := hpow h
    rw [he,orderOf_one,pow_one] at this
    exact hne this
  have helper (m : ℕ) (hm : 0<m) (hd : m∣orderOf z) (w : G) (hw : w^m=1) :
      w ∈ Subgroup.zpowers z := by
    induction m using Nat.strong_induction_on generalizing w with
    | h m ih =>
      by_cases hm1 : m=1
      · rw [hm1,pow_one] at hw
        rw [hw]
        exact Subgroup.one_mem _
      obtain ⟨p,hp,s,hs⟩ := Nat.exists_prime_and_dvd hm1
      have hs0 : 0<s := Nat.pos_of_mul_pos_left (show 0<p*s by omega)
      have hslt : s<m := by
        rw [hs]
        exact (one_mul s).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hs0)
      rw [hs] at hw hd
      rw [pow_mul] at hw
      have hm' := ih s hslt hs0 ((dvd_mul_left s p).trans hd) (w^p) hw
      obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hm')
      obtain ⟨c,hc⟩ := (dvd_mul_right p s).trans hd
      have hc0 : 0<c := Nat.pos_of_mul_pos_left (show 0<p*c by omega)
      have hpk : p∣k := by
        apply Nat.dvd_of_mul_dvd_mul_right hc0
        rw [←hc,orderOf_dvd_iff_pow_eq_one,pow_mul,hk,←pow_mul,←hc]
        exact hpow w
      obtain ⟨t,ht⟩ := hpk
      have hwp : (w / z^t)^p=1 := by
        rw [div_pow,←pow_mul,mul_comm t,←ht,hk,div_eq_one]
      have hdiv := torsionGroup114 hne hh hp hwp
      have hdiv' := (Subgroup.zpowers_le.mpr (hh z hz1)) hdiv
      simpa using (Subgroup.zpowers z).mul_mem hdiv' (Subgroup.npow_mem_zpowers z t)
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨z,top_unique (fun w _ => helper _ hn (dvd_refl _) w (hpow w))⟩

theorem primeGroup114 {h : G} (hne : h≠1)
    (hh : ∀ a : G, a≠1 → h ∈ Subgroup.zpowers a) :
    ∃! p : ℕ, p.Prime ∧ p∣Nat.card G := by
  obtain ⟨z,hz⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (cyclicGroup114 hne hh)
  have hc : Nat.card G≠1 := by
    intro he
    have := orderOf_dvd_natCard h
    rw [he,Nat.dvd_one] at this
    exact hne (orderOf_eq_one_iff.mp this)
  have hdiv (p : ℕ) (hp : p.Prime) (hd : p∣Nat.card G) : orderOf h = p := by
    obtain ⟨m,hm⟩ := hd
    rw [hm] at hz
    have hm0 : 0<m := Nat.pos_of_mul_pos_left (show 0<p*m by rw [←hz];exact orderOf_pos _)
    have hlt : m < orderOf z := by
      rw [hz]
      exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hm0)
    have hzm := pow_ne_one_of_lt_orderOf hm0.ne' hlt
    have hmp : (z^m)^p=1 := by rw [←pow_mul,mul_comm m,←hz,pow_orderOf_eq_one]
    have hd' := (orderOf_dvd_of_mem_zpowers (hh _ hzm)).trans (orderOf_dvd_of_pow_eq_one hmp)
    exact ((Nat.dvd_prime hp).mp hd').resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc
  exact ⟨p,⟨hp,hd⟩,fun q hq => (hdiv q hq.1 hq.2).symm.trans (hdiv p hp hd)⟩

/-- A maximal overgroup avoiding one point gives a cyclic quotient
of prime-power order. -/
theorem separatorGroup114 (S : Subgroup G) {z : G} (hz : z∉S) :
    ∃ T : Subgroup G, S≤T ∧ z∉T ∧ IsCyclic (G ⧸ T) ∧
      ∃! p : ℕ, p.Prime ∧ p∣Nat.card (G ⧸ T) := by
  haveI : Finite (Subgroup G) := Finite.of_injective (fun U : Subgroup G => (U : Set G)) SetLike.coe_injective
  let s : Set (Subgroup G) := {T | S≤T ∧ z∉T}
  obtain ⟨T,⟨hST,hT⟩,hmax⟩ := s.toFinite.exists_maximal ⟨S,le_refl _,hz⟩
  let π := QuotientGroup.mk' T
  have hn : π z≠1 := fun h => hT ((QuotientGroup.eq_one_iff _).mp h)
  have hh (a : G ⧸ T) (ha : a≠1) : π z ∈ Subgroup.zpowers a := by
    let U := (Subgroup.zpowers a).comap π
    have htu : T≤U := by
      intro t ht
      change π t ∈ Subgroup.zpowers a
      rw [show π t = 1 from (QuotientGroup.eq_one_iff _).mpr ht]
      exact Subgroup.one_mem _
    by_contra ht
    have hut : U≤T := hmax (y:=U) ⟨hST.trans htu,ht⟩ htu
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective T a
    have hv : b∈U := by
      change QuotientGroup.mk' T b ∈ Subgroup.zpowers a
      rw [hb]
      exact Subgroup.mem_zpowers a
    apply ha
    rw [←hb]
    exact (QuotientGroup.eq_one_iff _).mpr (hut hv)
  exact ⟨T,hST,hT,cyclicGroup114 hn hh,primeGroup114 hn hh⟩

end Stage114
