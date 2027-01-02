import Main107

/-! Splitting the endpoint relation into two coprime blocks. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

theorem splitRelation108 {A C E i j k r s u : ℕ} (hA : 1<A) (hC : 1<C)
    (hE : 0<E) (hc : A.Coprime C) (hlt : u<k)
    (h : A^i*C^j*E^k=A^r*C^s*E^u) :
    ∃ m n d : ℕ, 0<d ∧ A^m*C^n=E^d := by
  have hle := hlt.le
  have hh : A^i*C^j*E^(k-u)=A^r*C^s := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<E^u by positivity)
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hle,h]
  have hi : i≤r := by
    apply (Nat.pow_le_pow_iff_right hA).mp
    apply Nat.le_of_dvd (by positivity)
    apply (hc.pow i s).dvd_of_dvd_mul_right
    rw [←hh]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hj : j≤s := by
    apply (Nat.pow_le_pow_iff_right hC).mp
    apply Nat.le_of_dvd (by positivity)
    apply (hc.symm.pow j r).dvd_of_dvd_mul_left
    rw [←hh]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : A^(r-i)*C^(s-j)=E^(k-u) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<A^i*C^j by positivity)
    rw [hh,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
  exact ⟨_,_,_,by omega,he⟩

private theorem leftBlock108 {A C M m n d : ℕ} (ha : 1<A) (hcop : A.Coprime C)
    (hs : ∀ p : ℕ, p.Prime → p∣A → p∣M)
    (hd : 0<d) (he : A^m*C^n=M^d) :
    ∃ U : ℕ, 1<U ∧ A^m=U^d := by
  have hh : IsUnit (gcd (A^m) (C^n)) := by
    apply Nat.isUnit_iff.mpr
    exact (hcop.pow m n).gcd_eq_one
  obtain ⟨U,hu⟩ := exists_eq_pow_of_mul_eq_pow hh he
  have hm : 0<m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero,one_mul] at he
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha.ne'
    have hpc : p∣C := hp.dvd_of_dvd_pow
      (show p∣C^n by rw [he];exact dvd_pow (hs p hp hpa) hd.ne')
    have := Nat.dvd_gcd hpa hpc
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  refine ⟨U,?_,hu⟩
  by_contra! h
  have := Nat.pow_le_pow_left h d
  rw [one_pow,←hu] at this
  exact (Nat.not_lt_of_ge this) (Nat.one_lt_pow hm.ne' ha)

theorem blockPower108 {A U m d : ℕ} (ha : 1<A) (hd : 0<d)
    (he : A^m=U^d) {n : ℕ} (hh : U^n≤A) : U^n∣A := by
  have hm : m*n≤d := by
    apply (Nat.pow_le_pow_iff_right ha).mp
    rw [pow_mul,he,←pow_mul,mul_comm d,pow_mul]
    exact Nat.pow_le_pow_left hh _
  apply (Nat.pow_dvd_pow_iff hd.ne').mp
  rw [←pow_mul,mul_comm n,pow_mul,←he,←pow_mul]
  exact pow_dvd_pow _ hm

theorem blocks108 {A C M m n d : ℕ} (ha : 1<A) (hc : 1<C)
    (hcop : A.Coprime C) (hs : ∀ p : ℕ, p.Prime → p∣A → p∣M)
    (hs' : ∀ p : ℕ, p.Prime → p∣C → p∣M)
    (hd : 0<d) (he : A^m*C^n=M^d) :
    ∃ U V : ℕ, 1<U ∧ 1<V ∧ M=U*V ∧ A^m=U^d ∧ C^n=V^d ∧
      (∀ k : ℕ, U^k≤A → U^k∣A) ∧ (∀ k : ℕ, V^k≤C → V^k∣C) ∧
      ∀ k : ℕ, M^k≤2^k*A → M^k≤2^k*C → M^k∣A*C := by
  obtain ⟨U,hu,heu⟩ := leftBlock108 ha hcop hs hd he
  obtain ⟨V,hv,hev⟩ := leftBlock108 hc hcop.symm hs' hd ((mul_comm _ _).trans he)
  have hM : M=U*V := (Nat.pow_left_inj hd.ne').mp (by rw [mul_pow,←heu,←hev,he])
  refine ⟨U,V,hu,hv,hM,heu,hev,fun _ => blockPower108 ha hd heu,
    fun _ => blockPower108 hc hd hev,?_⟩
  intro k h1 h2
  rw [hM,mul_pow] at h1 h2 ⊢
  apply mul_dvd_mul
  · apply blockPower108 ha hd heu
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^k by positivity)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv k)).trans ((mul_comm _ _).le.trans h1)
  apply blockPower108 hc hd hev
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k by positivity)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu k)).trans h2
end Stage108
