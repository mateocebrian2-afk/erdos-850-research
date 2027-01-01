import Even100

/-! An odd prime of B+1 gives a logarithmic bound for the exponent b
in the right endpoint equation. -/
namespace Stage101

theorem smallExponent101 {A B b d u : ℕ} (hB : 1<B) (h4 : B%4=1)
    (hd : 0<d) (hd4 : 4∣d) (hf : B^d=2^u*A^b+1) (hsize : B<d^2) :
    3^b ≤ d^3 := by
  obtain ⟨p,hp,hp0⟩ := Nat.exists_prime_and_dvd (show (B+1)/2 ≠ 1 by omega)
  have hp2 : p≠2 := by rintro rfl; omega
  have hp3 : 3≤p := by have := hp.two_le; omega
  have hplus : p∣B+1 := hp0.trans (Nat.div_dvd_of_dvd (by omega))
  have hminus : ¬p∣B-1 := by
    intro h
    have hh := Nat.dvd_sub hplus h
    rw [show B+1-(B-1)=2 by omega] at hh
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hsplit : B^2-1=(B-1)*(B+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]; omega
  have hdiv : p∣B^2-1 := by rw [hsplit]; exact dvd_mul_of_dvd_right hplus _
  have hn : ¬p∣B^2 := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right hdiv).mp (by
      rw [Nat.sub_add_cancel (show 1≤B^2 from Nat.pow_pos hB.le)]
      exact h))
  obtain ⟨m,hm⟩ : 2∣d := by omega
  have hm0 : 0<m := by omega
  have hpA : p∣A := by
    have hh := hdiv.trans (Nat.pow_sub_one_dvd_pow_sub_one B (show 2∣d from ⟨m,hm⟩))
    rw [hf,Nat.add_sub_cancel] at hh
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hh).resolve_left (fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))))
  have hBd : 1<B^d := Nat.one_lt_pow hd.ne' hB
  have hpow : p^b ∣ B^d-1 := by
    rw [hf,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpA b) _
  letI : Fact p.Prime := ⟨hp⟩
  have hv := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2)
    (Nat.one_lt_pow (by decide : 2≠0) hB) hdiv hn hm0.ne'
  rw [one_pow,←pow_mul,←hm,hsplit,←Nat.factorization_def _ hp,
    ←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
    Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hminus,zero_add] at hv
  have hbound : p^b ∣ (B+1)*m := by
    apply (hp.pow_dvd_iff_le_factorization (by positivity)).mpr
    rw [Nat.factorization_mul (by positivity) hm0.ne',Finsupp.add_apply,←hv]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
  calc
    3^b ≤ p^b := Nat.pow_le_pow_left hp3 b
    _ ≤ (B+1)*m := Nat.le_of_dvd (by positivity) hbound
    _ ≤ d^2*d := Nat.mul_le_mul hsize (by omega)
    _ = d^3 := (pow_succ d 2).symm

end Stage101
