import GapReject98
namespace Stage98
set_option maxHeartbeats 1500000

private theorem liftPlus {z k : ℕ} (hz : 1<z) (hk : 0<k)
    (hs : contained98 (z^k+1) (z^2-1)) :
    z^k+1 ∣ (z^2-1)*k := by
  have ht := Nat.one_lt_pow hk.ne' hz
  have hz2 := Nat.one_lt_pow (by decide : 2≠0) hz
  have hpos : 0<z^2-1 := by omega
  have ht' := Nat.one_lt_pow hk.ne' hz2
  have hdv : z^k+1∣ (z^2)^k-1 := by
    refine ⟨z^k-1,?_⟩
    rw [←pow_mul,mul_comm 2 k,pow_mul,Nat.mul_sub]
    ring_nf
    omega
  apply (Nat.factorization_prime_le_iff_dvd (by omega) (by positivity)).mp
  intro p hp
  by_cases hd : p ∣ z^k+1
  · have hh := hs p hp hd
    have hu : ¬p∣z^2 := fun h =>
      hp.not_dvd_one ((Nat.dvd_sub_iff_right hz2.le h).mp hh)
    have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hdv p
    rw [Nat.factorization_mul hpos.ne' hk.ne',Finsupp.add_apply]
    rcases hp.eq_two_or_odd with rfl|ho
    · have hnot : ¬2∣z := fun h => hu (dvd_pow h (by decide : 2≠0))
      have hd2 : 2∣z-1 := by omega
      have hq := padicValNat.pow_two_sub_pow hz hd2 hnot (by omega : 2*k≠0) (even_two_mul k)
      rw [one_pow, pow_mul] at hq
      rw [←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
        ←Nat.factorization_def _ hp,Nat.factorization_mul (by decide : 2≠0) hk.ne',
        Finsupp.add_apply,hp.factorization_self] at hq
      have he : z^2-1=(z-1)*(z+1) := by
        nlinarith only [Nat.sub_add_cancel hz2.le,congrArg (· * (z+1)) (Nat.sub_add_cancel hz.le)]
      rw [he,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
      omega
    letI : Fact p.Prime := ⟨hp⟩
    have hq := padicValNat.pow_sub_pow (Nat.odd_iff.mpr ho) hz2 hh hu hk.ne'
    rw [one_pow,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
      ←Nat.factorization_def _ hp] at hq
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  exact Nat.zero_le _

theorem plusBound98 {z k : ℕ} (hz : 1<z) (hk : 1<k)
    (hs : contained98 (z^k+1) (z^2-1)) : k=2 ∨ (k=3 ∧ z=2) := by
  have ht := Nat.one_lt_pow (by decide : 2≠0) hz
  have hpos : 0<z^2-1 := by omega
  have hkpos : 0<k := by omega
  have h := Nat.le_of_dvd (by positivity : 0<(z^2-1)*k) (liftPlus hz hkpos hs)
  have gr (r : ℕ) (hr : 1≤r) (hb : (z^2-1)*r ≤ z^r) (hrk : r≤k) : False := by
    suffices (z^2-1)*k ≤ z^k by omega
    clear h hs hk hkpos
    induction k, hrk using Nat.le_induction with
    | base => exact hb
    | succ k hk ih =>
      rw [pow_succ z k]
      have hm := Nat.mul_le_mul_left (z^2-1) (show 1≤k by omega)
      rw [mul_one] at hm
      nlinarith only [ih,hm,Nat.mul_le_mul_left (z^k) (show 2≤z by omega)]
  by_cases hz3 : 3≤z
  · by_cases hk3 : k=2
    · exact .inl hk3
    exact (gr 3 (by decide) (by nlinarith [Nat.mul_le_mul_right (z^2) hz3,Nat.sub_add_cancel ht.le]) (by omega)).elim
  have he : z=2 := by omega
  by_cases hk4 : 4≤k
  · exact (gr 4 (by decide) (by rw [he]; decide) hk4).elim
  omega


theorem sqDv98 {a : ℕ} (_h : 1<a) : a+1 ∣ a^2-1 := by
  refine ⟨a-1,?_⟩
  rw [Nat.mul_sub]
  ring_nf
  omega

theorem noBaseLeft98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (h0 : same98 x y) (h1 : same98 (x+1) (y+1)) (h2 : same98 (x+2) (y+2))
    {a b p : ℕ} (hp : 1<p) (ha : 0<a) (ea : x=p^a) (eb : y=p^b) : False := by
  have hab := (Nat.pow_lt_pow_iff_right hp).mp (show p^a<p^b by omega)
  let g := Nat.gcd a b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨k,hk⟩ := (show g∣b from Nat.gcd_dvd_right a b)
  have he : g≤a := Nat.gcd_le_left _ ha
  have hkp : 1<k := by
    by_contra! h
    have h1' := Nat.mul_le_mul_left g h
    omega
  let z := p^g
  have hz : 1<z := Nat.one_lt_pow hg.ne' hp
  have ey : y=z^k := by rw [eb,hk,pow_mul]
  have hs : contained98 (z^k+1) (z^2-1) := by
    intro q hq hd
    rw [←ey] at hd
    have ha' := ((h1 q hq).mpr hd).trans (sqDv98 (by rw [ea]; exact Nat.one_lt_pow ha.ne' hp))
    have hb' := hd.trans (sqDv98 (by omega))
    rw [ea,←pow_mul,mul_comm a 2,pow_mul] at ha'
    rw [eb,←pow_mul,mul_comm b 2,pow_mul] at hb'
    change q ∣ (p^g)^2-1
    rw [←pow_mul,mul_comm g 2,pow_mul]
    exact (Nat.pow_sub_one_gcd_pow_sub_one (p^2) a b) ▸ Nat.dvd_gcd ha' hb'
  rcases plusBound98 hz hkp hs with hk2|⟨hk3,hz2⟩
  · have hga : g=a := by
      by_contra h
      obtain ⟨l,hl⟩ := (show g∣a from Nat.gcd_dvd_left a b)
      have := Nat.mul_le_mul_left g (show 2≤l by
        by_contra! hn
        interval_cases l <;> simp_all only [mul_zero,mul_one]
        omega)
      rw [hk2] at hk
      omega
    have hy : y=x^2 := by rw [ea,eb,hk,hk2,hga,pow_mul]
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show x+1≠1 by omega)
    have hqy := (h1 q hq).mp hq'
    rw [hy] at hqy
    have hd := hq'.trans (sqDv98 (by rw [ea]; exact Nat.one_lt_pow ha.ne' hp))
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (show q∣2 by convert Nat.dvd_sub hqy hd using 1; have := Nat.one_lt_pow (by decide : 2≠0) (show 1<x by rw [ea]; exact Nat.one_lt_pow ha.ne' hp); omega)
    subst q
    have ht (r : ℕ) (hr : r.Prime) (hr' : r∣x+2) : r=3 := by
      have hh := (h2 r hr).mp hr'
      have hd' := Nat.dvd_sub (dvd_add hh (dvd_mul_of_dvd_right hr' 2)) (dvd_mul_of_dvd_right hr' x)
      rw [hy,show x^2+2+2*(x+2)-x*(x+2)=2*3 by ring_nf; omega] at hd'
      rcases hr.dvd_mul.mp hd' with hr2|hr3
      · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
        subst r
        omega
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr3
    obtain ⟨r,s,hr,hs',hne,hr',hs''⟩ := twoRight98 hx hxy h0 h1 h2
    exact hne ((ht r hr hr').trans (ht s hs' hs'').symm)
  rw [hk3,hz2] at ey
  have h5 := (h2 5 (by decide)).mpr (by rw [ey]; decide)
  have h3 := (h1 3 (by decide)).mpr (by rw [ey]; decide)
  omega

end Stage98
