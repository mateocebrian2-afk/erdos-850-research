import GapPlus98

namespace Stage98
set_option maxHeartbeats 1500000

private theorem nextSquare {x y : ℕ} (hxy : x<y)
    (h : same98 x y) {a b p : ℕ} (hp : 1<p) (ha : 0<a)
    (ea : x+1=p^a) (eb : y+1=p^b) : y+1=(x+1)^2 := by
  have hab := (Nat.pow_lt_pow_iff_right hp).mp (show p^a<p^b by omega)
  have hs : contained98 (p^b-1) (p^a-1) := by
    rw [←ea,←eb,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact fun q hq => (h q hq).mpr
  rw [eb,squareIndex98 hp ha hab hs,mul_comm 2 a,pow_mul,←ea]

/-- At every position, the two entries cannot both be positive
powers of a common integer, even if the integer is composite. -/
theorem noBase98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i : ℕ} (hi : i≤2) {a b p : ℕ} (hp : 1<p) (ha : 0<a)
    (ea : x+i=p^a) (eb : y+i=p^b) : False := by
  have h0 : same98 x y := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  interval_cases i
  · exact noBaseLeft98 hx hxy h0 h1 h2 hp ha ea eb
  · have hh := nextSquare hxy h0 hp ha ea eb
    have he : y+2=x*(x+2)+2 := by nlinarith
    have lt (q : ℕ) (hq : q.Prime) (hd : q∣x+2) : q=2 := by
      have hy := (h2 q hq).mp hd
      rw [he] at hy
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd _)).mp hy)
    obtain ⟨r,s,hr,hs',hne,hr',hs''⟩ := twoRight98 hx hxy h0 h1 h2
    exact hne ((lt r hr hr').trans (lt s hs' hs'').symm)
  exact squareEnd98 hx hxy h0 h1 (nextSquare (by omega) h1 hp ha ea eb)

theorem twoPrimes98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i : ℕ} (hi : i≤2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+i ∧ q∣x+i := by
  obtain ⟨p,hp,hpy⟩ := Nat.exists_prime_and_dvd (show y+i≠1 by omega)
  have hpx := (hs i hi p hp).mpr hpy
  by_contra! hn
  have hu (q : ℕ) (hq : q.Prime) (hd : q∣x+i) : q=p := by
    by_contra h
    exact hn p q hp hq (Ne.symm h) hpx hd
  have hm := Nat.le_of_dvd (show 0<x+i by omega) hpx
  have := hp.one_lt
  obtain ⟨a,ha,ea⟩ := pureSupport98 (show 1<x+i by omega) hu
  obtain ⟨b,_,eb⟩ := pureSupport98 (show 1<y+i by omega)
    (fun q hq hd => hu q hq ((hs i hi q hq).mpr hd))
  exact noBase98 hx hxy hs hi hp.one_lt ha ea eb

end Stage98
