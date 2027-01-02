import Rational118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- Euler's theorem transfers any simultaneous signed rational approximation
to the fixed prime-power root. Its height must then grow with the precision. -/
theorem exponentBound118 {u v p n N : ℕ} {S : Fin 3 → Finset ℕ}
    {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    {i j : Fin 3} {a b : ℕ → ℕ}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (hs : apartProfile118 S d) (hp : p.Prime) (hpj : p∈S j)
    (hj : j.val≠1) (hij : i≠j) (hn : 0<N)
    (he : ∀ r ∈ S i, N*E (p^n) i r+b r ≡ a r [MOD p^n]) :
    let s := (d i^N * mon118 (S i) a)^(p-1)
    let t := (mon118 (S i) b)^(p-1)
    p^(n+1) ≤ costRigid118 u v (N*(p-1)) * (max s t)^2 := by
  intro s t
  let m := p^(n+1)
  have hm : 0<m := pow_pos hp.pos _
  have hd : m∣pool114 u v*m := dvd_mul_left _ _
  obtain ⟨z,w,_,_,hw⟩ := h.2.2 _ _ 1 (Nat.mul_pos hP hm) (dvd_mul_right _ _)
    (pow_pos hp.pos n)
  obtain ⟨⟨_,hw0,hS,_,ht,_,_,_⟩,her⟩ := hw i
  have hr (r : ℕ) (hri : r∈S i) := Nat.mem_primeFactors.mp (show r∈(w i).primeFactors by rwa [hS])
  have hrp (r : ℕ) (hri : r∈S i) : r.Coprime p := by
    apply (Nat.coprime_primes (hr r hri).1 hp).mpr
    rintro rfl
    exact hij (hs i j _ hp (Or.inl hri) (Or.inl hpj))
  have hg := congrMon118 hp hw0 hS hrp (N:=N) (a:=a) (b:=b) (n:=n)
    (fun r hri => (((her r hri).mul_left N).add_right _).trans (he r hri))
  have huM : u∣pool114 u v*m := by
    unfold pool114
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hu := (valueUnit116 hc huM ht).of_dvd_right
    (dvd_mul_left (d i*w i) ((poly112 z u v i.val).gcd v))
  have hut : u.Coprime s := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_right ((hu.of_dvd_right (dvd_mul_right _ _)).pow_right _)
    apply Nat.coprime_prod_right_iff.mpr
    intro r hri
    exact (hu.of_dvd_right (dvd_mul_of_dvd_right (hr r hri).2.1 _)).pow_right _
  have htp : 0<t := pow_pos (Finset.prod_pos (fun r hri => pow_pos (hr r hri).1.pos _)) _
  have htj : m∣target114 z u v j.val := (hw j).1.2.2.2.2.2.2.1 p hpj (n+1) hd
  refine mainRigid118 hv hc hne (Nat.mul_pos hn (Nat.sub_pos_of_lt hp.one_lt))
    (by omega : i.val≤2) (by omega) hj (fun h => hij (Fin.ext h)) htj hut htp ?_
  unfold s t
  rw [mul_pow, pow_mul _ N (p-1)]
  apply ((hg.mul_left ((d i^N)^(p-1)))).trans
  rw [mul_pow,mul_left_comm,←mul_pow (d i^N) (w i^N),←mul_pow (d i) (w i)]
  exact ((ht.of_dvd hd).pow N |>.pow (p-1)).mul_left _

end Stage118
