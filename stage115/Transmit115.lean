import Aux115

/-! Force an external modulus at the two endpoints by disjointness.
The center may use any number of primes. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem transmit115 {u m s p q M x : ℕ} (hM : 0<M) (hd : pool114 u 1∣M)
    (hs : s∣u) (hm : m∣M)
    (hE : ∀ l : ℕ, l.Prime → l∣2*u+1 → l=p ∨ l=q)
    (hp : transfer115 p s m) (hq : transfer115 q s m)
    (hD : transfer115 (u-1+(1-u)) s m)
    (hl : layer114 u 1 M x) : m∣2*u := by
  apply second115 (x:=x) (v:=1)
  intro i hi
  have hb := (baseDvd114 u 1 i).trans hd
  have hf := (hl.2.1 i hi).1
  rw [targetOne115] at hf
  obtain ⟨n,hn,he⟩ := (exactScreen114 hM (fun _ _ h => h.trans hb)).mp hf
  have hsu : s∣M := hs.trans ((show u∣pool114 u 1 by
    unfold pool114;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _).trans hd)
  have he1 : n ≡ 1 [MOD s] := by
    apply (he.of_dvd hsu).trans
    have aux (w : ℕ) : u*w+1 ≡ 1 [MOD s] := by
      simpa only [zero_add] using (dvd_mul_of_dvd_left hs w).modEq_zero_nat.add_right 1
    unfold poly112
    split_ifs <;> exact aux _
  apply (he.of_dvd hm).symm.trans
  by_cases hi1 : i=1
  · exact hD n (by simpa only [base114,hi1,↓reduceIte] using hn) he1
  let j := 2-i
  have hj : j≤2 := by unfold j;omega
  have hij : i≠j := by unfold j;omega
  have hj1 : j≠1 := by unfold j;omega
  obtain ⟨hh,hg,_⟩ := hl.2.1 j hj
  obtain ⟨l,hlp,hlg⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hle : l∣2*u+1 := by simpa only [base114,hj1,↓reduceIte] using hh.1.2 l hlp hlg
  have hco := hl.2.2 i j hi hj hij
  rw [targetOne115,←he.gcd_eq] at hco
  have hlN : ¬ l∣n := by
    intro ht
    have hc := Nat.dvd_gcd (Nat.dvd_gcd ht (hlg.trans (Nat.gcd_dvd_right _ _))) hlg
    rw [hco.gcd_eq_one] at hc
    exact hlp.not_dvd_one hc
  have hs' (z : ℕ) (hz : z.Prime) (hz' : z∣n) : z=p ∨ z=q :=
    hE z hz (by simpa only [base114,hi1,↓reduceIte] using hn.2 z hz hz')
  rcases hE l hlp hle with heq|heq
  · refine hq n ⟨hn.1,fun z hz h => ?_⟩ he1
    rw [(hs' z hz h).resolve_left (fun h' => hlN ((h'.trans heq.symm) ▸ h))]
  refine hp n ⟨hn.1,fun z hz h => ?_⟩ he1
  rw [(hs' z hz h).resolve_right (fun h' => hlN ((h'.trans heq.symm) ▸ h))]

end Stage115
