import Trial94
import Solo93

namespace Stage94
open Stage90 Stage91 Stage93
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- If trial division terminates before its fuel runs out, the returned
    list contains exactly the prime divisors, without multiplicities. -/
theorem trialSound94 {f k d : ℕ} {ps : List ℕ}
    (hk : 0 < k) (hd : 2 ≤ d) (hmin : ∀ p : ℕ, p.Prime → p ∣ k → d ≤ p)
    (ht : trial94 f k d = some ps) :
    ps.Nodup ∧ ∀ p : ℕ, p ∈ ps ↔ p.Prime ∧ p ∣ k := by
  induction f generalizing k d ps with
  | zero => simp [trial94] at ht
  | succ f ih =>
    rw [trial94] at ht
    split at ht
    · have h1 : k = 1 := by omega
      obtain rfl := Option.some.inj ht
      refine ⟨List.nodup_nil, fun p => ?_⟩
      simp only [List.not_mem_nil,false_iff,not_and]
      intro hp hp'
      have := hp.two_le
      have := Nat.le_of_dvd hk hp'
      omega
    · have h1 : k ≠ 1 := by omega
      have hl := hmin k.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd k)
      split at ht
      · have hk' : k.Prime := by
          by_contra hn
          have := (Nat.mul_le_mul hl hl).trans (show k.minFac*k.minFac ≤ k by
            rw [←sq]; exact Nat.minFac_sq_le_self hk hn)
          omega
        obtain rfl := Option.some.inj ht
        refine ⟨by simp, fun p => ?_⟩
        rw [List.mem_singleton]
        exact ⟨by rintro rfl; exact ⟨hk',dvd_refl _⟩,
          fun ⟨hp,hpk⟩ => (Nat.prime_dvd_prime_iff_eq hp hk').mp hpk⟩
      · split at ht
        · have hd' : d ∣ k := Nat.dvd_iff_mod_eq_zero.mpr (by simpa using ‹(k%d == 0) = true›)
          have hdp : d.Prime := by
            rw [show d = k.minFac from le_antisymm hl (Nat.minFac_le_of_dvd hd hd')]
            exact Nat.minFac_prime h1
          have hk' := Nat.div_pos (Nat.le_of_dvd hk hd') hdp.pos
          have hdv : k/d ∣ k := Nat.div_dvd_of_dvd hd'
          cases ht' : trial94 f (k/d) d with
          | none => simp [ht'] at ht
          | some qs =>
            simp only [ht',Option.map_some,Option.some.injEq] at ht
            subst ps
            obtain ⟨hn,hs⟩ := ih hk' hd (fun p hp h => hmin p hp (h.trans hdv)) ht'
            refine ⟨hn.insert,fun p => ?_⟩
            simp only [List.mem_insert_iff,hs]
            constructor
            · rintro (rfl|⟨hp,hpk⟩)
              · exact ⟨hdp,hd'⟩
              exact ⟨hp,hpk.trans hdv⟩
            · rintro ⟨hp,hpk⟩
              rw [←Nat.mul_div_cancel' hd'] at hpk
              exact (hp.dvd_mul.mp hpk).imp ((Nat.prime_dvd_prime_iff_eq hp hdp).mp) (fun h => ⟨hp,h⟩)
        · apply ih hk (by omega) _ ht
          intro p hp h
          have := hmin p hp h
          have hd' : ¬ d ∣ k := by
            intro hdv
            exact ‹¬(k%d == 0) = true› (by simp [Nat.mod_eq_zero_of_dvd hdv])
          have : d ≠ p := by rintro rfl; contradiction
          omega

private theorem walkSound94 {e b k f m z : ℕ} {ps : List ℕ}
    (hz : 0 < z) (hu : b*(m*z) ≤ 7573500*e^3)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps)
    (hc : walk94 e b k f ps m = true) : reject94 e b k (m*z) = true := by
  induction f generalizing m z ps with
  | zero => simp [walk94] at hc
  | succ f ih =>
    cases ps with
    | nil =>
      have h : z = 1 := by
        by_contra hn
        obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
        exact List.not_mem_nil (hs q hq hd)
      rw [h, mul_one]
      exact hc
    | cons p ps =>
      have hm : b*m ≤ 7573500*e^3 :=
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hz)).trans hu
      simp only [walk94,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hc
      have hh := hc.resolve_left (not_lt.mpr hm)
      by_cases hp : p ∣ z
      · obtain ⟨w,rfl⟩ := hp
        rw [←mul_assoc m] at hu ⊢
        exact ih (Nat.pos_of_mul_pos_left hz) hu
          (fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)) hh.2
      · exact ih hz hu (fun q hq h =>
          (List.mem_cons.mp (hs q hq h)).resolve_left (by rintro rfl; contradiction)) hh.1

/-- As in Solo93, every cofactor m contains the radical of k. The
    remaining prime powers are among the primes returned by trial94. -/
theorem screen94 {e b m k : ℕ} (ht : table94 e b = true) (hk : 0 < k) (hm : 0 < m)
    (hkL : 2^54 ≤ e*b^5*k+1) (hkU : k ≤ 7573500^2*e^6 / (e*b^5))
    (hmL : 2^27 ≤ b*m+1) (hmU : b*m ≤ 7573500*e^3)
    (hkm : k ∣ m^5) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) :
    ¬ (e*b^5*k+1 ∣ e*(b*m+1)^5 ∨ e*b^5*k-1 ∣ e*(b*m-1)^5) := by
  have hc := List.all_eq_true.mp ht k (List.mem_range.mpr (by omega))
  simp only [sieve94,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hsub := Nat.primeFactors_mono hkm (by positivity)
  rw [Nat.primeFactors_pow m (by decide : 5 ≠ 0)] at hsub
  have htrial := hc.resolve_left (not_lt.mpr hkL)
  cases hv : trial94 2600 k 2 with
  | none => simp [hv] at htrial
  | some qs =>
    obtain ⟨hn,hsq⟩ := trialSound94 hk (le_refl _) (fun _ hp _ => hp.two_le) hv
    let ps := qs.reverse
    have hps : ps.toFinset = k.primeFactors := by
      ext p
      simp [ps,hsq,Nat.mem_primeFactors,hk.ne']
    have hprodq : qs.foldr (· * ·) 1 = ps.prod := by
      simp only [ps,List.prod_reverse]
      clear * - qs
      induction qs <;> simp_all
    simp only [hv,hprodq] at htrial
    have hd : ps.prod ∣ m := by
      have hp : ps.Nodup := by simp [ps,hn]
      have hprod : (∏ p ∈ k.primeFactors, p) = ps.prod := by
        rw [←hps,List.prod_toFinset _ hp]
        simp
      rw [←hprod]
      exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
    obtain ⟨z,hz⟩ := hd
    have hz0 : 0 < z := Nat.pos_of_mul_pos_left (show 0 < ps.prod*z by rw [←hz];exact hm)
    have f : ∀ p : ℕ, p.Prime → p ∣ z → p ∈ ps := by
      intro p hp h
      rw [←List.mem_toFinset,hps,Nat.mem_primeFactors]
      exact ⟨hp,hs p hp (by rw [hz];exact dvd_mul_of_dvd_right h _),hk.ne'⟩
    have H := walkSound94 hz0 (by rw [←hz];exact hmU) f htrial
    rw [←hz] at H
    simp only [reject94,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at H
    simp only [Nat.dvd_iff_mod_eq_zero,not_or]
    exact H.resolve_left (not_or.mpr ⟨not_lt.mpr hmU,not_lt.mpr hmL⟩)

/-- A valid finite table excludes a single excess of size e whenever
    the upper entry is a multiple of e b^5. -/
theorem eliminate94 {x y e b i : ℕ} (ht : table94 e b = true)
    (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = e) (hi : i≤2) (hei : upperPart90 (x+i) (y+i)=e)
    (he0 : 0 < e) (hb : 0 < b) (hd : b ∣ e^4) (hd' : e*b^5 ∣ y+i) : False := by
  obtain ⟨k,hk⟩ := hd'
  obtain ⟨m,hm,hkm,hpm⟩ := cofactor93 he0 hb hd (hs i hi) hei hk
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < e*b^5*k by rw [←hk];omega)
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < b*m by rw [←hm];omega)
  have hu := upperSquare91 (by omega) hxy hY (hs 0 (by decide) 2 Nat.prime_two).mpr
  rw [he] at hu
  have hX : x+1 < 7573500*e^3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact hY.trans_lt hu
  have hK : k ≤ 7573500^2*e^6 / (e*b^5) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm k,←hk]
    omega
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  apply screen94 ht hk0 hm0 (by omega) hK (by omega) (by omega) hkm hpm
  have h := (common91 (x:=x) (by omega : 0 < y)).2
  rw [he] at h
  rw [←hm,←hk]
  by_cases hz : i = 0
  · left
    subst i
    exact h 1 (by decide)
  right
  rw [show y+i-1 = y+(i-1) by omega,show x+i-1 = x+(i-1) by omega]
  exact h (i-1) (by omega)

end Stage94
#print axioms Stage94.trialSound94
#print axioms Stage94.screen94
#print axioms Stage94.eliminate94
