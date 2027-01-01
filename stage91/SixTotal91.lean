import Cut91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem fromExcess6 {x y p : ℕ} (hp : p.Prime) (he : p ∣ excess90 x y)
    (hd : ∀ i : ℕ, i≤2 → (upperPart90 (x+i) (y+i))^26 ∣ y+i) :
    ∃ i : ℕ, i≤2 ∧ p^26 ∣ y+i := by
  have ht : p ∣ upperPart90 x y * (upperPart90 (x+1) (y+1) * upperPart90 (x+2) (y+2)) :=
    he.trans ((Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd_mul _ _)))
  rw [hp.dvd_mul,hp.dvd_mul] at ht
  rcases ht with h|h|h
  · exact ⟨0,by decide,(pow_dvd_pow_of_dvd h 26).trans (hd 0 (by decide))⟩
  · exact ⟨1,by decide,(pow_dvd_pow_of_dvd h 26).trans (hd 1 (by decide))⟩
  · exact ⟨2,by decide,(pow_dvd_pow_of_dvd h 26).trans (hd 2 (by decide))⟩

/-- CRT representative for y+2 when 2^26 divides y+i and 3^26 divides y+j. -/
private def rem6 (i j : ℕ) :=
  ((2-i)*81339932732586721281 + (2-j)*89241795446991486976) % (2^26*3^26)

private theorem table6 :
    ∀ i j : Fin 3,
      (rem6 i j) % 2^26 = (2-i.val) % 2^26 ∧
      (rem6 i j) % 3^26 = (2-j.val) % 3^26 ∧
      (2 < rem6 i j → rem6 i j ≤ 15147000^2*6^6 → rem6 i j = 7901862714404765696) := by
  decide +kernel

private theorem value6 {y i j : ℕ} (hy : 0 < y) (hu : y+1 < 15147000^2*6^6)
    (hi : i≤2) (hj : j≤2) (ha : 2^26 ∣ y+i) (hb : 3^26 ∣ y+j) :
    y+2 = 7901862714404765696 := by
  obtain ⟨hr,hs,ht⟩ := table6 ⟨i,by omega⟩ ⟨j,by omega⟩
  have H {n k : ℕ} (hk : k≤2) (h : n ∣ y+k) : y+2 ≡ 2-k [MOD n] := by
    have hm := (Nat.modEq_zero_iff_dvd.mpr h).add_right (2-k)
    rwa [zero_add,show y+k+(2-k) = y+2 by omega] at hm
  have hc : y+2 ≡ rem6 i j [MOD 2^26*3^26] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (2^26).Coprime (3^26))).mp
      ⟨(H hi ha).trans (show rem6 i j ≡ 2-i [MOD 2^26] from hr).symm,
       (H hj hb).trans (show rem6 i j ≡ 2-j [MOD 3^26] from hs).symm⟩
  have he := hc.eq_of_lt_of_lt (by omega) (show rem6 i j < 2^26*3^26 from
    Nat.mod_lt _ (by decide))
  rw [he]
  exact ht (show 2 < rem6 i j by omega) (show rem6 i j ≤ 15147000^2*6^6 by omega)

private theorem smallPrime6 {p : ℕ} (h : 2 ≤ p) (h' : p < 221^2)
    (hdiv : ∀ t : Fin 221, 2 ≤ t.val → ¬t.val ∣ p) : p.Prime := by
  by_contra hn
  have hle := Nat.minFac_sq_le_self (by omega) hn
  have ht := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hle.trans_lt h')
  exact hdiv ⟨p.minFac,ht⟩ (Nat.minFac_prime (by omega : p ≠ 1)).two_le (Nat.minFac_dvd p)

/-- The only possible CRT value forces three distinct primes in the
    middle entry. Their product exceeds the height of the lower triple. -/
theorem sixTotal91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = 6)
    (hd : ∀ i : ℕ, i≤2 → (upperPart90 (x+i) (y+i))^26 ∣ y+i) : False := by
  have hu := squareGrowth91 (by omega) hxy hY
  rw [he] at hu
  obtain ⟨i,hi,ha⟩ := fromExcess6 Nat.prime_two (by rw [he];decide) hd
  obtain ⟨j,hj,hb⟩ := fromExcess6 Nat.prime_three (by rw [he];decide) hd
  have h6 := value6 (by omega) hu hi hj ha hb
  have hy : y+1 = 7901862714404765695 := by omega
  have h5 : 5 ∣ x+1 := (hs 1 (by decide) 5 (by decide)).mpr (by rw [hy];decide)
  have hp : (21661:ℕ).Prime := smallPrime6 (by decide) (by decide) (by decide +kernel)
  have hq : (48731:ℕ).Prime := smallPrime6 (by decide) (by decide) (by decide +kernel)
  have h1 : 21661 ∣ x+1 := (hs 1 (by decide) _ hp).mpr (by rw [hy];decide)
  have h2 : 48731 ∣ x+1 := (hs 1 (by decide) _ hq).mpr (by rw [hy];decide)
  have h3 := (by decide : (21661:ℕ).Coprime 48731).mul_dvd_of_dvd_of_dvd h1 h2
  have h4 := (by decide : (5:ℕ).Coprime (21661*48731)).mul_dvd_of_dvd_of_dvd h5 h3
  have hm := Nat.le_of_dvd (Nat.succ_pos x) h4
  have hl := (Nat.pow_le_pow_left hm 2).trans hY
  omega

end Stage91
#print axioms Stage91.sixTotal91
