import Sieve41
namespace Erdos850.N41
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Each certificate verifies the exact congruence and the residue's size.
    No correctness property of the Newton code is used as a hypothesis. -/
theorem quinticCert : ∀ (r : Fin 4) (k : Fin 5),
    rootCert 5 (r.val+1) (k.val+16) := by
  native_decide

theorem septicCert : ∀ (r : Fin 6) (k : Fin 5),
    rootCert 7 (r.val+1) (k.val+16) := by
  native_decide

theorem quinticWindow {r k c Y : ℕ} (hr : 1≤r) (hr' : r≤4)
    (hk : k≤4) (hv : 2^(k+16)≤c) (hc : c≤4*2^(k+16))
    (hY : Odd Y) (hsol : 3^r*Y^5 ≡ 1 [MOD 2^c])
    (height : Y^55≤2^(12*c)) : False := by
  let v := 2^(k+16)
  let R := inverseRoot 5 r (k+16)
  have E := quinticCert ⟨r-1,by omega⟩ ⟨k,by omega⟩
  have E' : rootCert 5 r (k+16) := by simpa only [Fin.val_mk,Nat.sub_add_cancel hr] using E
  obtain ⟨hodd,hsmall,hbig,hroot⟩ := E'
  have hv0 : 65536≤v := by
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤k+16)
  have hR : Odd R := Nat.odd_iff.mpr hodd
  exact excludeInterval (m:=5) (A:=12) (B:=55) (U:=4*v) (h:=v-64)
    (by decide) hY hR hv hc hsmall hbig (by omega) hroot hsol height

theorem septicWindow {r k c Y : ℕ} (hr : 1≤r) (hr' : r≤6)
    (hk : k≤4) (hv : 2^(k+16)≤c) (hc : c≤6*2^(k+16))
    (hY : Odd Y) (hsol : 3^r*Y^7 ≡ 1 [MOD 2^c])
    (height : Y^105≤2^(16*c)) : False := by
  let v := 2^(k+16)
  let R := inverseRoot 7 r (k+16)
  have E := septicCert ⟨r-1,by omega⟩ ⟨k,by omega⟩
  have E' : rootCert 7 r (k+16) := by simpa only [Fin.val_mk,Nat.sub_add_cancel hr] using E
  obtain ⟨hodd,hsmall,hbig,hroot⟩ := E'
  have hv0 : 65536≤v := by
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤k+16)
  have hR : Odd R := Nat.odd_iff.mpr hodd
  exact excludeInterval (m:=7) (A:=16) (B:=105) (U:=6*v) (h:=v-64)
    (by decide) hY hR hv hc hsmall hbig (by omega) hroot hsol height

/-- No candidates in the entire closed interval, including every c
    above the earlier threshold up to 4,194,304. -/
theorem quinticSieve {r c Y : ℕ} (hr : 1≤r) (hr' : r≤4)
    (hc0 : 65536≤c) (hc1 : c≤4194304)
    (hY : Odd Y) (hsol : 3^r*Y^5 ≡ 1 [MOD 2^c])
    (height : Y^55≤2^(12*c)) : False := by
  by_cases H0 : c≤262144
  · exact quinticWindow (k:=0) hr hr' (by decide) (by simpa using hc0)
      (by simpa using H0) hY hsol height
  by_cases H1 : c≤524288
  · exact quinticWindow (k:=1) hr hr' (by decide) (by norm_num;omega)
      (by simpa using H1) hY hsol height
  by_cases H2 : c≤1048576
  · exact quinticWindow (k:=2) hr hr' (by decide) (by norm_num;omega)
      (by simpa using H2) hY hsol height
  by_cases H3 : c≤2097152
  · exact quinticWindow (k:=3) hr hr' (by decide) (by norm_num;omega)
      (by simpa using H3) hY hsol height
  exact quinticWindow (k:=4) hr hr' (by decide) (by norm_num;omega)
      (by simpa using hc1) hY hsol height

theorem septicSieve {r c Y : ℕ} (hr : 1≤r) (hr' : r≤6)
    (hc0 : 65536≤c) (hc1 : c≤6291456)
    (hY : Odd Y) (hsol : 3^r*Y^7 ≡ 1 [MOD 2^c])
    (height : Y^105≤2^(16*c)) : False := by
  by_cases H0 : c≤393216
  · exact septicWindow (k:=0) hr hr' (by decide) (by simpa using hc0)
      (by simpa using H0) hY hsol height
  by_cases H1 : c≤786432
  · exact septicWindow (k:=1) hr hr' (by decide) (by norm_num;omega)
      (by simpa using H1) hY hsol height
  by_cases H2 : c≤1572864
  · exact septicWindow (k:=2) hr hr' (by decide) (by norm_num;omega)
      (by simpa using H2) hY hsol height
  by_cases H3 : c≤3145728
  · exact septicWindow (k:=3) hr hr' (by decide) (by norm_num;omega)
      (by simpa using H3) hY hsol height
  exact septicWindow (k:=4) hr hr' (by decide) (by norm_num;omega)
      (by simpa using hc1) hY hsol height

end Erdos850.N41
#print axioms Erdos850.N41.quinticSieve
#print axioms Erdos850.N41.septicSieve
