import Cert41
namespace Erdos850.N41
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Overlapping windows cover every c, not only the checked precisions. -/
theorem coverWindows (F N c : ℕ) (hF : 2≤F) (h0 : 65536≤c)
    (h1 : c≤F*2^(N+16)) :
    ∃ k≤N, 2^(k+16)≤c ∧ c≤F*2^(k+16) := by
  induction N with
  | zero =>
    exact ⟨0,le_rfl,by simpa using h0,h1⟩
  | succ N ih =>
    by_cases H : c≤F*2^(N+16)
    · obtain ⟨k,hk,hv,hc⟩ := ih H
      exact ⟨k,by omega,hv,hc⟩
    · refine ⟨N+1,le_rfl,?_,h1⟩
      rw [show N+1+16=N+16+1 by omega,pow_succ,mul_comm]
      exact (Nat.mul_le_mul_right _ hF).trans (by omega)

theorem quinticCertBig : ∀ (r : Fin 4) (k : Fin 11),
    rootCert 5 (r.val+1) (k.val+16) := by
  native_decide

theorem septicCertBig : ∀ (r : Fin 6) (k : Fin 11),
    rootCert 7 (r.val+1) (k.val+16) := by
  native_decide

theorem quinticSieveBig {r c Y : ℕ} (hr : 1≤r) (hr' : r≤4)
    (hc0 : 65536≤c) (hc1 : c≤268435456)
    (hY : Odd Y) (hsol : 3^r*Y^5 ≡ 1 [MOD 2^c])
    (height : Y^55≤2^(12*c)) : False := by
  obtain ⟨k,hk,hv,hc⟩ := coverWindows 4 10 c (by decide) hc0 (by simpa using hc1)
  let v := 2^(k+16)
  let R := inverseRoot 5 r (k+16)
  have E := quinticCertBig ⟨r-1,by omega⟩ ⟨k,by omega⟩
  have E' : rootCert 5 r (k+16) := by simpa only [Fin.val_mk,Nat.sub_add_cancel hr] using E
  obtain ⟨hodd,hsmall,hbig,hroot⟩ := E'
  have hv0 : 65536≤v := by
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤k+16)
  have hR : Odd R := Nat.odd_iff.mpr hodd
  exact excludeInterval (m:=5) (A:=12) (B:=55) (U:=4*v) (h:=v-64)
    (by decide) hY hR hv hc hsmall hbig (by omega) hroot hsol height

theorem septicSieveBig {r c Y : ℕ} (hr : 1≤r) (hr' : r≤6)
    (hc0 : 65536≤c) (hc1 : c≤402653184)
    (hY : Odd Y) (hsol : 3^r*Y^7 ≡ 1 [MOD 2^c])
    (height : Y^105≤2^(16*c)) : False := by
  obtain ⟨k,hk,hv,hc⟩ := coverWindows 6 10 c (by decide) hc0 (by simpa using hc1)
  let v := 2^(k+16)
  let R := inverseRoot 7 r (k+16)
  have E := septicCertBig ⟨r-1,by omega⟩ ⟨k,by omega⟩
  have E' : rootCert 7 r (k+16) := by simpa only [Fin.val_mk,Nat.sub_add_cancel hr] using E
  obtain ⟨hodd,hsmall,hbig,hroot⟩ := E'
  have hv0 : 65536≤v := by
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤k+16)
  have hR : Odd R := Nat.odd_iff.mpr hodd
  exact excludeInterval (m:=7) (A:=16) (B:=105) (U:=6*v) (h:=v-64)
    (by decide) hY hR hv hc hsmall hbig (by omega) hroot hsol height

end Erdos850.N41
#print axioms Erdos850.N41.coverWindows
#print axioms Erdos850.N41.quinticSieveBig
#print axioms Erdos850.N41.septicSieveBig
