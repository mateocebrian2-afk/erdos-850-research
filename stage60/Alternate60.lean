import Projection60
namespace Stage60
set_option maxHeartbeats 0

theorem alternateAudit60 : remaining17.all (fun p =>
    (p.A==1441440 || 2162160≤p.A) && p.A.gcd 29==1 && p.A.gcd 31==1)=true := by native_decide

/-- 41 may be replaced by 29, and only the four smallest-A charts need 31.
    The divisibilities by 23,29,31 are explicit unproved inputs here. -/
theorem fivePrimeClosure60 (p : Projection) (B : Nat) (h : p∈remaining17)
    (hB : 0<B) (hcap : B<420000000000) (ha : p.A∣B)
    (h17 : 17∣B) (h19 : 19∣B) (h23 : 23∣B) (h29 : 29∣B)
    (h31 : p.A=1441440 → 31∣B) : False := by
  have H := List.all_eq_true.mp projectionAudit60.2.2.2 p h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at H
  have hc17 : p.A.Coprime 17 := H.1.1.1.2
  have hc19 : p.A.Coprime 19 := H.1.1.2
  have hc23 : p.A.Coprime 23 := H.1.2
  have H' := List.all_eq_true.mp alternateAudit60 p h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true] at H'
  have hc29 : p.A.Coprime 29 := H'.1.2
  have hc31 : p.A.Coprime 31 := H'.2
  have h1 := hc17.mul_dvd_of_dvd_of_dvd ha h17
  have h2 := (hc19.mul_left (by decide : Nat.Coprime 17 19)).mul_dvd_of_dvd_of_dvd h1 h19
  have h3 := ((hc23.mul_left (by decide : Nat.Coprime 17 23)).mul_left
    (by decide : Nat.Coprime 19 23)).mul_dvd_of_dvd_of_dvd h2 h23
  have h4 := (((hc29.mul_left (by decide : Nat.Coprime 17 29)).mul_left
    (by decide : Nat.Coprime 19 29)).mul_left
    (by decide : Nat.Coprime 23 29)).mul_dvd_of_dvd_of_dvd h3 h29
  rcases H'.1.1 with hsmall|hlarge
  · have h5 := ((((hc31.mul_left (by decide : Nat.Coprime 17 31)).mul_left
      (by decide : Nat.Coprime 19 31)).mul_left
      (by decide : Nat.Coprime 23 31)).mul_left
      (by decide : Nat.Coprime 29 31)).mul_dvd_of_dvd_of_dvd h4 (h31 hsmall)
    have hbound := Nat.le_of_dvd hB h5
    have Hnum : 420000000000≤1441440*17*19*23*29*31 := by decide
    rw [hsmall] at hbound
    exact (Nat.not_lt_of_ge (Nat.le_trans Hnum hbound)) hcap
  · have hbound := Nat.le_of_dvd hB h4
    have Hnum : 420000000000≤2162160*17*19*23*29 := by decide
    have Hlow := Nat.mul_le_mul_right 29 (Nat.mul_le_mul_right 23
      (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 17 hlarge)))
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans Hnum Hlow) hbound)) hcap

#print axioms Stage60.alternateAudit60
#print axioms Stage60.fivePrimeClosure60
end Stage60
