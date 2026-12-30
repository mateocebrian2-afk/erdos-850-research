import Order34
namespace Cubic850.N34
open Nat
set_option maxHeartbeats 1500000
theorem noFifthSmall {p Q : ℕ} (hp : 100000000 < p) (hQ0 : 0<Q) (hQ : Q ≤ 100000000^5) :
    ¬ p^5 ∣ Q := by
  intro hd
  have H := Nat.pow_lt_pow_left hp (by decide : 5≠0)
  have := Nat.le_of_dvd hQ0 hd
  omega

theorem powMember {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) (l : List ℕ)
    (hpos : ∀ x∈l,0<x) (hpair : l.Pairwise (fun a b => Nat.gcd a b<100000000)) :
    p^5∣l.prod → ∃ x∈l,p^5∣x := by
  induction l with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one, List.mem_nil_iff, false_and,exists_false]
    exact fun h => hp.ne_one (Nat.pow_eq_one.mp h |>.resolve_right (by decide))
  | cons a l ih =>
    rw [List.prod_cons]
    intro hd
    have H := List.pairwise_cons.mp hpair
    by_cases ha : p∣a
    · have hnot : ¬p∣l.prod := by
        intro h
        obtain ⟨b,hb,hpb⟩ := (prime_dvd_prod hp l).mp h
        have hgb : p∣Nat.gcd a b := Nat.dvd_gcd ha hpb
        have hgpos : 0<Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (hpos a (by simp))
        have := Nat.le_of_dvd hgpos hgb
        have := H.1 b hb
        omega
      refine ⟨a,by simp,?_⟩
      exact (Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right 5 hnot hd
    · have h := (Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_left 5 ha hd
      obtain ⟨b,hb,hb'⟩ := ih (fun x hx=>hpos x (by simp [hx])) H.2 h
      exact ⟨b,by simp [hb],hb'⟩

def factors191 : List ℕ := [2,4,10,82,88573,6562,44287,3138105961,12009401246141600401,147786304447961536555443758330399392801]
theorem exclude191 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^176-1 := by
  intro h
  have hprod : factors191.prod = 3^176-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := powMember hp hpB factors191 (by native_decide) (by native_decide) h
  simp only [factors191,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD

def factors199 : List ℕ := [2,4,10,82,47071589413,23535794707,886293811965250109593,1289,743170846305411756447828504941347481129]
theorem exclude199 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^184-1 := by
  intro h
  have hprod : factors199.prod = 3^184-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := powMember hp hpB factors199 (by native_decide) (by native_decide) h
  simp only [factors199,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD

def factors223 : List ℕ := [2,4,10,82,797161,6562,398581,254186582833,78793681575935040230881,1249,13729,475356961,780464337846444296785447886881]
theorem exclude223 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^208-1 := by
  intro h
  have hprod : factors223.prod = 3^208-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := powMember hp hpB factors223 (by native_decide) (by native_decide) h
  simp only [factors223,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD

def factors239 : List ℕ := [2,4,10,1093,82,547,6562,478297,43046722,278985273841,79754287264151255290081,14561,45697,101921,643553,378369377,67765601,5685756833]
theorem exclude239 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^224-1 := by
  intro h
  have hprod : factors239.prod = 3^224-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := powMember hp hpB factors239 (by native_decide) (by native_decide) h
  simp only [factors239,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD

def factors247 : List ℕ := [2,4,10,82,34315188682441,17157594341221,471012869724624483492160369,233,4177,277991360381003661564752468378981135693842991081]
theorem exclude247 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^232-1 := by
  intro h
  have hprod : factors247.prod = 3^232-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := powMember hp hpB factors247 (by native_decide) (by native_decide) h
  simp only [factors247,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact noFifthSmall hpB (by decide) (by decide) hxD
  · exact orderNoFifth (Q:=277991360381003661564752468378981135693842991081) (F:=13555082607560) (g:=98061379759446078934477271731974250042534287088) [2,2,2,5,13,23,29,59,662401]
      (by decide) (by decide) (by decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) hp hxD

theorem t_min263 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) : 263≤t := by
  have ht := N32.Revision33.t_min15 s
  have hp := s.umbral.1
  obtain ⟨_,_,hcop,ha,_,_,_,hpdiv,_,_,_,_,hdiv,_,_⟩ := s.basic
  have h8 : 8∣t-15 := (pow_dvd_pow 2 (show 3≤a-2 by omega)).trans hdiv
  have h3 : ¬3∣t := by
    intro h
    have H := Nat.dvd_gcd h (by decide : 3∣15)
    rw [hcop.gcd_eq_one] at H
    exact (by decide : ¬3∣1) H
  have h5 : ¬5∣t := by
    intro h
    have H := Nat.dvd_gcd h (by decide : 5∣15)
    rw [hcop.gcd_eq_one] at H
    exact (by decide : ¬5∣1) H
  have hP : p^5∣3^(t-15)-1 := (pow_dvd_pow p s.d5).trans hpdiv
  by_contra! h
  have H : t=191 ∨ t=199 ∨ t=223 ∨ t=239 ∨ t=247 := by
    obtain ⟨w,hw⟩ := h8
    have hwL : 21≤w := by omega
    have hwU : w≤30 := by omega
    interval_cases w <;> first
      | omega
      | exfalso; apply h3; omega
      | exfalso; apply h5; omega
  rcases H with rfl|rfl|rfl|rfl|rfl
  · exact exclude191 s.hp hp hP
  · exact exclude199 s.hp hp hP
  · exact exclude223 s.hp hp hP
  · exact exclude239 s.hp hp hP
  · exact exclude247 s.hp hp hP

end Cubic850.N34
#print axioms Cubic850.N34.t_min263
