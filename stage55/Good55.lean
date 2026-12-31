import Binary55
namespace Stage55
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dyadicShape55 : ∀ g : Fin 65, g.val∣64 → (¬g.val∣8 → 16∣g.val) ∧ (¬g.val∣32 → 64∣g.val) := by native_decide

theorem eightDiv55 (a E : Nat) (ha : 5≤a) (h : 2^(a-2)∣E) : 8∣E :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3≤a-2 by omega)) h

theorem sixtyFourDiv55 (a E : Nat) (ha : 8≤a) (h : 2^(a-2)∣E) : 64∣E :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 6≤a-2 by omega)) h

/-- All dyadic parts of the audited periods divide 64.  The binary branch
    of the exact verifier follows from the actual small-a congruence. -/
theorem binaryAccept55 (c : Case) (n j a C E : Nat)
    (hpart : n.gcd 4096∣64)
    (ha : 5≤a) (hodd : a%2=1) (hu : c.u=5 ∨ c.u=7)
    (hE : 2^(a-2)∣E)
    (hj : (j+c.S*a)%n=c.A*C%n)
    (hbin : (3^E*(2^a+1)^c.u)%2^(a+3)=1) :
    ((E%n)%(n.gcd 4096)==0 ||
      bitDigit c n j (E%n) 5 8 || bitDigit c n j (E%n) 7 32 ||
      bitDigit c n j (E%n) 11 512 || bitDigit c n j (E%n) 13 2048)=true := by
  let g := n.gcd 4096
  have hgn : g∣n := Nat.gcd_dvd_left _ _
  by_cases hz : (E%n)%g=0
  · simp [g] at hz
    simp [hz]
  · have hnot : ¬g∣E := by
      intro hd
      apply hz
      rw [Nat.mod_mod_of_dvd _ hgn,Nat.mod_eq_zero_of_dvd hd]
    have hal : a<8 := by
      by_cases h : 8≤a
      · exact False.elim (hnot (Nat.dvd_trans hpart (sixtyFourDiv55 a E h hE)))
      · omega
    have has : a=5 ∨ a=7 := by omega
    let v := 2^(a-2)
    have hvg : ¬g∣v := fun h => hnot (Nat.dvd_trans h hE)
    have hglt : g<65 := Nat.lt_succ.mpr (Nat.le_of_dvd (by decide : 0<64) hpart)
    have hshape := dyadicShape55 ⟨g,hglt⟩ hpart
    have h2vg : 2*v∣g := by
      rcases has with rfl|rfl
      · exact hshape.1 hvg
      · exact hshape.2 hvg
    have h2vn := Nat.dvd_trans h2vg hgn
    have hvn := Nat.dvd_trans (Nat.dvd_mul_left v 2) h2vn
    have hw := smallBitLinear55 a c.u E has hu hE hbin
    have hev : (E%n)%v=0 := by rw [Nat.mod_mod_of_dvd _ hvn,Nat.mod_eq_zero_of_dvd hE]
    have he2v : (E%n)%(2*v)≠0 := by
      rw [Nat.mod_mod_of_dvd _ h2vn]
      exact mt Nat.dvd_of_mod_eq_zero hw.1
    have hga := Nat.gcd_dvd_left n c.A
    have hja := congrReduce55 hga hj
    rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right n c.A) (Nat.dvd_mul_right c.A C))] at hja
    let K := g.gcd (8*v)
    have hKn : K∣n := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hgn
    have hKlin : K∣5*E+c.u*v := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hw.2
    have hEeq : (E%n)%K=E%K := Nat.mod_mod_of_dvd _ hKn
    have hlin : (5*(E%n)+c.u*v)%K=0 := by
      have H : (5*(E%n))%K=(5*E)%K := by rw [Nat.mul_mod 5 (E%n),Nat.mul_mod 5 E,hEeq]
      rw [Nat.add_mod,H,←Nat.add_mod,Nat.mod_eq_zero_of_dvd hKlin]
    have hdigit : bitDigit c n j (E%n) a v=true := by
      unfold bitDigit
      simp only [Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne]
      exact ⟨⟨⟨hev,he2v⟩,hja⟩,hlin⟩
    rcases has with rfl|rfl
    · have h : bitDigit c n j (E%n) 5 8=true := hdigit
      simp [h]
    · have h : bitDigit c n j (E%n) 7 32=true := hdigit
      simp [h]

/-- Every arithmetic input meeting the stated exact exponent, coprimality
    and binary consequences satisfies the verifier's elementary filter. -/
theorem goodFromArithmetic55 (c : Case) (b d a C E j n req : Nat)
    (hAS : c.A.Coprime c.S) (hab : a.Coprime b) (hcd : C.Coprime d)
    (hrel : b*c.S%n=d*c.A%n) (hj : (j+c.S*a)%n=c.A*C%n)
    (hEu : E.Coprime c.u) (hreq : req∣E)
    (hpart : n.gcd 4096∣64)
    (ha : 5≤a) (hodd : a%2=1) (hu : c.u=5 ∨ c.u=7)
    (hE : 2^(a-2)∣E) (hbin : (3^E*(2^a+1)^c.u)%2^(a+3)=1) :
    good c n j (E%n) req=true := by
  have hA := gcdJLeft55 c.A c.S a b C d n j hAS hab hrel hj
  have hS := gcdJRight55 c.A c.S a b C d n j hAS hcd hrel hj
  have hu' := gcdERes55 E c.u n hEu
  have hreq' : (E%n)%(n.gcd req)=0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left n req),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right n req) hreq)]
  have hb := binaryAccept55 c n j a C E hpart ha hodd hu hE hj hbin
  unfold good
  simp [hA,hS,hreq',hu']
  by_cases h : req=8
  · subst req; simpa using hb
  · simp [h]
end Stage55
#print axioms Stage55.binaryAccept55
#print axioms Stage55.goodFromArithmetic55
