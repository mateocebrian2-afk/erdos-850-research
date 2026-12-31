import Sieve44

namespace Erdos850.N44
set_option maxHeartbeats 1500000

def baseM : ℕ := 665280

def validB (M P Q : ℕ) : Plan → ℕ → Bool
  | [],m => decide (m∣M)
  | (k,ls)::rest,m =>
    decide (0<k ∧ m*k∣M) &&
      ls.all (fun l => decide (l.Prime ∧ 3<l ∧ l<P ∧ l<Q ∧ l-1∣m*k)) &&
      validB M P Q rest (m*k)

theorem validB_sound {M P Q : ℕ} (ps : Plan) (m : ℕ)
    (h : validB M P Q ps m = true) : valid M P Q ps m := by
  induction ps generalizing m with
  | nil => simpa [validB,valid] using h
  | cons st rest ih =>
    rcases st with ⟨k,ls⟩
    simp only [validB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,ih _ h.2⟩

theorem planValid : valid baseM 100000000 100000000 plan 1 :=
  validB_sound plan 1 (by native_decide)

theorem valid_mono {M P Q p q : ℕ} (ps : Plan) (m : ℕ)
    (hp : P≤p) (hq : Q≤q) (h : valid M P Q ps m) :
    valid M p q ps m := by
  induction ps generalizing m with
  | nil => exact h
  | cons st rest ih =>
    rcases st with ⟨k,ls⟩
    obtain ⟨hk,hn,hs,hrest⟩ := h
    refine ⟨hk,hn,?_, ih _ hrest⟩
    intro l hl
    obtain ⟨hpr,h3,hp',hq',hd⟩ := hs l hl
    exact ⟨hpr,h3,hp'.trans_le hp,hq'.trans_le hq,hd⟩

theorem coprimeMod {x r n : ℕ} (h : x.Coprime r) (hr : r∣n) :
    (x%n).Coprime r := by
  apply Nat.coprime_of_dvd
  intro l hl h1 h2
  have H := ((Nat.mod_modEq x n).dvd_iff (h2.trans hr)).mp h1
  exact hl.coprime_iff_not_dvd.mp (h.of_dvd_left H) h2

/-- Soundness of the entire new projected sieve, from the two original
    equations and the prior descending primitive conditions only.
    No determinant-divisibility or additional 2-adic digit filter. -/
theorem sieveCorrect {p q a b c d t u R S : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpBig : 100000000≤p) (hqBig : 100000000≤q)
    (htu : u≤t) (hab : a.Coprime b) (hcd : c.Coprime d)
    (he8 : 8∣t-u) (heU : (t-u).Coprime u) (hRS : R.Coprime S)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u)
    (hs : b*S ≡ d*R [MOD baseM]) :
    sieve R S u plan = true := by
  let J := R*c+(baseM-1)*(S*a)
  let E := t-u
  have hj : J+S*a ≡ R*c [MOD baseM] := by
    unfold J
    rw [add_assoc, ←Nat.succ_mul]
    change R*c+baseM*(S*a) ≡ R*c [MOD baseM]
    exact (Nat.ModEq.add_left (R*c) (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_right baseM (S*a)))).trans (by rw [add_zero])
  have hjp := primitiveJ hab hcd hRS hs hj
  have hg (n : ℕ) (hn : n∣baseM) : good R S u n (J%n) (E%n)=true := by
    have hR : n.gcd R ∣ baseM.gcd (R*S) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left n R).trans hn) ((Nat.gcd_dvd_right n R).trans (dvd_mul_right R S))
    have hS : n.gcd S ∣ baseM.gcd (R*S) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left n S).trans hn) ((Nat.gcd_dvd_right n S).trans (dvd_mul_left S R))
    have hJ1 := coprimeMod (hjp.of_dvd_right hR) (Nat.gcd_dvd_left n R)
    have hJ2 := coprimeMod (hjp.of_dvd_right hS) (Nat.gcd_dvd_left n S)
    have hEU : (E%n).Coprime (n.gcd u) := coprimeMod (heU.of_dvd_right (Nat.gcd_dvd_right n u)) (Nat.gcd_dvd_left n u)
    have hE8 : n.gcd 8 ∣ E%n :=
      ((Nat.mod_modEq E n).dvd_iff (Nat.gcd_dvd_left n 8)).mpr ((Nat.gcd_dvd_right n 8).trans he8)
    simp [good,hJ1.gcd_eq_one,hJ2.gcd_eq_one,hEU.gcd_eq_one,Nat.mod_eq_zero_of_dvd hE8]
  have hl (n l : ℕ) (hn : n∣baseM) (hlp : l.Prime) (h3 : 3<l)
      (hp' : l<p) (hq' : l<q) (hd : l-1∣n) :
      localOK (table R S u l) (J%n) (E%n)=true :=
    localOK_sound hp hq hlp h3 hp' hq' htu H1 H2 (hs.of_dvd (hd.trans hn))
      ((((Nat.mod_modEq J n).of_dvd hd).add_right (S*a)).trans (hj.of_dvd (hd.trans hn)))
      ((Nat.mod_modEq E n).of_dvd hd)
  have hw := walk_sound plan 1 (by decide)
    (valid_mono plan 1 hpBig hqBig planValid) hg hl
  simpa only [sieve,Nat.mod_one] using hw

end Erdos850.N44
#print axioms Erdos850.N44.sieveCorrect
