import InverseGap66
import Mathlib.Data.Fintype.Basic
namespace Stage66
set_option maxHeartbeats 0

def residual66 : List (Nat×Nat×Nat) :=
  [(3,30,5),(3,42,7),(3,60,5),(5,30,5),(7,30,5)]

def valid66 (u b g : Nat) : Bool :=
  decide (3≤u ∧ u%2=1 ∧ b%6=0 ∧ 0<b ∧ 5≤g ∧ b%g=0 ∧ g.gcd 6=1 ∧
    u-1≤b ∧ g*(u*(b+1))<1000+u*(b+1))

theorem tableCheck66 :
    (List.range 16).all (fun u => (List.range 84).all (fun b =>
      (List.range 84).all (fun g => !valid66 u b g || residual66.contains (u,b,g)))) = true := by native_decide

/-- Exactly the five normalized (u,b,g) charts that survive the new
    strict inequality in the small-u, r=1, nontrivial-g region. -/
theorem finiteTable66 (u : Fin 16) (b g : Fin 84)
    (hu : 3≤u.val) (huo : u.val%2=1) (hb : 6∣b.val) (hb0 : 0<b.val)
    (hg : 5≤g.val) (hgb : g.val∣b.val) (hg6 : g.val.gcd 6=1)
    (hub : u.val-1≤b.val)
    (H : g.val*(u.val*(b.val+1))<1000+u.val*(b.val+1)) :
    (u.val,b.val,g.val) ∈ residual66 := by
  have H1 := List.all_eq_true.mp tableCheck66 u.val (List.mem_range.mpr u.isLt)
  have H2 := List.all_eq_true.mp H1 b.val (List.mem_range.mpr b.isLt)
  have H3 := List.all_eq_true.mp H2 g.val (List.mem_range.mpr g.isLt)
  have hv : valid66 u.val b.val g.val = true := by
    unfold valid66
    exact decide_eq_true ⟨hu,huo,Nat.mod_eq_zero_of_dvd hb,hb0,hg,Nat.mod_eq_zero_of_dvd hgb,hg6,hub,H⟩
  rw [hv] at H3
  simpa only [Bool.not_true,Bool.false_or,List.contains_iff_mem] using H3

theorem finiteRemainder66 (u b g : Nat)
    (hu3 : 3≤u) (hu15 : u≤15) (huo : u%2=1)
    (hb : 6∣b) (hb0 : 0<b) (hg : 5≤g)
    (hgb : g∣b) (hg6 : g.Coprime 6) (hub : u-1≤b)
    (H : g*(u*(b+1))<1000+u*(b+1)) :
    (u,b,g) ∈ residual66 := by
  have H1 := Nat.mul_le_mul_right (u*(b+1)) hg
  have H2 := Nat.mul_le_mul_right (b+1) hu3
  have hb84 : b<84 := by omega
  have hg84 : g<84 := (Nat.le_of_dvd hb0 hgb).trans_lt hb84
  exact finiteTable66 ⟨u,by omega⟩ ⟨b,hb84⟩ ⟨g,hg84⟩
      hu3 huo hb hb0 hg hgb hg6 hub H

/-- The conservative integer degree cap from stage 62 is already
    well below the new published p threshold for all u≤15. -/
theorem digitThreshold66 (p d D u : Nat)
    (hp : 970000000000000<p) (hu : u≤15) (hD : D≤d)
    (hcap : d≤2*u*(700000001000+26200000000*u)) :
    D<p := by
  have H : 2*u*(700000001000+26200000000*u)≤
      2*15*(700000001000+26200000000*15) := by gcongr
  exact (hD.trans (hcap.trans H)).trans_lt (by omega)

/-- Original-equation consequence on u=3,5,...,15 and 2^a<=p.
    All other low-height nontrivial-g charts satisfying these stated
    premises are excluded. The remaining five are not asserted solved. -/
theorem lowHeightFive66 (p q a b c d t u g B D J : Nat)
    (hp : 970000000000000<p) (hq : q.Prime) (hq11 : 11≤q)
    (hb : 6∣b) (hb0 : 0<b) (hg : 5≤g) (hg6 : g.Coprime 6)
    (hB : 0<B) (hBe : 2∣B) (hBq : B<q)
    (hbrel : b=g*B) (hdrel : d=g*D) (hc : 3≤c)
    (hu3 : 3≤u) (hu15 : u≤15) (huo : Odd u) (htu : 2*u<t)
    (hD : Odd D) (hbd : (u+2)*b<d)
    (hpq : p^b<q) (hheight : 2^a≤p)
    (hdcap : d≤2*u*(700000001000+26200000000*u))
    (hJ : J+c*B=a*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) :
    (u,b,g)∈residual66 ∧ u*(b+1)<D ∧ d<1000+u*(b+1) := by
  have hgpos : 0<g := by omega
  have Hbg : g*6∣b := hg6.mul_dvd_of_dvd_of_dvd ⟨B,hbrel⟩ hb
  have hb30 : 30≤b := (Nat.mul_le_mul_right 6 hg).trans (Nat.le_of_dvd hb0 Hbg)
  have hub : u-1≤b := by omega
  have hDle : D≤d := by rw [hdrel]; exact Nat.le_mul_of_pos_left _ hgpos
  have hDp := digitThreshold66 p d D u hp hu15 hDle hdcap
  have hrel : d*B=b*D := by rw [hbrel,hdrel]; ring
  have Hbd : (u+2)*B<D := by
    rw [hbrel,hdrel] at hbd
    have H : g*((u+2)*B)<g*D := by simpa [mul_assoc,mul_left_comm,mul_comm] using hbd
    exact Nat.lt_of_mul_lt_mul_left H
  have huD : u≤D := by
    have H := Nat.le_mul_of_pos_right (u+2) hB
    omega
  have hL := actualLower66 p q a b c d t u B D J u (by omega) hq hq11 hB hBe hBq hc
    (by omega) (by omega) le_rfl (by omega) hD hDp huo (by omega) hub hpq hJ hrel hx hy
  have hhc : 0<c*B := by positivity
  have hR := gRestriction66 p q a b c d t u B D J g 1 (by omega) hq.pos (by omega) (by decide)
    hhc hgpos hdrel huD (by simpa using hheight) hJ hx hy hL htern
  rcases hR with H|H
  · have H0 : g*(u*(b+1))<1000+u*(b+1) := by simpa using H
    have hD' := heightRestriction66 p q a b c B D J u 1 (by omega) hq.pos (by omega) huD hhc
      (by simpa using hheight) hJ hx hL
    have hD0 : u*(b+1)<D := by
      simp only [one_mul] at hD'
      rw [mul_add,mul_one,mul_comm u b]
      omega
    have hsmall : 3^t<p^1000 := by
      rcases htern with h|h
      · exact h
      · have hh := largeTernHeight66 p q a b c d t u 1 (by omega) hq.pos (by simpa using hheight) h hx hy
        have h1 := Nat.mul_lt_mul_of_pos_left hD0 hgpos
        rw [←hdrel] at h1
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (show 0<(33:Nat) by decide)
        have h3 : 34*(u*(b+1))≤33*(g*(u*(b+1))) := by
          have H : 34≤33*g := by omega
          have H' := Nat.mul_le_mul_right (u*(b+1)) H
          simpa [mul_assoc] using H'
        have h4 : 33*d<34*(u*(b+1)) := by simpa [mul_assoc] using hh
        exact False.elim ((not_lt_of_ge h3) (h2.trans h4))
    have hd0 := smallTernHeight66 p q a b c d t u 1 (by omega) (by simpa using hheight) hsmall hx hy
    exact ⟨finiteRemainder66 u b g hu3 hu15 (Nat.odd_iff.mp huo) hb hb0 hg ⟨B,hbrel⟩ hg6 hub H0,hD0,hd0⟩
  · omega

#print axioms Stage66.finiteTable66
#print axioms Stage66.finiteRemainder66
#print axioms Stage66.lowHeightFive66
end Stage66
