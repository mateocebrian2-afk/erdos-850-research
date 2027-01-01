import HalfNormalized74
import Frontier73
import Frontier73
namespace Stage74
open Stage70 Stage71 Stage73
set_option maxHeartbeats 0

/-- Dispatch to either principal residue sign at the same depth. -/
theorem halfBoth74 (p q a c d t u k L : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (ha : 5≤a) (hca : c<a) (hd : 0<d)
    (hk : 0<k) (hk10 : k≤10) (hkd : k*6≤d) (hL : L=2∨L=6)
    (hSlo : -(((L-1:Nat):Int)*scale70*(p:Int)^(6*k))<
      halfTail70 u k (((p^6:Nat):Int)*((2^a:Nat):Int)))
    (hShi : halfTail70 u k (((p^6:Nat):Int)*((2^a:Nat):Int))<
      ((L-1:Nat):Int)*scale70*(p:Int)^(6*k))
    (hThreeS : L=6 → (3:Int)∣halfTail70 u k (((p^6:Nat):Int)*((2^a:Nat):Int)))
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^(2*(6*k))<3^(t-u) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hEven : Even (t-u) := by
    rcases hTo with ⟨m,hm⟩
    rcases hu.2.2 with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  obtain ⟨r,hr⟩ := hEven
  let Z := 3^r
  have hZ : 0<Z := by unfold Z; positivity
  have hZodd : Odd Z := (by decide : Odd (3:Nat)).pow
  have hr0 : 0<r := by omega
  have hThree : (3:Int)∣(Z:Int) := by
    have H : (3:Nat)∣Z := by unfold Z; exact dvd_pow_self _ hr0.ne'
    exact_mod_cast H
  have hT : 3^(t-u)=Z^2 := by rw [hr,←two_mul,Nat.mul_comm 2 r,pow_mul]
  have H := shifted70 p q a 6 c d t u htu.le hx hy
  rw [hT] at H
  have HC := congrArg (fun n : Nat => (n:ZMod p)) H
  push_cast at HC
  have hP : (p:ZMod p)^6=0 := by simp
  have hD : (p:ZMod p)^d=0 := by simp [hd.ne']
  rw [hP,hD] at HC
  simp at HC
  rcases HC with Hpos|Hneg
  · exact halfNormalizedOne74 p q a c d t u Z k L 1 hp hpmin htu.le hu ha hca hZ hZodd hT
      (Or.inl rfl) (by exact_mod_cast Hpos) hk hk10 hkd hL hSlo hShi (fun _=>hThree) hThreeS hx hy
  · exact halfNormalizedOne74 p q a c d t u Z k L (-1) hp hpmin htu.le hu ha hca hZ hZodd hT
      (Or.inr rfl) (by simpa using Hneg) hk hk10 hkd hL hSlo hShi (fun _=>hThree) hThreeS hx hy

theorem depthSix74 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a) (htu : u<t)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hTo : Odd t) (hd : 6*u+59≤d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^72<3^(t-u) := by
  let S := halfTail70 u 6 (((p^6:Nat):Int)*((2^a:Nat):Int))
  obtain ⟨H1,H2⟩ := halfBudget71 p 6 (2^a) u 6 hpmin (by positivity) hu (by decide) (by decide)
    (fun j hj => standardDigit71 p (2^a) u j hpmin hheight hu hj)
  change 0<(-1:Int)^(6-1)*S at H1
  change 2*((-1:Int)^(6-1)*S)<((p^6:Nat):Int)^6 at H2
  push_cast at H2
  rw [←pow_mul] at H2
  norm_num at H1 H2
  have Hpos : 0<(p:Int)^36 := by positivity
  have Hlo : -((scale70:Int)*(p:Int)^36)<S := by norm_num [scale70]; linarith only [H2,Hpos]
  have Hhi : S<(scale70:Int)*(p:Int)^36 := by norm_num [scale70]; linarith only [H1,Hpos]
  exact halfBoth74 p q a c d t u 6 2 hp hpmin htu hu hTo ha hca (by omega)
    (by decide) (by decide) (by omega) (Or.inl rfl) (by simpa [S] using Hlo) (by simpa [S] using Hhi)
    (by intro H; omega) hx hy

theorem depthSeven74 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hcut : cut74 u*2^a≤p) (ha : 5≤a) (hca : c<a)
    (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hTo : Odd t) (hd : 6*u+59≤d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    p^84<3^(t-u) := by
  obtain ⟨H0,H3,HL⟩ := cutBound74 u hu
  obtain ⟨H1,H2⟩ := halfSeven74 p (2^a) u hpmin (by positivity) hheight hcut hu
  change 0<halfTail70 u 7 (((p^6:Nat):Int)*((2^a:Nat):Int)) at H1
  change halfTail70 u 7 (((p^6:Nat):Int)*((2^a:Nat):Int))<
    ((carry74 u-1:Nat):Int)*scale70*(p:Int)^42 at H2
  have Hpos : 0<((carry74 u-1:Nat):Int)*scale70*(p:Int)^42 := by
    have H : 0<carry74 u-1 := by omega
    have Hscale : (0:Int)<scale70 := by decide
    have HP : (0:Int)<p := by exact_mod_cast hp.pos
    positivity
  have Hlo : -(((carry74 u-1:Nat):Int)*scale70*(p:Int)^42)<
    halfTail70 u 7 (((p^6:Nat):Int)*((2^a:Nat):Int)) := by linarith only [Hpos,H1]
  exact halfBoth74 p q a c d t u 7 (carry74 u) hp hpmin htu hu hTo ha hca (by omega)
    (by decide) (by decide) (by omega) HL Hlo H2 (fun h => halfSevenThree74 p q a u hu h hx) hx hy

def threshold74 (u : Nat) : Nat := if u=3 then 84 else min 84 (70+u)

theorem normalizedGap74 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a) (htu : u<t)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hTo : Odd t) (hd : 6*u+59≤d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    threshold74 u<d-6*u := by
  have hUpper := shiftUpper70 p q a 6 c d t u hp.pos hca (by have := hu.1; omega) htu.le (by omega) hx hy
  by_cases Hcut : cut74 u*2^a≤p
  · have H := depthSeven74 p q a c d t u hp hpmin hheight Hcut ha hca htu hu hTo hd hx hy
    have Hg := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (H.trans hUpper)
    unfold threshold74
    split_ifs
    · exact Hg
    · exact (min_le_left _ _).trans_lt Hg
  · have hu3 : u≠3 := by intro H; subst u; exact Hcut (by simpa [cut74] using hheight)
    have H := depthSix74 p q a c d t u hp hpmin hheight ha hca htu hu hTo hd hx hy
    have hShift := sharpShift71 p q a 6 c d t u hp.pos hca htu (by have := hu.1; omega) (by omega) hx hy
    have Hpow := Nat.pow_lt_pow_left (show p<cut74 u*2^a by omega) (show u-1≠0 by have := hu.1; omega)
    rw [mul_pow] at Hpow
    have Hmul := Nat.mul_lt_mul_of_lt_of_lt H Hpow
    rw [←pow_add] at Hmul
    have Hmul' : p^(72+(u-1))<(cut74 u)^(u-1)*((2^a)^(u-1)*3^(t-u)) := by
      simpa [mul_assoc,mul_left_comm,mul_comm] using Hmul
    have HcutB : cut74 u^(u-1)<p := by
      have H1 := Nat.pow_le_pow_left (cutBound74 u hu).2.1 (u-1)
      have H2 := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (show u-1≤14 by have := hu.2.1; omega)
      exact H1.trans_lt (H2.trans_lt (by omega))
    have HH := Nat.mul_lt_mul_of_lt_of_lt HcutB hShift
    have Hfin := Hmul'.trans HH
    rw [←pow_succ'] at Hfin
    have Hgap := (Nat.pow_lt_pow_iff_right hp.one_lt).mp Hfin
    unfold threshold74
    rw [if_neg hu3]
    exact (min_le_right _ _).trans_lt (by omega)

def remaining74 : List (Nat×Nat) :=
  remaining73.filter (fun z => decide (threshold74 z.1<z.2-6*z.1))

theorem frontier74 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a) (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (hprior : (u,d)∈remaining73)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) : (u,d)∈remaining74 := by
  have H : (u,d)∈remaining70 := (List.mem_filter.mp (List.mem_filter.mp hprior).1).1
  have HD := of_decide_eq_true (List.mem_filter.mp H).2
  change 6*u+59≤d at HD
  exact List.mem_filter.mpr ⟨hprior,decide_eq_true (normalizedGap74 p q a c d t u hp hpmin hheight ha hca htu hu hTo HD hx hy)⟩

theorem counts74 : remaining74.length=137 := by native_decide
theorem smallCounts74 : (remaining74.filter (fun z => decide (z.2-6*z.1≤144))).length=123 := by native_decide
theorem smallThreeCounts74 :
    (remaining74.filter (fun z => decide (z.2-6*z.1≤144 ∧ 3∣z.1))).length=52 := by native_decide
#print axioms Stage74.normalizedGap74
#print axioms Stage74.frontier74
#print axioms Stage74.counts74
#print axioms Stage74.smallCounts74
#print axioms Stage74.smallThreeCounts74
end Stage74
