import FiniteLowHeight68
namespace Stage68
open Stage66
set_option maxHeartbeats 0

/-- All the inverse-binomial coefficients fit at depths k<=b<=...
    provided k<=40, 2^a<=p and u=3,5,7. -/
theorem budgetBounds68 (p b U u k : Nat) (hp : 970000000000000<p)
    (hU : 0<U) (hb : 0<b) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hke : Even k) (hk40 : k≤40) (budget : ∀ j<k, U^j≤p^(b-1)) :
    let S := negTail68 u k (((p^b:Nat):Int)*(U:Int))
    0 < -S ∧ 2*(-S)<((p^b:Nat):Int)^k := by
  dsimp only
  let P := p^b
  let C := fun j : Nat => Nat.choose (u+j-1) j*U^j
  let f := fun j : Nat => (C j:Int)*(P:Int)^j
  have hPpos : 0<P := by unfold P;positivity
  have hu1 : 1≤u := by have := hu.1; omega
  have hf0 : 0<f 0 := by simp [f,C]
  have hcoef (j : Nat) (hj : j<k) : 2*C j<P := by
    have H := coefBound68 u j hu (by omega)
    have H1 := budget j hj
    have H2 : (2*Nat.choose (u+j-1) j)*U^j<p*p^(b-1) :=
      Nat.mul_lt_mul_of_lt_of_le (H.trans hp) H1 (by positivity)
    unfold C P
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)] at H2
    simpa [mul_assoc] using H2
  have hposC (j : Nat) : 0<C j := by
    unfold C
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos hU _)
  have hmono : ∀ j<k-1, f j<f (j+1) := by
    intro j hj
    have hc : (C j:Int)<P := by exact_mod_cast (show C j<P by have H := hcoef j (by omega);omega)
    have H := mul_lt_mul_of_pos_right hc (show 0<(P:Int)^j by positivity)
    have H1 : (1:Int)≤C (j+1) := by exact_mod_cast hposC (j+1)
    have H2 := mul_le_mul_of_nonneg_right H1 (show (0:Int)≤(P:Int)^(j+1) by positivity)
    dsimp [f]
    rw [pow_succ] at H2 ⊢
    nlinarith only [H,H2]
  obtain ⟨H1,H2⟩ := signedBounds66 f (k-1) hf0 hmono
  have hodd : Odd (k-1) := by rcases hke with ⟨r,hr⟩; exact ⟨r-1,by omega⟩
  have hsign : (-1:Int)^(k-1) = -1 := by
    obtain ⟨r,hr⟩ := hodd
    rw [hr,pow_add,pow_mul]
    norm_num
  rw [hsign,neg_one_mul,Nat.sub_add_cancel (by omega : 1≤k)] at H1 H2
  have he : negTail68 u k ((P:Int)*(U:Int))=altSum66 f k := by
    unfold negTail68 altSum66
    apply Finset.sum_congr rfl
    intro j hj
    unfold f C
    push_cast
    rw [mul_pow]
    ring
  change _ ∧ 2*(-negTail68 u k ((P:Int)*(U:Int)))<(P:Int)^k
  rw [he]
  refine ⟨H1,?_⟩
  have HH : (2:Int)*(C (k-1):Int)<P := by exact_mod_cast hcoef (k-1) (by omega)
  have hmul := mul_lt_mul_of_pos_right HH (show 0<(P:Int)^(k-1) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left H2 (show (0:Int)≤2 by decide)
  dsimp [f] at hmul2
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)] at hmul
  linarith only [hmul,hmul2]

theorem budgetLower68 (p q a b c d t u k : Nat)
    (hp : 970000000000000<p) (hb : 0<b) (htu : u≤t)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : 0<k) (hke : Even k) (hk40 : k≤40) (budget : ∀ j<k, (2^a)^j≤p^(b-1))
    (hkd : k*b≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (p^b)^k<2*3^(t-u) := by
  let P := p^b
  let U := 2^a
  let C := 3^(t-u)
  have H := shifted68 p q a b c d t u htu hx hy
  change C*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^k∣(C:Int)*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^k∣2^c*p^d := by
      unfold P
      rw [←pow_mul,Nat.mul_comm b k]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hkd) _
    have HH := Int.ofNat_dvd.mpr H0
    push_cast at HH
    have HE := congrArg Int.ofNat H
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at HE
    norm_num at HE
    have H1 : (C:Int)*(1+(P:Int)*(U:Int))^u-1=(2:Int)^c*(p:Int)^d := by linarith only [HE]
    rw [H1]
    exact HH
  have hD := recoverNegative68 (P:Int) (U:Int) (C:Int) u k hu hk40 hdiv
  obtain ⟨hS,hSb⟩ := budgetBounds68 p b U u k hp (by unfold U; positivity) hb hu hk hke hk40 budget
  have hC : (0:Int)<C := by unfold C; positivity
  have Hle := Int.le_of_dvd (show 0<(C:Int)-negTail68 u k ((P:Int)*(U:Int)) by linarith only [hC,hS]) hD
  exact_mod_cast (show (P:Int)^k<2*(C:Int) by linarith only [Hle,hSb])

theorem budgetExcl68 (p q a b c d t u k : Nat)
    (hp : 970000000000000<p) (hb : 0<b) (hca : c<a)
    (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hke : Even k) (hk40 : k≤40) (budget : ∀ j<k, (2^a)^j≤p^(b-1))
    (hkd : k*b≤d) (hbd : b*u≤d) (hgap : d-b*u<k*b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) : False := by
  have H := budgetLower68 p q a b c d t u k hp hb htu hu hk hke hk40 budget hkd hx hy
  have H' := shiftUpper68 p q a b c d t u (by omega) hca (by have := hu.1; omega) htu hbd hx hy
  have H1 := Nat.mul_lt_mul_of_pos_left H' (by decide : 0<(2:Nat))
  have H2 : 2*p^(d-b*u)≤p^(d-b*u+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have H3 : p^(d-b*u+1)≤p^(k*b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [←pow_mul,Nat.mul_comm b k] at H
  exact (not_lt_of_ge ((H1.trans_le H2).trans_le H3).le) H

theorem chooseBudget68 (b d u K : Nat) (hb : 6≤b) (hK : 0<K) (hKe : Even K) (hK40 : K≤40)
    (hu3 : 3≤u) (hu15 : u≤15)
    (hbd : (u+2)*b<d)
    (hgap : d<K*b+b*u) :
    ∃ k : Nat, 0<k ∧ Even k ∧ k≤40 ∧ k≤K ∧ k*b≤d ∧ d-b*u<k*b := by
  let m := d/(2*b)
  let j := 2*m
  let k := min K j
  have hbpos : 0<b := by omega
  have hM : (2*b)*m≤d := by unfold m; exact Nat.mul_div_le d (2*b)
  have hR : d<(2*b)*(m+1) := by
    have H := Nat.mod_add_div d (2*b)
    have H' := Nat.mod_lt d (by omega : 0<2*b)
    change d%(2*b)+(2*b)*m=d at H
    nlinarith only [H,H']
  have hjD : j*b≤d := by unfold j; nlinarith only [hM]
  have hjgap : d<j*b+2*b := by unfold j; nlinarith only [hR]
  have hjpos : 0<j := by
    by_contra! h
    have H : j=0 := by omega
    rw [H] at hjgap
    rw [zero_mul,zero_add] at hjgap
    have H2 := Nat.mul_le_mul_right b (show 2≤u+2 by omega)
    omega
  have kpos : 0<k := lt_min hK hjpos
  have kbe : Even k := by
    unfold k
    rcases le_total K j with H|H
    · simpa [min_eq_left H] using hKe
    · rw [min_eq_right H]
      exact ⟨m,by unfold j; omega⟩
  have hkb : k≤K := min_le_left _ _
  have hkj : k≤j := min_le_right _ _
  have hkD : k*b≤d := (Nat.mul_le_mul_right b hkj).trans hjD
  have hk40 : k≤40 := hkb.trans hK40
  have hbdu : b*u≤d := by
    have H := Nat.mul_le_mul_right b (show u≤u+2 by omega)
    nlinarith only [H,hbd]
  have hkd : d-b*u<k*b := by
    have H : d-b*u+b*u=d := Nat.sub_add_cancel hbdu
    rcases le_total K j with Hbj|Hbj
    · have Hk : k=K := min_eq_left Hbj
      rw [Hk]
      omega
    · have Hk : k=j := min_eq_right Hbj
      rw [Hk]
      have HH := Nat.mul_le_mul_right b (show 2≤u by omega)
      nlinarith only [H,hjgap,HH]
  exact ⟨k,kpos,kbe,hk40,hkb,hkD,hkd⟩


theorem powBudget68 (p U b m k : Nat) (hp : 0<p) (hU : 0<U)
    (hsmall : U^m≤p) (hk : k≤m*(b-1)+1) :
    ∀ j<k, U^j≤p^(b-1) := by
  intro j hj
  have H : j≤m*(b-1) := by omega
  calc
    U^j ≤ U^(m*(b-1)) := Nat.pow_le_pow_right hU H
    _ = (U^m)^(b-1) := by rw [pow_mul]
    _ ≤ p^(b-1) := Nat.pow_le_pow_left hsmall _

theorem heightRestriction68 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 6∣b) (hb0 : 0<b) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hca : c<a) (htu : 2*u<t) (hbd : (u+2)*b<d)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) :
    (b=6∧p<(2^a)^7 ∨ b=12∧p<(2^a)^2) ∧
       b*b+b*u≤d ∧ d<195+u*(b+1) := by
  obtain ⟨hb',hl,hh⟩ := finiteLowHeight68 p q a b c d t u hp hpmin hq hq11 hb hb0 hu hca htu hbd hcd hod h3d hheight hx hy htern
  have Hbu : b*u≤d := by
    have H := Nat.mul_le_mul_right b (show u≤u+2 by omega)
    nlinarith only [H,hbd]
  refine ⟨?_,hl,hh⟩
  rcases hb' with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    by_contra! h
    have Hgap : d<36*6+6*u := by
      have H := hu.2.1
      omega
    obtain ⟨k,hk,hke,hk40,hk36,hkd,hkg⟩ := chooseBudget68 6 d u 36 (by decide)
      (by decide) (by decide) (by decide) hu.1 hu.2.1 hbd Hgap
    have Hbudget := powBudget68 p (2^a) 6 7 k hp.pos (by positivity) h (by omega)
    exact budgetExcl68 p q a 6 c d t u k hpmin (by decide) hca (by omega) hu hk hke hk40 Hbudget hkd Hbu hkg hx hy
  · right
    refine ⟨rfl,?_⟩
    by_contra! h
    have Hgap : d<22*12+12*u := by
      have H := hu.2.1
      omega
    obtain ⟨k,hk,hke,hk40,hk22,hkd,hkg⟩ := chooseBudget68 12 d u 22 (by decide)
      (by decide) (by decide) (by decide) hu.1 hu.2.1 hbd Hgap
    have Hbudget := powBudget68 p (2^a) 12 2 k hp.pos (by positivity) h (by omega)
    exact budgetExcl68 p q a 12 c d t u k hpmin (by decide) hca (by omega) hu hk hke hk40 Hbudget hkd Hbu hkg hx hy
#print axioms Stage68.heightRestriction68
#print axioms Stage68.budgetBounds68
#print axioms Stage68.budgetLower68
#print axioms Stage68.budgetExcl68
end Stage68
