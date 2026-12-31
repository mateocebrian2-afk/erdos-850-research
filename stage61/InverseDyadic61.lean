import Binary55
import Logic50
namespace Stage61
open Stage55
set_option maxHeartbeats 0

/-- Exact elementary 2-adic period, with an explicit quotient. -/
theorem threePeriodPower61 (n : Nat) :
    ∃ z : Nat, 3^(2^(n+1))=1+2^(n+3)*z := by
  induction n with
  | zero => exact ⟨1,by decide⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+2^(n+2)*z^2,?_⟩
    rw [show n+1+1=(n+1)+1 by omega,Nat.pow_succ 2 (n+1),Nat.pow_mul,hz]
    have h1 : 2^(n+1+3)=2*2^(n+3) := by
      rw [show n+1+3=(n+3)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    have h2 : 2^(n+3)=2*2^(n+2) := by
      rw [show n+3=(n+2)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [h1,h2]
    grind

theorem threePeriod61 (c : Nat) (hc : 3≤c) :
    3^(2^(c-1))%2^(c+1)=1 := by
  obtain ⟨z,h⟩ := threePeriodPower61 (c-2)
  rw [show c-2+1=c-1 by omega,show c-2+3=c+1 by omega] at h
  rw [h,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤c+1 by omega);omega)

theorem inverseBinary61 (p a b c d E u : Nat)
    (hp : p%2=1) (hc : 3≤c) (hca : c<a)
    (hlink : 3^E*(2^a*p^b+1)^u=2^c*p^d+1) :
    (3^E)%2^(c+1)=2^c+1 := by
  let m := 2^(c+1)
  have hm : 1<m := by dsimp [m];have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤c+1 by omega);omega
  have haD : m∣2^a*p^b := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)
  have hx : (2^a*p^b+1)%m=1 := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd haD,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hm]
  have hpow : (2^a*p^b+1)^u%m=1%m := by
    apply powEqOne55
    rw [hx,Nat.mod_eq_of_lt hm]
  have H := congrMul55 m ((2^a*p^b+1)^u) 1 (3^E) hpow
  rw [Nat.mul_comm _ (3^E),hlink,Nat.one_mul] at H
  have hp2 : p^d%2=1 := by rw [Nat.pow_mod,hp];simp
  have hY : (2^c*p^d)%m=2^c := by
    unfold m
    rw [Nat.pow_succ,Nat.mul_mod_mul_left,hp2,Nat.mul_one]
  have hlt : 2^c+1<m := by
    have H := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤c by omega)
    dsimp [m]
    rw [Nat.pow_succ]
    omega
  rw [Nat.add_mod,hY,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hlt] at H
  exact H.symm

/-- The inverse orientation has exact v₂(E)=c-2, not a-2.
    The divisibility part is an inherited structural fact; the upper
    bound follows directly from the two equations. -/
theorem inverseDyadicExact61 (p a b c d E u : Nat)
    (hp : p%2=1) (hc : 3≤c) (hca : c<a)
    (hdy : 2^(c-2)∣E)
    (hlink : 3^E*(2^a*p^b+1)^u=2^c*p^d+1) :
    2^(c-2)∣E ∧ ¬2*2^(c-2)∣E := by
  refine ⟨hdy,?_⟩
  intro hd
  have he : 2*2^(c-2)=2^(c-1) := by
    rw [Nat.mul_comm 2,←Nat.pow_succ,show (c-2).succ=c-1 by omega]
  rw [he] at hd
  have hm : 1<2^(c+1) := by have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤c+1 by omega);omega
  have H := Stage50.powerPeriod 3 (2^(c-1)) E (2^(c+1)) hm (threePeriod61 c hc)
  rw [Nat.mod_eq_zero_of_dvd hd,Nat.pow_zero,Nat.mod_eq_of_lt hm,inverseBinary61 p a b c d E u hp hc hca hlink] at H
  have hv := Nat.pow_pos (by decide : 0<2) (n:=c)
  omega

/-- Domain fact for the finite dyadic part of a projected period. -/
theorem shape4096_61 : ∀ g : Fin 4097, g.val∣4096 →
    ∀ c : Fin 14, 3≤c.val → ¬g.val∣2^(c.val-2) → 2*2^(c.val-2)∣g.val := by native_decide

def invBitDigit61 (A S n j e c : Nat) : Bool :=
  let v := 2^(c-2)
  e%v==0 && e%(2*v)!=0 && j%(n.gcd S)==(A*c)%(n.gcd S)

/-- The correct inverse dyadic filter uses c and the right projected
    component S. Unlike the descending checker, it does not impose
    J+Sa≡0 mod gcd(n,A) at a known small a, nor assume E is 0 mod 8. -/
def invBinaryAccept61 (A S n j e : Nat) : Bool :=
  e%(n.gcd 4096)==0 ||
  (List.range 14).any (fun c => c≥3 && invBitDigit61 A S n j e c)

theorem invBinarySound61 (A S n j E a c : Nat)
    (hc : 3≤c) (hE : 2^(c-2)∣E) (hNot : ¬2*2^(c-2)∣E)
    (hj : (j+S*a)%n=(A*c)%n) :
    invBinaryAccept61 A S n j (E%n)=true := by
  let g := n.gcd 4096
  have hgn : g∣n := Nat.gcd_dvd_left _ _
  have hgd : g∣4096 := Nat.gcd_dvd_right _ _
  by_cases hz : (E%n)%g=0
  · simp [invBinaryAccept61,g] at hz ⊢
    exact Or.inl hz
  · have hnot : ¬g∣E := by
      intro hd
      apply hz
      rw [Nat.mod_mod_of_dvd _ hgn,Nat.mod_eq_zero_of_dvd hd]
    have hlt : c<14 := by
      by_cases h : 14≤c
      · exact False.elim (hnot (Nat.dvd_trans hgd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 12≤c-2)) hE)))
      · omega
    let v := 2^(c-2)
    have hvg : ¬g∣v := fun h => hnot (Nat.dvd_trans h hE)
    have hglt : g<4097 := Nat.lt_succ.mpr (Nat.le_of_dvd (by decide : 0<4096) hgd)
    have h2vg := shape4096_61 ⟨g,hglt⟩ hgd ⟨c,hlt⟩ hc hvg
    have h2vn := Nat.dvd_trans h2vg hgn
    have hvn := Nat.dvd_trans (Nat.dvd_mul_left v 2) h2vn
    have hev : (E%n)%v=0 := by rw [Nat.mod_mod_of_dvd _ hvn,Nat.mod_eq_zero_of_dvd hE]
    have he2v : (E%n)%(2*v)≠0 := by
      rw [Nat.mod_mod_of_dvd _ h2vn]
      exact mt Nat.dvd_of_mod_eq_zero hNot
    have hgs := Nat.gcd_dvd_left n S
    have hjs := congrReduce55 hgs hj
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right n S) (Nat.dvd_mul_right S a)),Nat.add_zero,Nat.mod_mod] at hjs
    have hdigit : invBitDigit61 A S n j (E%n) c=true := by
      unfold invBitDigit61
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      exact ⟨⟨hev,he2v⟩,hjs⟩
    unfold invBinaryAccept61
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact Or.inr ⟨c,List.mem_range.mpr hlt,hc,hdigit⟩

#print axioms Stage61.inverseDyadicExact61
#print axioms Stage61.invBinarySound61
end Stage61
