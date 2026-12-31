import InverseBridge61
namespace Stage61
set_option maxHeartbeats 0

/-- Normalization of the inverse branch, from the explicit prior
    structural consequences.  The Bennett corollary is used only
    for the new coprimality d.Coprime u. -/
theorem inverseFamily61 (H : BennettSmallGap61) (p q a b c d t u : Nat)
    (hp : 5≤p) (hb : 6≤b) (hbe : 2∣b) (hdo : d%2=1)
    (hc : 3≤c) (hca : c<a) (hdb : 3*b≤d)
    (hq : p^b<q) (ht : t<2*p) (htu : 2*u<t)
    (hu3 : 3≤u) (huo : u%2=1)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    let g := b.gcd d
    let B := b/g
    let D := d/g
    let J := a*D-c*B
    d.Coprime u ∧ 0<J ∧ 3*D<q ∧
    (∃ Q L : Int, (2:Int)^J=(q:Int)*Q-1 ∧ Q%(q:Int)=3*(D:Int) ∧
      2*Q-6*(D:Int)+9*(D:Int)*((D:Int)-1)*(q:Int)=(q:Int)^2*L) ∧
    (∃ Q R L : Int, (3:Int)^(t-u)=1+(p:Int)^b*Q ∧
      Q+(u:Int)*2^a=(p:Int)^b*R ∧
      2*Q+2*(u:Int)*2^a-(u:Int)*((u:Int)+1)*(2:Int)^(2*a)*(p:Int)^b=(p:Int)^(2*b)*L) := by
  let g := b.gcd d
  let B := b/g
  let D := d/g
  let J := a*D-c*B
  have hg : 0<g := Nat.gcd_pos_of_pos_left d (by omega)
  have hBg : B*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hDg : D*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hBpos : 0<B := by
    by_cases h : B=0
    · rw [h,Nat.zero_mul] at hBg;omega
    · exact Nat.pos_of_ne_zero h
  have hDB : B≤D := by
    by_cases h : B≤D
    · exact h
    · have hlt := Nat.mul_lt_mul_of_pos_right (show D<B by omega) hg
      rw [hBg,hDg] at hlt
      omega
  have hparity : D%2=1 ∧ g%2=1 := by
    have H := congrArg (fun x => x%2) hDg
    change (D*g)%2=d%2 at H
    rw [Nat.mul_mod,hdo] at H
    have hd := Nat.mod_lt D (by decide : 0<2)
    have hg' := Nat.mod_lt g (by decide : 0<2)
    have H1 : D%2=0 ∨ D%2=1 := by omega
    have H2 : g%2=0 ∨ g%2=1 := by omega
    rcases H1 with h|h <;> rcases H2 with h'|h' <;>
      rw [h,h'] at H <;> try contradiction
    exact ⟨h,h'⟩
  have hB : 2∣B := by
    have H := congrArg (fun x => x%2) hBg
    change (B*g)%2=b%2 at H
    rw [Nat.mul_mod,hparity.2,Nat.mul_one,Nat.mod_mod,Nat.mod_eq_zero_of_dvd hbe] at H
    exact Nat.dvd_of_mod_eq_zero H
  have hrel : d*B=b*D := by
    calc
      _ = (D*g)*B := by rw [hDg]
      _ = (B*g)*D := by ac_rfl
      _ = _ := by rw [hBg]
  have hlt : c*B<a*D := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hca hBpos)
    (Nat.mul_le_mul_left a hDB)
  have hJ : J+c*B=a*D := Nat.sub_add_cancel (Nat.le_of_lt hlt)
  have hDle : D≤d := Nat.div_le_self _ _
  have hq1 : 1≤q := by omega
  change d.Coprime u ∧ 0<J ∧ 3*D<q ∧ _ ∧ _
  refine ⟨coprimeDU61 H p q c d t u hp hq1 hc (by omega) hu3 huo hy, ?_, ?_, ?_, ?_⟩
  · dsimp [J];omega
  · exact normalizedDsmall61 p q b c d t u D hp hb hq ht htu hy hDle
  · exact inverseQOriginal61 p q a b c d t u B D J hp hb hq ht htu hu3 hB hparity.1 hDle hJ hrel hx hy
  · exact inversePOriginal61 p q a b c d t u (by omega) (by omega) hdb hx hy

#print axioms Stage61.inverseFamily61
end Stage61
