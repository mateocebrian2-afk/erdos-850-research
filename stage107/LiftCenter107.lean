import Center107

/-! Exact local shape at any prime whose central multiplicity grows by more than six. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1500000

theorem liftCenter107 {x y B K s q : ℕ} (hB : 0<B) (hb : y+1=(x+1)*B)
    (he : s*B+K=(K+s)*(x+1)^2) (hq : rise106 x y 1 q 6) (hs : ¬q∣s) :
    let a := (x+1).factorization q
    ∃ Z M V : ℕ, 0<a ∧ x+1=q^a*Z ∧ K=q^(2*a)*M ∧ B=q^(5*a+1)*V ∧
      ¬q∣Z ∧ ¬q∣M ∧ s*q^(3*a+1)*V+M=(K+s)*Z^2 := by
  let a := (x+1).factorization q
  have hp := hq.1
  have ha : 0<a := hp.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
  have hv := hq.2.2
  rw [hb,Nat.factorization_mul (by omega) hB.ne',Finsupp.add_apply] at hv
  obtain ⟨Z,hZ⟩ := (hp.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mpr
    (le_refl a)
  have hn : ¬q∣Z := by
    intro hd
    have hh : q^(a+1)∣x+1 := by rw [hZ,pow_succ];exact mul_dvd_mul_left _ hd
    have hle : a+1≤a := (hp.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp hh
    omega
  have hd : q^(5*a+1)∣B := (hp.pow_dvd_iff_le_factorization hB.ne').mpr (by unfold a;omega)
  have hd' : q^(2*a)∣K := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right
      ((pow_dvd_pow q (show 2*a≤5*a+1 by omega)).trans hd) s)).mp
    rw [he,hZ,mul_pow,←pow_mul,mul_comm 2]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨M,hM⟩ := hd'
  obtain ⟨V,hV⟩ := hd
  have heq : s*q^(3*a+1)*V+M=(K+s)*Z^2 := by
    apply Nat.mul_left_cancel (show 0<q^(2*a) from pow_pos hp.pos _)
    calc
      _ = s*B+K := by rw [hM,hV,show 5*a+1=2*a+(3*a+1) by omega,pow_add];ring
      _ = _ := by rw [he,hZ,mul_pow,←pow_mul,mul_comm 2];ring
  have hnm : ¬q∣M := by
    intro hm
    have hdq : q∣(K+s)*Z^2 := by
      rw [←heq]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _) hm
    have hdq' : q∣K+s := (hp.dvd_mul.mp hdq).resolve_right (fun h => hn (hp.dvd_of_dvd_pow h))
    exact hs ((Nat.dvd_add_right (show q∣K by rw [hM];exact dvd_mul_of_dvd_right hm _)).mp hdq')
  exact ⟨Z,M,V,ha,hZ,hM,hV,hn,hnm,heq⟩
end Stage107
