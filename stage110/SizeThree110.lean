import PeriodThree110

/-! Any divisor supported on high central primes is logarithmically bounded,
including the product of their entire powers in the lower center. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2200000

theorem sizeThree110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    (∀ W : ℕ, W∣x+1 → (∀ p : ℕ, p.Prime → p∣W → p∣K) → W≤2*(M-1)*L^2) ∧
    (∀ G : ℕ, G∣x+1 → (∀ p : ℕ, p.Prime → p∣G →
      2*(x+1).factorization p≤((y+1)/(x+1)).factorization p) →
      G<3*Nat.log 2 M*L) := by
  let M := (t+1)/3
  let L := Nat.log 2 (8*(x+1)^3)
  obtain ⟨a,c,u,v,ha,hc,hu,hv,hal,hcl,hul,hne,_,hw,hg⟩ :=
    periodThree110 hx hxy hs hd ht hred h3 h9 hn
  change a≤L at hal
  change c≤L at hcl
  change 2^(u+v)≤M at hul
  constructor
  · intro W hdv hs'
    have hm : 0<M-1 := by
      have hh := Nat.one_lt_pow (show u+v≠0 by omega) (by decide : 1<2)
      omega
    apply (Nat.le_of_dvd (show 0<(M-1)*(2*(a*c)) by positivity) (hw W hdv hs')).trans
    change _≤2*(M-1)*L^2
    rw [pow_two,mul_comm 2 (M-1),mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hal hcl))
  intro G hdv hs'
  have he := hg G hdv hs'
  have hlog := Nat.le_log_of_pow_le (by decide : 1<2) hul
  have hlt : u*c<Nat.log 2 M*L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hcl)
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hlt' : v*a<Nat.log 2 M*L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hal)
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  change G<3*Nat.log 2 M*L
  rw [mul_assoc]
  by_contra! h
  have := he.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem supportThree110 {X K : ℕ} (hx : 0<X) (hk : 0<K) :
    let W := X.gcd (K^X)
    let F := X/W
    0<W ∧ W∣X ∧ W*F=X ∧ (∀ p : ℕ, p.Prime → p∣W → p∣K) ∧ F.Coprime K := by
  intro W F
  have hw : 0<W := Nat.gcd_pos_of_pos_left _ hx
  have hwX : W∣X := Nat.gcd_dvd_left _ _
  have he : W*F=X := Nat.mul_div_cancel' hwX
  have hf : 0<F := Nat.pos_of_mul_pos_left (a:=W) (by omega)
  refine ⟨hw,hwX,he,fun p hp h => hp.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right X (K^X))),?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpf hpk
  have hh := hp.factorization_pos_of_dvd hf.ne' hpf
  have hk' := hp.factorization_pos_of_dvd hk.ne' hpk
  have hlt := Nat.factorization_lt p hx.ne'
  have he' : (W*F).factorization p=X.factorization p := by rw [he]
  rw [Nat.factorization_mul hw.ne' hf.ne',Finsupp.add_apply] at he'
  have hval : W.factorization p=X.factorization p := by
    unfold W
    rw [Nat.factorization_gcd hx.ne' (by positivity),Finsupp.inf_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact min_eq_left (hlt.le.trans (Nat.le_mul_of_pos_right _ hk'))
  omega
end Stage110
