import Main115

/-! Any support transfer can use the omitted prime from the opposite
endpoint. It can change with that prime. The denominator is arbitrary. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2400000

def transmitFamily116 (u v m : ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 0<n → (∀ p : ℕ, p.Prime → p∣n → p∣v ∨ Q p) →
    n ≡ v [MOD u] → n ≡ v [MOD m]

theorem omitFamily116 {u v m M x : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hm : m∣M) (hl : layer114 u v M x)
    (hD : transmitFamily116 u v m (fun p => p∣u-v+(v-u)))
    (hE : ∀ l : ℕ, l.Prime → l∣2*u+v →
      transmitFamily116 u v m (fun p => p∣2*u+v ∧ p≠l)) : m∣2*u := by
  apply second115 (x:=x) (v:=v)
  intro i hi
  have hb := (baseDvd114 u v i).trans hd
  obtain ⟨n,hn,he⟩ := (exactScreen114 hM (fun _ _ h => h.trans hb)).mp (hl.2.1 i hi).1
  let c := (poly112 x u v i).gcd v
  have hc : 0<c := Nat.gcd_pos_of_pos_right _ hv
  have hm' : c*n ≡ poly112 x u v i [MOD M] := by
    have hh := he.mul_left c
    rwa [target114,show c*(poly112 x u v i/(poly112 x u v i).gcd v)=poly112 x u v i from
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
  have huM : u∣M := (show u∣pool114 u v by
    unfold pool114;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _).trans hd
  have hu : c*n ≡ v [MOD u] := by
    apply (hm'.of_dvd huM).trans
    unfold poly112
    split_ifs <;> exact Nat.ModEq.self_mul_add
  apply (hm'.of_dvd hm).symm.trans
  have hdv : c∣v := Nat.gcd_dvd_right _ _
  have split (p : ℕ) (hp : p.Prime) (hdp : p∣c*n) : p∣v ∨ p∣n :=
    (hp.dvd_mul.mp hdp).imp_left fun h => h.trans hdv
  by_cases hi1 : i=1
  · apply hD _ (Nat.mul_pos hc hn.1) _ hu
    intro p hp h
    exact (split p hp h).imp_right fun hh => by
      simpa only [base114,hi1,↓reduceIte] using hn.2 p hp hh
  let j := 2-i
  have hj : j≤2 := by unfold j;omega
  have hij : i≠j := by unfold j;omega
  have hj1 : j≠1 := by unfold j;omega
  obtain ⟨hh,hg,_⟩ := hl.2.1 j hj
  obtain ⟨l,hlp,hlg⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hle : l∣2*u+v := by simpa only [base114,hj1,↓reduceIte] using hh.1.2 l hlp hlg
  have hco := hl.2.2 i j hi hj hij
  rw [←he.gcd_eq] at hco
  apply hE l hlp hle _ (Nat.mul_pos hc hn.1) _ hu
  intro p hp h
  apply (split p hp h).imp_right
  intro ht
  refine ⟨by simpa only [base114,hi1,↓reduceIte] using hn.2 p hp ht,?_⟩
  rintro rfl
  have hh' := Nat.dvd_gcd (Nat.dvd_gcd ht (hlg.trans (Nat.gcd_dvd_right _ _))) hlg
  rw [hco.gcd_eq_one] at hh'
  exact hp.not_dvd_one hh'

theorem excludeFamily116 {u v m : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hm : 0<m) (hbad : ¬ m∣2*u)
    (hD : transmitFamily116 u v m (fun p => p∣u-v+(v-u)))
    (hE : ∀ l : ℕ, l.Prime → l∣2*u+v →
      transmitFamily116 u v m (fun p => p∣2*u+v ∧ p≠l)) :
    ¬ match113 u v := by
  intro h
  obtain ⟨hne,hl⟩ := allDepth114 hu hv hc h
  have hp := (poolSize114 hu hv hne).1
  have hs : 0<m*pool114 u v := Nat.mul_pos hm (by omega)
  obtain ⟨x,_,hx⟩ := hl _ hs (dvd_mul_left _ _)
  exact hbad (omitFamily116 hv hs (dvd_mul_left _ _) (dvd_mul_right _ _) hx hD hE)

end Stage116
