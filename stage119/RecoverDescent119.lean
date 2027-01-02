import SeedDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

private theorem supportedDescent119 {B d : ℕ} {S : Finset ℕ}
    (hd : supported114 B d) (hs : ∀ p ∈ S, Nat.Prime p ∧ p∣B ∧ ¬p∣d) (e : ℕ → ℕ) :
    supported114 B (d*mon118 S e) := by
  unfold mon118
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,mul_one] using hd
  | @insert p s hps ih =>
    obtain ⟨hp,hpb,_⟩ := hs p (Finset.mem_insert_self _ _)
    have ht := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hps,mul_left_comm,mul_comm (p^_)]
    exact extend117 ht hp.pos hpb _

theorem recoverDescent119 {u v z : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118} {y : exps118}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (h : seedProfile118 f S c d E z)
    (hs : ∀ i, term118 S (fun j => c j*d j) y i ≡ valueProfile118 S c d E (2*u*(v*pool114 u v)) i
      [MOD 2*u*(v*pool114 u v)])
    (he : ∀ M, curveProfile118 u v M (term118 S (fun j => c j*d j) y)) :
    match113 u v := by
  let P := pool114 u v
  let T := term118 S (fun j => c j*d j) y
  let A := fun i => d i*mon118 (S i) (y i)
  have hp0 : 0<P := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  apply (bounded116 hu hv hc hne hp0 (dvd_refl _)).mpr
  refine ⟨A 0,?_⟩
  intro k hk
  let M := P^k
  let N := 4*u*(v*M)
  have hm : 0<M := pow_pos hp0 _
  have hd : P∣M := dvd_pow_self _ hk.ne'
  have hn : 0<N := Nat.mul_pos (Nat.mul_pos (by decide) hu) (Nat.mul_pos hv hm)
  have hd' : 2*u*(v*P)∣N := Nat.mul_dvd_mul (Nat.mul_dvd_mul (by decide) (dvd_refl u))
    (Nat.mul_dvd_mul (dvd_refl v) hd)
  obtain ⟨hf,_,_,_,hl,hg,hz⟩ := h
  obtain ⟨w,hw,hb⟩ := linearProfile118 hu hn hd' ((hs 0).trans (hz 0)) ((hs 2).trans (hz 2))
  have hs' (i : Fin 3) : supported114 (base114 u v i.val) (A i) ∧
      A i ≡ target114 w u v i.val [MOD M] := by
    obtain ⟨hc0,hcv,hs0,_,hb0⟩ := hf i
    refine ⟨supportedDescent119 hs0 hb0 _,?_⟩
    have hc' : (poly112 w u v i.val).gcd v=c i :=
      (polyProfile118 (u:=u) (v:=v) (i:=i.val)
        (hw.of_dvd (dvd_mul_right _ _))).gcd_eq.trans (hg i)
    apply Nat.ModEq.mul_left_cancel' hc0.ne'
    rw [show c i*target114 w u v i.val=poly112 w u v i.val by
      unfold target114;rw [←hc',Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)],
      show c i*A i=T i by unfold T term118 A mon118;rw [mul_assoc]]
    exact (inverseProfile118 hu (he N) hb i).of_dvd (Nat.mul_dvd_mul hcv (dvd_refl _))
  have hr := rebuildProfile118 hm hd (direct116 hp0 (dvd_refl _) hv hw.symm hl)
    (fun i => (exactScreen114 hm (fun _ _ hp => hp.trans
      ((baseDvd114 _ _ i.val).trans hd))).mpr ⟨A i,hs' i⟩)
  exact ⟨w,0,A 0,by decide,hr,le_rfl,hs' 0⟩

end Stage119
