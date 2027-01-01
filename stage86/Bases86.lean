import Grid85
namespace Stage86
open Real Stage85
/-- X = p^j * xn / xd and Y = yn / yd. -/
structure Bases86 (p M E T H : ℕ) where
  S : ℕ
  j : ℕ
  xn : ℕ
  xd : ℕ
  yn : ℕ
  yd : ℕ
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hab : a+b ≤ 3.82
  hbc : b*(1+c) ≤ 1.81
  hc' : c ≤ 1.46
  hj : 0<j
  hj' : j≤H
  hg : Nat.gcd M S ≤ 3*H
  hS : (S:ℝ) ≤ c*M*log p
  hxn : (xn:ZMod p)≠0
  hxd : (xd:ZMod p)≠0
  hyn : (yn:ZMod p)≠0
  hyd : (yd:ZMod p)≠0
  sigX : (j:ℝ)*log p+log xn+log xd ≤ a*H*log p
  sigY : log yn+log yd ≤ b*H
  eq : (j:ℝ)*log p+log xn-log xd =
    (S:ℝ)/M*(log yn-log yd)+(j:ℝ)*(M*log p-E*log 2-T*log 3)/M
end Stage86
