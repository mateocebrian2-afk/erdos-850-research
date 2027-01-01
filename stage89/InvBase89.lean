import Gap85

namespace Stage89
open Real

/-- All arithmetic hypotheses of the independent interpolation argument. -/
structure Narrow89 (p d M E T : ℕ) : Prop where
  hp : p.Prime
  hd : 0<d
  hm : 0<M
  he : 0<E
  ht : 0<T
  hpL : 30000000 < log p
  lower : 45.97 < log d
  upper : log d < 0.83*log p
  mlo : 0.99*(d:ℝ) ≤ M
  mhi : M ≤ d
  eb : (E:ℝ)*log 2 ≤ d*log p
  tb : (T:ℝ) ≤ (log d+4)^2 * log p
  pos : 0 < (M:ℝ)*log p-E*log 2-T*log 3
  gap : (M:ℝ)*log p-E*log 2-T*log 3 < exp (-2000000000*(⌈log d⌉₊:ℝ)^6*log p)

end Stage89
