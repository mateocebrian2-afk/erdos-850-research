import Fast34
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem fastcheck (i : Fin 16) (r v : Fin 2) (H : ∀ i r v, fastTotal i (rval i r) (tval i v) ≤ 71.10405+1.209*(rval i r-11.69)) : total i (rval i r) (tval i v) ≤ 71.10405+1.209*(rval i r-11.69) :=
  (total_le _ _ _).trans (H i r v)
end Cubic850.N32.Corners34
