import Filter96
namespace Stage96
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
theorem table96 : rejected96 pool96 = true := by decide +kernel
end Stage96
