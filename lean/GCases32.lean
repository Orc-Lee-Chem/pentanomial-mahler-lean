import GList
namespace Graeffe
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem c32 : lowCheck 32 11 12501 10000 := by decide +kernel
theorem c33 : lowCheck 33 11 12501 10000 := by decide +kernel
theorem c34 : lowCheck 34 11 12501 10000 := by decide +kernel
theorem c35 : lowCheck 35 11 12501 10000 := by decide +kernel
theorem c36 : lowCheck 36 11 12501 10000 := by decide +kernel
theorem c37 : lowCheck 37 11 12501 10000 := by decide +kernel
theorem c38 : lowCheck 38 11 12501 10000 := by decide +kernel

end Graeffe
