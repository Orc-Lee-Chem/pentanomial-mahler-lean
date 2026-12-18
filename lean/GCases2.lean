import GList
namespace Graeffe
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem c2 : lowCheck 2 3 12501 10000 := by decide +kernel
theorem c3 : lowCheck 3 6 12501 10000 := by decide +kernel
theorem c4 : lowCheck 4 7 12501 10000 := by decide +kernel
theorem c5 : lowCheck 5 10 121 100 := by decide +kernel
theorem h5 : highCheck 5 10 122 100 := by decide +kernel
theorem c7 : lowCheck 7 8 12501 10000 := by decide +kernel
theorem c8 : lowCheck 8 7 12501 10000 := by decide +kernel
theorem c9 : lowCheck 9 8 12501 10000 := by decide +kernel
theorem c10 : lowCheck 10 9 12501 10000 := by decide +kernel
theorem c11 : lowCheck 11 11 12501 10000 := by decide +kernel
theorem c12 : lowCheck 12 12 124 100 := by decide +kernel
theorem h12 : highCheck 12 12 125 100 := by decide +kernel
theorem c13 : lowCheck 13 9 12501 10000 := by decide +kernel
theorem c14 : lowCheck 14 9 12501 10000 := by decide +kernel
theorem c15 : lowCheck 15 9 12501 10000 := by decide +kernel
theorem c16 : lowCheck 16 10 12501 10000 := by decide +kernel
theorem c17 : lowCheck 17 10 12501 10000 := by decide +kernel
theorem c18 : lowCheck 18 11 12501 10000 := by decide +kernel
theorem c19 : lowCheck 19 10 12501 10000 := by decide +kernel

end Graeffe
