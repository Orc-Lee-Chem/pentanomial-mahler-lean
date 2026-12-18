import DGrid
import GridSum
import SpectralBridge
open Finset Real Spectral NewtonTrace MeasureLT
namespace Dbl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem uniform (m : ℕ) (hm : 43 ≤ m) : (223250:ℝ)/1000000*m < total m := by
  by_cases h : m < 100
  · exact middle m hm h
  have g := compare_grid m 384 (by omega) (by decide)
  have he := mul_lt_mul_of_pos_left grid_384 (show (0:ℝ)<m by exact_mod_cast (show 0<m by omega))
  have a : (100:ℝ) ≤ m := by exact_mod_cast (show 100 ≤ m by omega)
  push_cast at g he
  linarith only [a,g,he]

theorem spectral_sharp (m : ℕ) (hm : 43 ≤ m) :
    223250/1000000 < ∑ i ∈ range ((m-1)/3), spectralTerm m ((i:ℝ)+1) := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  apply lt_of_mul_lt_mul_right _ mp.le
  apply (uniform m hm).trans_le
  rw [mul_comm _ (m:ℝ),mul_sum]
  apply sum_le_sum
  intro i hi
  have h : 3*(((i:ℝ)+1)/m)<1 := by
    rw [← mul_div_assoc,div_lt_iff₀ mp,one_mul]
    exact_mod_cast (show 3*(i+1)<m by have := mem_range.mp hi;omega)
  rw [funG,ite_eq_left h,div_mul_eq_mul_div]
  exact price_uniform _ _ (by exact_mod_cast (show 2 ≤ m by omega))

theorem all_large (n : ℕ) (hn : 44 ≤ n) : 12501/10000 < (family n).mahlerMeasure := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact from_sharp_log _ (by omega)
    ((spectral_sharp m (by omega)).trans_le (spectrum m (by omega)))

end Dbl
