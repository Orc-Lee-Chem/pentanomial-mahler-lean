import Spectral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp

open Real
namespace Spectral

theorem sinh_convex : ConvexOn ℝ (Set.Ici 0) sinh := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
    differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh, interior_Ici]
  intro x hx y hy hxy
  exact cosh_le_cosh.mpr (by rw [abs_of_pos (Set.mem_Ioi.mp hx),
    abs_of_pos (Set.mem_Ioi.mp hy)]; exact hxy)

theorem sinh_contract {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    sinh (u*t) ≤ u*sinh t := by
  have H := sinh_convex.2 (show t ∈ Set.Ici (0:ℝ) from ht)
    (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) hu (sub_nonneg.mpr hu1)
    (show u + (1-u) = 1 by ring)
  simpa only [smul_eq_mul, mul_zero, add_zero, sinh_zero] using H

theorem sinh_seven_eighths : sinh (7/8) ≤ 1 := by
  have e : exp (7/8) < 12/5 := by
    have H : exp (7/8)^8 < (12/5:ℝ)^8 := by
      calc
        _ = exp 1 ^ 7 := by
          rw [← exp_nat_mul, ← exp_nat_mul]
          norm_num
        _ ≤ (2.7182818286:ℝ)^7 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
        _ < _ := by norm_num
    exact lt_of_not_ge (fun h => H.not_ge (pow_le_pow_left₀ (by norm_num) h _))
  have inv : 5/12 ≤ (exp (7/8))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
    norm_num
    linarith
  rw [sinh_eq, exp_neg]
  linarith

theorem arsinh_lower {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    7/8*z ≤ arsinh z := by
  rw [← sinh_le_sinh, sinh_arsinh, mul_comm]
  exact (sinh_contract (by norm_num) hz hz1).trans
    ((mul_le_mul_of_nonneg_left sinh_seven_eighths hz).trans (mul_one z).le)

theorem root_cos_minorant (m r : ℝ) (hm : 0 < m) :
    m^2 - 10*r^2 ≤ m^2 * √(2*cos (r*π/m)-1) := by
  have hp : π^2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have h := Real.one_sub_sq_div_two_le_cos (x := r*π/m)
  field_simp at h
  have hs : 2*cos (r*π/m)-1 ≤ √(2*cos (r*π/m)-1) := by
    by_cases h0 : 0 ≤ 2*cos (r*π/m)-1
    · apply le_sqrt_of_sq_le
      nlinarith [cos_le_one (r*π/m)]
    · exact (le_of_not_ge h0).trans (sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg m), h,
    mul_le_mul_of_nonneg_left hp (sq_nonneg r)]

noncomputable def spectralTerm (m r : ℝ) : ℝ :=
  arsinh ((m-1/2)*√(2*cos (r*π/m)-1)/√(m^2-1))/(m-1/2)

theorem pointwise_tail (m r : ℝ) (hm : 2 ≤ m) :
    7*(m^2 - 10*r^2) ≤ 8*m^3*spectralTerm m r := by
  let d := m-1/2
  let s := √(m^2-1)
  let v := √(2*cos (r*π/m)-1)
  have mp : 0 < m := by linarith
  have dp : 0 < d := by unfold d; linarith
  have ds : d ≤ s := by
    apply le_sqrt_of_sq_le
    unfold d
    linarith
  have sp := dp.trans_le ds
  have sm : s ≤ m := (sqrt_le_left mp.le).mpr (by linarith)
  have vn : 0 ≤ v := sqrt_nonneg _
  have vu : v ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith [cos_le_one (r*π/m)])
  have h1 : d*v/s ≤ 1 := by
    rw [div_le_one sp]
    exact (mul_le_of_le_one_right dp.le vu).trans ds
  have h2 := arsinh_lower (div_nonneg (mul_nonneg dp.le vn) sp.le) h1
  have h3 : 7/8*(v/m) ≤ spectralTerm m r := by
    change 7/8*(v/m) ≤ arsinh (d*v/s)/d
    rw [le_div_iff₀ dp]
    apply le_trans _ h2
    field_simp
    exact mul_le_mul_of_nonneg_left sm vn
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 8*m^3 by positivity)
  have h5 : m^2 - 10*r^2 ≤ m^2 * v := root_cos_minorant m r mp
  calc
    _ ≤ 7 * (m^2*v) := by linarith
    _ = 8*m^3*(7/8*(v/m)) := by field_simp
    _ ≤ _ := h4

/-- Here m=N-1. The conclusion is unconditional for the explicit
spectral expression, before identifying it with a Mahler lower bound. -/
theorem analytic_tail (m : ℕ) (hm : 28 ≤ m) :
    (1:ℝ)/6 < ∑ i ∈ Finset.range ((m-1)/3), spectralTerm m ((i:ℝ)+1) := by
  apply tail m _ hm rfl
  intro i _
  exact pointwise_tail _ _ (by exact_mod_cast (show 2 ≤ m by omega))

end Spectral
