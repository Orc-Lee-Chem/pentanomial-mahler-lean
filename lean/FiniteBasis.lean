import AnalyticTail
open Real
namespace Spectral

theorem exp_to_sinh {x y z : ℝ} (_hy : 0 < y)
    (hx : exp x ≤ y) (hz : y - y⁻¹ ≤ 2*z) : sinh x ≤ z := by
  rw [sinh_eq, exp_neg]
  linarith only [hx,hz, one_div_le_one_div_of_le (exp_pos x) hx, one_div y, one_div (exp x)]

theorem sinh_four_fifths : sinh (4/5) ≤ 889/1000 := by
  apply exp_to_sinh (y := 2226/1000) (by norm_num) _ (by norm_num)
  have H : exp (4/5)^5 < (2226/1000:ℝ)^5 := by
    calc
      _ = exp 1 ^ 4 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
      _ ≤ (2.7182818286:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
      _ < _ := by norm_num
  exact le_of_not_gt (fun h => H.not_ge (pow_le_pow_left₀ (by norm_num) h.le _))

theorem sinh_five_eighths : sinh (5/8) ≤ 67/100 := by
  apply exp_to_sinh (y := 187/100) (by norm_num) _ (by norm_num)
  have H : exp (5/8)^8 < (187/100:ℝ)^8 := by
    calc
      _ = exp 1 ^ 5 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
      _ ≤ (2.7182818286:ℝ)^5 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
      _ < _ := by norm_num
  exact le_of_not_gt (fun h => H.not_ge (pow_le_pow_left₀ (by norm_num) h.le _))

theorem term_nonneg {m r : ℝ} (hm : 2 ≤ m) : 0 ≤ spectralTerm m r := by
  have hd : 0 < m-1/2 := by linarith
  apply div_nonneg _ hd.le
  apply arsinh_nonneg_iff.mpr
  positivity

theorem term_witness (m r a z : ℝ) (hm : 2 ≤ m) (hs : sinh a ≤ z)
    (h : z^2*(m^2-1)*m^2 ≤ (m-1/2)^2*(m^2-10*r^2)) :
    a/(m-1/2) ≤ spectralTerm m r := by
  have mp : 0 < m := by linarith
  have dp : 0 < m-1/2 := by linarith
  have sp : 0 < m^2-1 := by nlinarith
  have hpi : π^2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hc := one_sub_sq_div_two_le_cos (x := r*π/m)
  field_simp at hc
  have hv : m^2 - 10*r^2 ≤ m^2*(2*cos (r*π/m)-1) := by
    linarith only [hc,mul_le_mul_of_nonneg_left hpi (sq_nonneg r)]
  apply div_le_div_of_nonneg_right _ dp.le
  rw [← sinh_le_sinh, sinh_arsinh]
  apply le_trans hs
  rw [le_div_iff₀ (sqrt_pos_of_pos sp)]
  have hu : (z * √(m^2-1))^2 ≤ ((m-1/2)*√(2*cos (r*π/m)-1))^2 := by
    rw [mul_pow,mul_pow, sq_sqrt sp.le]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos mp)
    have hq : 2*cos (r*π/m)-1 ≤ (√(2*cos (r*π/m)-1))^2 := by
      by_cases hw : 0 ≤ 2*cos (r*π/m)-1
      · exact (sq_sqrt hw).ge
      · exact (le_of_not_ge hw).trans (sq_nonneg _)
    apply le_trans h
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_comm _ (m^2)]
    exact hv.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
  exact le_of_sq_le_sq hu (by positivity)

theorem term_rational (m r z : ℝ) (hm : 2 ≤ m) (hz : 0 ≤ z) (hu : z ≤ 1)
    (h : z^2*(m^2-1)*m^2 ≤ (m-1/2)^2*(m^2-10*r^2)) :
    (7/8*z)/(m-1/2) ≤ spectralTerm m r := by
  apply term_witness m r _ z hm _ h
  apply le_trans _ (sinh_arsinh z).le
  rw [sinh_le_sinh]
  exact arsinh_lower hz hu

end Spectral
