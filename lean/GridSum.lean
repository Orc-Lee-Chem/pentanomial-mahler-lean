import DScalar
open Real Finset
noncomputable section
namespace Dbl

theorem monoG {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) : funG y ≤ funG x := by
  by_cases hy : 3*y < 1
  · rw [funG,funG,ite_eq_left hy,ite_eq_left (show 3*x<1 by linarith)]
    apply arsinh_le_arsinh.mpr
    apply sqrt_le_sqrt
    have hc := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hx pi_pos.le)
      (mul_le_of_le_one_left pi_pos.le (show y ≤ 1 by linarith))
      (mul_le_mul_of_nonneg_right le pi_pos.le)
    linarith
  rw [funG,ite_eq_right hy,funG]
  split
  · exact arsinh_nonneg_iff.mpr (sqrt_nonneg _)
  · exact le_rfl

theorem step_sum (b : ℕ) (hb : 0<b) (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n*b), f (i/b) = (b:ℝ) * ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    have h (i : ℕ) (hi : i ∈ range b) : f ((n*b+i)/b) = f n := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt (mem_range.mp hi),zero_add]
    rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul]

theorem padded (m : ℕ) (hm : 0 < m) (k : ℕ) (h : (m-1)/3 ≤ k) :
    ∑ j ∈ range k, funG (((j:ℝ)+1)/m) = total m := by
  symm
  apply sum_subset (range_mono h)
  intro x _ hx
  have hn : m ≤ 3*(x+1) := by simp at hx;omega
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have he : 1 ≤ 3*(((x:ℝ)+1)/m) := by
    rw [← mul_div_assoc,le_div_iff₀ mp,one_mul]
    exact_mod_cast hn
  exact ite_eq_right (not_lt.mpr he)

theorem left_grid (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ range m, funG ((i:ℝ)/m) ≤ total m + 1 := by
  have e : funG 0 ≤ 1 := by
    norm_num [funG]
    rw [← sinh_le_sinh,sinh_arsinh]
    exact self_le_sinh_iff.mpr zero_le_one
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  conv_lhs => arg 1; rw [hk]
  rw [sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_div]
  rw [padded m hm k (by omega)]
  exact add_le_add le_rfl e

theorem compare_grid (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    (m:ℝ)*total b ≤ b*(total m+1) := by
  have h : ∑ i ∈ range (b*m), funG ((((i/m:ℕ):ℝ)+1)/b) ≤
      ∑ i ∈ range (m*b), funG (((i/b:ℕ):ℝ)/m) := by
    rw [Nat.mul_comm m b]
    apply sum_le_sum
    intro i _
    apply monoG (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hi : (i/b)*b ≤ ((i/m)+1)*m :=
      (Nat.div_mul_le_self i b).trans (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)))
    exact_mod_cast hi
  rw [step_sum m hm b (fun j => funG (((j:ℝ)+1)/b)),step_sum b hb m (fun j => funG ((j:ℝ)/m)),
    padded b hb b (by omega)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (left_grid m hm) (Nat.cast_nonneg _))

end Dbl
