import GHorner
open Polynomial Finset
noncomputable section
namespace Graeffe

theorem beyond (l : List ℤ) (i : ℕ) (hi : l.length ≤ i) :
    (horner X l).coeff i = 0 := by
  induction l generalizing i with
  | nil => simp [horner]
  | cons a l ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [horner,coeff_add,coeff_X_mul,ih i (by simpa using hi)]
      rw [coeff_C_succ,zero_add]

theorem h_degree (l : List ℤ) : (horner X l).natDegree ≤ l.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun n hn => beyond l n hn.le

theorem h_range (l : List ℤ) : (heightL l : ℝ) =
    ∑ i ∈ range l.length, ‖(horner X l).coeff i‖ := by
  induction l with
  | nil => simp [horner,heightL]
  | cons a l ih =>
    rw [heightL,Nat.cast_add,ih,List.length_cons,sum_range_succ']
    simp only [horner,coeff_add,coeff_X_mul,coeff_X_mul_zero,coeff_C_zero,coeff_C_succ,
      zero_add,add_zero,Complex.norm_intCast]
    rw [add_comm]
    congr 1
    have q := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs a)
    simpa only [Int.cast_natCast,Int.cast_abs] using q

theorem h_total (l : List ℤ) : (heightL l : ℝ) =
    (horner X l).sum fun _ z => ‖z‖ := by
  rw [h_range,sum_eq_of_subset (s := range l.length) _ (by simp)]
  intro n hn
  exact mem_range.mpr (lt_of_not_ge (fun h => (mem_support_iff.mp hn) (beyond l n h)))

theorem sandwich (l : List ℤ) : (horner X l).mahlerMeasure ≤ (heightL l : ℝ) ∧
    (heightL l : ℝ) ≤ 2^l.length*(horner X l).mahlerMeasure := by
  rw [h_total]
  refine ⟨mahlerMeasure_le_sum_norm_coeff _,?_⟩
  let p := horner X l
  have hp : p.support ⊆ range (p.natDegree+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hi)))
  rw [Polynomial.sum_eq_of_subset _ (by simp) hp]
  apply le_trans (sum_le_sum (fun i _ => norm_coeff_le_choose_mul_mahlerMeasure i p))
  rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (h_degree l))
    (mahlerMeasure_nonneg _)

end Graeffe
