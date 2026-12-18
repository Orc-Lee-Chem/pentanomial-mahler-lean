import GHorner
open Polynomial NewtonTrace
noncomputable section
namespace Graeffe

theorem invariant (x : ℂ[X]) (h : ∀ z : ℂ,
    (x - C z).mahlerMeasure = max 1 ‖z‖) (p : ℂ[X]) :
    (p.comp x).mahlerMeasure = p.mahlerMeasure := by
  have f (s : Multiset ℂ) :
      (((s.map (fun z => X - C z)).prod).comp x).mahlerMeasure =
      ((s.map (fun z => X - C z)).prod).mahlerMeasure := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp, X_comp, C_comp,
        mahlerMeasure_mul, mahlerMeasure_mul, h, ih, mahlerMeasure_X_sub_C]
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [mul_comp,C_comp,mahlerMeasure_mul,mahlerMeasure_mul,f]

theorem square_sub (z : ℂ) : ((X:ℂ[X])^2-C z).mahlerMeasure = max 1 ‖z‖ := by
  obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0<2 by decide)
  rw [map_pow,sq_sub_sq,mahlerMeasure_mul,mahlerMeasure_X_add_C,
    mahlerMeasure_X_sub_C,norm_pow]
  rcases le_total ‖y‖ 1 with h|h
  · rw [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg y) h),one_mul]
  · rw [max_eq_right h,max_eq_right (one_le_pow₀ h),sq]

theorem minus_sub (z : ℂ) : (-(X:ℂ[X])-C z).mahlerMeasure = max 1 ‖z‖ := by
  rw [show -(X:ℂ[X])-C z = C (-1:ℂ)*X+C (-z) by simp;ring,
    mahlerMeasure_C_mul_X_add_C,norm_neg,norm_neg,norm_one]

theorem step_measure (l : List ℤ) :
    (horner X (stepL l)).mahlerMeasure = (horner X l).mahlerMeasure^2 := by
  rw [← invariant (X^2) square_sub (horner X (stepL l)),h_comp,h_step,mahlerMeasure_mul,
    ← h_comp (-X),invariant _ minus_sub,sq]

theorem iter_measure (k : ℕ) (l : List ℤ) :
    (horner X (iterL k l)).mahlerMeasure = (horner X l).mahlerMeasure^(2^k) := by
  induction k generalizing l with
  | zero => simp [iterL]
  | succ k ih => rw [iterL,ih,step_measure,← pow_mul,pow_succ']

end Graeffe
