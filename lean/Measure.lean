import RootEnergy
import TraceRoots
import Mathlib.Analysis.Polynomial.MahlerMeasure
open Polynomial NewtonTrace RootEnergy Real
noncomputable section
namespace MeasureLT

theorem log_cost (n : ℕ) (hn : 2 ≤ n) : (family n).logMahlerMeasure =
    ((outside n).map (fun z => log ‖z‖)).sum := by
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,(Actual.leading n hn).2.leadingCoeff,
    norm_one,log_one,zero_add]
  unfold outside
  generalize (family n).roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,posLog_eq_log_max_one (norm_nonneg a),ih]
    by_cases h : 1 < ‖a‖
    · simp [h,max_eq_right h.le]
    · simp [h,max_eq_left (le_of_not_gt h)]

theorem root_lower {p : ℂ[X]} (hm : p.Monic) {z : ℂ} (hz : z ∈ p.roots) :
    ‖z‖ ≤ p.mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hm.leadingCoeff,norm_one,one_mul]
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  rw [hs, Multiset.map_cons, Multiset.prod_cons]
  have low : 1 ≤ (s.map (fun x => max 1 ‖x‖)).prod := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih
  exact (le_max_right _ _).trans (le_mul_of_one_le_right
    ((norm_nonneg _).trans (le_max_right _ _)) low)

theorem small (n : ℕ) (hn : 2 ≤ n) (hu : n < 6) : 59/50 < (family n).mahlerMeasure := by
  obtain ⟨x,hx,he⟩ := TraceRoots.below_six n hn hu
  have hm := (Actual.leading n hn).2
  have h : (x:ℂ) ∈ (family n).roots := by
    apply (mem_roots hm.ne_zero).mpr
    simp only [IsRoot,family,eval_add,eval_sub,eval_pow,eval_X,eval_one]
    rw [show (1:ℂ) - (x:ℂ)^(n-1) - (x:ℂ)^n - (x:ℂ)^(n+1) + (x:ℂ)^(2*n) =
      ↑(x^(2*n)-x^(n+1)-x^n-x^(n-1)+1) by push_cast; ring,he,Complex.ofReal_zero]
  have hh := root_lower hm h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<x by linarith [hx.1])] at hh
  exact hx.1.trans_le hh

theorem from_cost (n : ℕ) (hn : 2 ≤ n)
    (h : 1/6 < ((outside n).map (fun z => log ‖z‖)).sum) : 59/50 < (family n).mahlerMeasure := by
  rw [← log_cost n hn,logMahlerMeasure_eq_log_MahlerMeasure] at h
  have p := leadingCoeff_le_mahlerMeasure (family n)
  rw [(Actual.leading n hn).2.leadingCoeff,norm_one] at p
  have g := exp_lt_exp.mpr h
  rw [exp_log (by linarith : 0 < (family n).mahlerMeasure)] at g
  exact TraceRoots.exp_sixth.trans g
end MeasureLT
