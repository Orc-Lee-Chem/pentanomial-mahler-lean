import AnalyticTail
import Actual
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
open Real Set Filter Topology
noncomputable section
namespace Sector

theorem slice (H : ℝ → ℝ → ℝ) (b : ℝ)
    (hc : ∀ a, Continuous (fun d => H d a))
    (ha : ∀ d ∈ Icc 0 b, Continuous (H d))
    (hm : ∀ d ∈ Icc 0 b, StrictMonoOn (H d) (Icc 0 2))
    (hl : ∀ d ∈ Icc 0 b, H d 0 < 0)
    (hu : ∀ d ∈ Icc 0 b, 0 < H d 2) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 b) ∧
      ∀ d ∈ Icc 0 b, f d ∈ Ioo 0 2 ∧ H d (f d) = 0 := by
  have E (d : ℝ) : ∃ a : ℝ, d ∈ Icc 0 b → a ∈ Ioo 0 2 ∧ H d a = 0 := by
    by_cases h : d ∈ Icc 0 b
    · obtain ⟨a,p,q⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2)
        (ha d h).continuousOn (show (0:ℝ) ∈ Ioo (H d 0) (H d 2) from ⟨hl d h,hu d h⟩)
      exact ⟨a,fun _ => ⟨p,q⟩⟩
    exact ⟨0,fun j => (h j).elim⟩
  choose f hf using E
  refine ⟨f,?_,hf⟩
  intro d hd
  obtain ⟨p,q⟩ := hf d hd
  apply tendsto_order.mpr
  constructor
  · intro l h
    by_cases j : l < 0
    · filter_upwards [self_mem_nhdsWithin] with x hx using j.trans (hf x hx).1.1
    have lm : l ∈ Icc (0:ℝ) 2 := ⟨le_of_not_gt j,h.le.trans p.2.le⟩
    have neg := (hm d hd lm (Ioo_subset_Icc_self p) h).trans_eq q
    filter_upwards [self_mem_nhdsWithin,((hc l).continuousWithinAt (x := d)
      (s := Icc 0 b)).eventually_lt_const neg] with x hx hn
    exact (hm x hx).lt_iff_lt lm (Ioo_subset_Icc_self (hf x hx).1) |>.mp
      (hn.trans_eq (hf x hx).2.symm)
  · intro l h
    by_cases j : 2 < l
    · filter_upwards [self_mem_nhdsWithin] with x hx using (hf x hx).1.2.trans j
    have lm : l ∈ Icc (0:ℝ) 2 := ⟨p.1.le.trans h.le,le_of_not_gt j⟩
    have pos := q.symm.trans_lt (hm d hd (Ioo_subset_Icc_self p) lm h)
    filter_upwards [self_mem_nhdsWithin,((hc l).continuousWithinAt (x := d)
      (s := Icc 0 b)).eventually_const_lt pos] with x hx hn
    exact ((hm x hx).lt_iff_lt (Ioo_subset_Icc_self (hf x hx).1) lm).mp
      ((hf x hx).2.trans_lt hn)

theorem endpoints : 3 < cosh 2 ∧ cosh 1 < 2 := by
  have h : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hh : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [cosh_eq,cosh_eq,hh]
  constructor
  · nlinarith only [exp_one_gt_d9,exp_pos (-2),sq_nonneg (exp 1 - 2.7182818283)]
  · linarith only [exp_one_lt_d9,h]

theorem zero_ray (n : ℝ) (hn : 2 ≤ n) :
    ∃ a ∈ Ioo (0:ℝ) 2, cosh a = 1/2+cosh (a/n) := by
  have np : 0<n := by linarith
  let f := fun a => cosh a - (1/2+cosh (a/n))
  have p : f 0 < 0 := by norm_num [f]
  have c : cosh (2/n) ≤ cosh 1 := by
    rw [cosh_le_cosh,abs_of_pos (by positivity : 0<(2:ℝ)/n),abs_one,div_le_iff₀ np]
    linarith
  have q : 0 < f 2 := by unfold f;linarith only [endpoints.1,endpoints.2,c]
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨a,u,v⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2) hf.continuousOn
    (show (0:ℝ) ∈ Ioo (f 0) (f 2) from ⟨p,q⟩)
  exact ⟨a,u,sub_eq_zero.mp v⟩

end Sector
end
