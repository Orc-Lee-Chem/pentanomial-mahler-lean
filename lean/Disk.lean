import Measure
open Polynomial NewtonTrace
noncomputable section
namespace Disk

def lin (s : Multiset ℂ) := (s.map (fun z => X-C z)).prod

theorem far (s : Multiset ℂ) (z : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ a ∈ s, r ≤ ‖z-a‖) :
    r * ‖(derivative (lin s)).eval z‖ ≤ s.card * ‖(lin s).eval z‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [lin]
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have step : lin (a ::ₘ t) = (X-C a)*lin t := by simp [lin]
    rw [step,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,norm_mul,Multiset.card_cons,Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr).trans
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left ht (norm_nonneg (z-a)),
      mul_le_mul_of_nonneg_right ha (norm_nonneg ((lin t).eval z))]

theorem near {p : ℂ[X]} (hp : p.Monic) (z : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (test : (p.natDegree:ℝ)*‖p.eval z‖ < r * ‖(derivative p).eval z‖) :
    ∃ a ∈ p.roots, ‖z-a‖ < r := by
  by_contra! h
  have H := far p.roots z r hr h
  have sp := IsAlgClosed.splits p
  have he : lin p.roots = p := (sp.eq_prod_roots_of_monic hp).symm
  rw [he,← sp.natDegree_eq_card_roots] at H
  exact test.not_ge H

theorem family_disk (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (test : 2*(n:ℝ)*‖(family n).eval z‖ < r * ‖(derivative (family n)).eval z‖) :
    ∃ a ∈ (family n).roots, ‖z-a‖ < r ∧ ‖z‖-r < ‖a‖ ∧ ‖a‖ < ‖z‖+r := by
  obtain ⟨a,ha,h⟩ := near (Actual.leading n hn).2 z r hr (by
    rw [(Actual.leading n hn).1,Nat.cast_mul,Nat.cast_ofNat];exact test)
  exact ⟨a,ha,h,by linarith [norm_sub_norm_le z a],
    by linarith [norm_sub_norm_le a z,norm_sub_rev z a]⟩

end Disk
