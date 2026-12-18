import Minimum
import GFinite
import UniformLT
open Polynomial NewtonTrace
namespace LTThree

theorem excluded (n : ℕ) (hn : 2 ≤ n) (a : n ≠ 5) (b : n ≠ 6) (c : n ≠ 12) :
    12501/10000 < (family n).mahlerMeasure := by
  by_cases h : n < 44
  · exact Graeffe.finite_gap n hn h a b c
  exact Dbl.all_large n (le_of_not_gt h)

theorem order : (family 6).mahlerMeasure < (family 5).mahlerMeasure ∧
    (family 5).mahlerMeasure < (family 12).mahlerMeasure ∧ (family 12).mahlerMeasure < 5/4 := by
  have a := Graeffe.five
  have b := Graeffe.twelve
  have c := LiftLT.six
  rw [c.2.2.1]
  exact ⟨by linarith only [c.2.1,a.1],by linarith only [a.2,b.1],by linarith only [b.2]⟩

theorem classify (n : ℕ) (hn : 2 ≤ n) :
    (family n).mahlerMeasure ≤ 5/4 ↔ n ∈ ({5,6,12} : Finset ℕ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    by_contra! h'
    linarith only [excluded n hn h'.1 h'.2.1 h'.2.2,h]
  · rintro (rfl|rfl|rfl) <;> linarith only [order.1,order.2.1,order.2.2]

theorem explicit (n : ℕ) (hn : 2 ≤ n) :
    ((X:ℂ[X])^(2*n)-X^(n+1)-X^n-X^(n-1)+1).mahlerMeasure ≤ 5/4 ↔
      n = 5 ∨ n = 6 ∨ n = 12 := by
  rw [show (X:ℂ[X])^(2*n)-X^(n+1)-X^n-X^(n-1)+1 = family n by unfold family;ring]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using classify n hn

theorem exactly_three (n : ℕ) (hn : 2 ≤ n) :
    ((family n).mahlerMeasure = (family 6).mahlerMeasure ↔ n=6) ∧
    ((family n).mahlerMeasure = (family 5).mahlerMeasure ↔ n=5) ∧
    ((family n).mahlerMeasure = (family 12).mahlerMeasure ↔ n=12) := by
  have a := order.1
  have b := order.2.1
  have c := a.trans b
  by_cases h : n=6
  · simp [h,a.ne,c.ne]
  by_cases t : n=5
  · simp [t,a.ne',b.ne]
  by_cases v : n=12
  · simp [v,b.ne',c.ne']
  have lt : (family 12).mahlerMeasure < (family n).mahlerMeasure :=
    by linarith only [order.2.2,excluded n hn t h v]
  simp [lt.ne',(b.trans lt).ne',(c.trans lt).ne',h,t,v]

theorem stronger_cut (n : ℕ) (hn : 2 ≤ n) :
    (family n).mahlerMeasure ≤ 12501/10000 ↔ n = 5 ∨ n = 6 ∨ n = 12 := by
  constructor
  · intro h
    by_contra! h'
    exact (excluded n hn h'.1 h'.2.1 h'.2.2).not_ge h
  · intro h
    exact le_trans ((classify n hn).mpr (by simpa using h)) (by norm_num)

end LTThree
