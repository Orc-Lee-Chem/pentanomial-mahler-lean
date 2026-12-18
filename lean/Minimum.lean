import Lift
import Large
open Polynomial NewtonTrace LiftLT MeasureLT
namespace LTMinimum

theorem lehmer_number : 1 < lambdaL ∧ lambdaL < 59/50 ∧
    L.eval (lambdaL:ℂ) = 0 ∧ ∀ z : ℂ, L.eval z = 0 → ‖z‖ ≤ lambdaL := by
  refine ⟨six.1,six.2.1,six.2.2.2,?_⟩
  intro z hz
  have hm := (Actual.leading 6 (by omega)).2
  have hf : z ∈ (family 6).roots := by
    apply (mem_roots hm.ne_zero).mpr
    rw [IsRoot,factor6,eval_mul,hz,mul_zero]
  rw [← six.2.2.1]
  exact root_lower hm hf

theorem gap (n : ℕ) (hn : 2 ≤ n) (hne : n ≠ 6) : 59/50 < (family n).mahlerMeasure := by
  by_cases h : n < 6
  · exact small n hn h
  by_cases h7 : n = 7
  · rw [h7];exact seven
  exact large n (by omega)

theorem minimum (n : ℕ) (hn : 2 ≤ n) :
    lambdaL ≤ (family n).mahlerMeasure ∧
    ((family n).mahlerMeasure = lambdaL ↔ n = 6) := by
  by_cases h : n = 6
  · simp [h,six.2.2.1]
  have lt := lt_trans six.2.1 (gap n hn h)
  exact ⟨lt.le,iff_of_false lt.ne' h⟩

theorem explicit (n : ℕ) (hn : 2 ≤ n) :
    let F : ℂ[X] := X^(2*n)-X^(n+1)-X^n-X^(n-1)+1
    let P : ℂ[X] := X^10+X^9-X^7-X^6-X^5-X^4-X^3+X+1
    P.mahlerMeasure ≤ F.mahlerMeasure ∧
      (F.mahlerMeasure = P.mahlerMeasure ↔ n=6) := by
  dsimp only
  rw [show (X:ℂ[X])^(2*n)-X^(n+1)-X^n-X^(n-1)+1 = family n by unfold family;ring]
  exact minimum n hn
end LTMinimum
