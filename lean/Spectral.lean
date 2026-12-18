import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Spectral

/-- After diagonalizing the projected column matrix, push a scalar
lower bound through the row-normalized weights. -/
theorem sum_from_rows {ι κ : Type} (rows : Finset ι) (cols : Finset κ)
    (w : ι → κ → ℝ) (cost : κ → ℝ) (price : ι → ℝ)
    (row : ∀ i ∈ rows, ∑ j ∈ cols, w i j = 1)
    (col : ∀ j ∈ cols, ∑ i ∈ rows, w i j * price i ≤ cost j) :
    ∑ i ∈ rows, price i ≤ ∑ j ∈ cols, cost j := by
  calc
    _ = ∑ i ∈ rows, ∑ j ∈ cols, w i j * price i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul, row i hi, one_mul]
    _ ≤ _ := by rw [Finset.sum_comm]; exact Finset.sum_le_sum col

theorem six_factor (x : ℝ) :
    x^12 - x^7 - x^6 - x^5 + 1 =
    (x^2-x+1)*(x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1) := by ring

/-- Newton trace expression for an entry at unsigned separation d.
All remaining terms in the allowed range vanish. -/
theorem entry (n d : ℕ) (s : ℕ → ℝ)
    (h0 : s 0 = 2*n) (hn : s n = n)
    (hp : s (n+1) = (n:ℝ)+1) (hm : s (n-1) = (n:ℝ)-1)
    (hz : ∀ j, 0 < j → j ≤ 2*n-3 → j ≠ n-1 → j ≠ n → j ≠ n+1 → s j = 0)
    (h : 5 ≤ n) (hd : d ≤ n-3) :
    2*s d - s (n+d) - s (n-d) =
    (if d=0 then (2:ℝ)*n else if d=1 then -2*n else 0) := by
  by_cases a : d = 0
  · subst d
    simp only [Nat.add_zero, Nat.sub_zero, h0, hn, ite_true]
    ring
  have hd0 := hz d (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases b : d = 1
  · subst d
    simp only [hd0, hp, hm, ite_true, ite_false, Nat.one_ne_zero]
    ring
  rw [ite_eq_right a, ite_eq_right b, hd0,
    hz (n+d) (by omega) (by omega) (by omega) (by omega) (by omega),
    hz (n-d) (by omega) (by omega) (by omega) (by omega) (by omega)]
  ring

theorem power_sum (k : ℕ) :
    6 * (∑ i ∈ Finset.range k, ((i:ℝ)+1)^2) =
    (k:ℝ)*(k+1)*(2*k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih]
    ring

/-- A purely polynomial tail certificate. m = N - 1 and k counts
negative eigenvalues. The hypothesis on each cost is the elementary
pointwise minorant from cos, sqrt and asinh. -/
theorem tail (m k : ℕ) (hm : 28 ≤ m) (hk : k = (m-1)/3)
    (b : ℕ → ℝ)
    (hb : ∀ i ∈ Finset.range k,
     7 * ((m:ℝ)^2 - 10*((i:ℝ)+1)^2) ≤ 8*(m:ℝ)^3*b i) :
    (1:ℝ)/6 < ∑ i ∈ Finset.range k, b i := by
  have h := Finset.sum_le_sum hb
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h
  have h9 : (9:ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
  have hc : (m:ℝ) = 3*k+1 ∨ (m:ℝ) = 3*k+2 ∨ (m:ℝ) = 3*k+3 := by
    rcases (show m = 3*k+1 ∨ m = 3*k+2 ∨ m = 3*k+3 by omega) with e|e|e
    · left; exact_mod_cast e
    · right; left; exact_mod_cast e
    · right; right; exact_mod_cast e
  have H : 8*(m:ℝ)^3 < 7*(6*(k:ℝ)*m^2 - 10*k*(k+1)*(2*k+1)) := by
    have H1 : 0 ≤ (k:ℝ)-9 := by linarith
    have H2 := sq_nonneg ((k:ℝ)-9)
    have H3 := pow_nonneg H1 3
    rcases hc with e|e|e <;> rw [e] <;> linarith only [H1,H2,H3]
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 8*(m:ℝ)^3 by positivity)
  linarith only [h, H, power_sum k]

end Spectral
