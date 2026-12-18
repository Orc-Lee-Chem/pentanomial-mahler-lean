import AnalyticTail
import WeightedSpectrum

open Real
namespace Spectral

theorem root_concave : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (a+b)*(a*(√x)^2+b*(√y)^2) := by
      linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√x - √y))]
    _ = _ := by rw [hab, one_mul, sq_sqrt hx0, sq_sqrt hy0]

noncomputable def price (A D u : ℝ) : ℝ := arsinh (√u/A)/D

theorem price_concave {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    ConcaveOn ℝ (Set.Ici 0) (price A D) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := sinh_convex.2
    (show arsinh (√x/A) ∈ Set.Ici (0:ℝ) from arsinh_nonneg_iff.mpr (by positivity))
    (show arsinh (√y/A) ∈ Set.Ici (0:ℝ) from arsinh_nonneg_iff.mpr (by positivity))
    ha hb hab
  have hs := root_concave.2 hx hy ha hb hab
  simp only [smul_eq_mul, price, sinh_arsinh] at h hs ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [← sinh_le_sinh, sinh_arsinh]
  apply h.trans
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hs hA.le

/-- The polar decomposition gives the weights. This statement takes
the column bounds on the quadratic forms as input and proves the
entire nonlinear and summation step, without min-max inequalities. -/
theorem sum_from_polar {ι κ : Type} (rows : Finset ι) (cols : Finset κ)
    (w : ι → κ → ℝ) (cost : κ → ℝ) (eta : ι → ℝ) (A D : ℝ)
    (hA : 0 < A) (hD : 0 < D)
    (hne : ∀ i ∈ rows, 0 ≤ eta i)
    (hpos : ∀ i ∈ rows, ∀ j ∈ cols, 0 ≤ w i j)
    (hrow : ∀ i ∈ rows, ∑ j ∈ cols, w i j = 1)
    (hcol : ∀ j ∈ cols, ∑ i ∈ rows, w i j ≤ 1)
    (hc : ∀ j ∈ cols, √(∑ i ∈ rows, w i j * eta i) ≤ A*sinh (D*cost j)) :
    ∑ i ∈ rows, price A D (eta i) ≤ ∑ j ∈ cols, cost j := by
  apply weighted_spectrum rows cols w cost eta eta (price A D) (price_concave hA hD)
    (by simp [price]) _ hne (fun i _ => le_refl _) hpos hrow hcol
  · intro j hj
    unfold price
    rw [div_le_iff₀ hD, ← sinh_le_sinh, sinh_arsinh, div_le_iff₀ hA, mul_comm (cost j),
      mul_comm _ A]
    exact hc j hj
  · intro x _ y _ hxy
    exact div_le_div_of_nonneg_right
      (arsinh_le_arsinh.mpr (div_le_div_of_nonneg_right (sqrt_le_sqrt hxy) hA.le)) hD.le

end Spectral
