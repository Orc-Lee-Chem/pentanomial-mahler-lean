import Mathlib.Analysis.Convex.Jensen
import Spectral

namespace Spectral

theorem weighted_spectrum {ι κ : Type} (rows : Finset ι) (cols : Finset κ)
    (w : ι → κ → ℝ) (cost : κ → ℝ) (eta mu : ι → ℝ) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ)
    (hz : φ 0 = 0) (hm : MonotoneOn φ (Set.Ici 0))
    (hne : ∀ i ∈ rows, 0 ≤ eta i)
    (hmu : ∀ i ∈ rows, eta i ≤ mu i)
    (hpos : ∀ i ∈ rows, ∀ j ∈ cols, 0 ≤ w i j)
    (hrow : ∀ i ∈ rows, ∑ j ∈ cols, w i j = 1)
    (hcol : ∀ j ∈ cols, ∑ i ∈ rows, w i j ≤ 1)
    (hc : ∀ j ∈ cols, φ (∑ i ∈ rows, w i j * mu i) ≤ cost j) :
    ∑ i ∈ rows, φ (eta i) ≤ ∑ j ∈ cols, cost j := by
  have hm0 (i) (hi : i ∈ rows) : mu i ∈ Set.Ici (0:ℝ) :=
    (hne i hi).trans (hmu i hi)
  apply le_trans (b := ∑ i ∈ rows, φ (mu i))
  · exact Finset.sum_le_sum fun i hi => hm (hne i hi) (hm0 i hi) (hmu i hi)
  apply sum_from_rows rows cols w cost (fun i => φ (mu i)) hrow
  intro j hj
  have H := hφ.map_add_sum_le (w := fun i => w i j) (p := mu)
    (v := 1 - ∑ i ∈ rows, w i j) (q := 0)
    (fun i hi => hpos i hi j hj) (sub_add_cancel _ _) hm0
    (sub_nonneg.mpr (hcol j hj)) (le_refl (0:ℝ))
  simp only [smul_eq_mul, hz, mul_zero, zero_add] at H
  exact H.trans (hc j hj)

end Spectral
