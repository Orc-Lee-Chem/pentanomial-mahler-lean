import FrameBound
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
open Matrix Finset Real
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace MatrixFrame
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem polar (B : Matrix ι κ ℂ) (E : Matrix ι ι ℂ)
    (he : E.PosDef) (h : (B*Bᴴ-E).PosSemidef) :
    ∃ U : Matrix ι κ ℂ, U*Uᴴ = 1 ∧ (Bᴴ*B - Uᴴ*E*U).PosSemidef := by
  have hp : (B*Bᴴ).PosDef := by simpa using he.add_posSemidef h
  let H := CFC.sqrt (B*Bᴴ)
  have hs : H*H = B*Bᴴ :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hp.posSemidef)
  have hc : Hᴴ = H :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B*Bᴴ))).isHermitian.eq
  have hi : IsUnit H := isUnit_mul_self_iff.mp (hs.symm ▸ hp.isUnit : IsUnit (H*H))
  let U := H⁻¹ * B
  have hb : H*U = B := by
    unfold U
    rw [← Matrix.mul_assoc,mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hi),Matrix.one_mul]
  have ht : Uᴴ*H = Bᴴ := by rw [← hc, ← conjTranspose_mul, hb]
  refine ⟨U, ?_, ?_⟩
  · apply hi.mul_right_cancel
    apply hi.mul_left_cancel
    rw [Matrix.mul_assoc U Uᴴ H,ht,← Matrix.mul_assoc,hb,Matrix.one_mul,hs]
  · have t := h.conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub,Matrix.sub_mul,← hs,← Matrix.mul_assoc Uᴴ H,ht,
      Matrix.mul_assoc Bᴴ H U,hb] at t
    exact t

theorem weights (B : Matrix ι κ ℂ) (η : ι → ℝ)
    (he : ∀ i, 0 < η i) (h : (B*Bᴴ-diagonal (fun i => (η i : ℂ))).PosSemidef) :
    ∃ U : Matrix ι κ ℂ, (∀ i k, ∑ j, U i j * conj (U k j) = if i=k then 1 else 0) ∧
      ∀ j, ∑ i, Complex.normSq (U i j)*η i ≤ ∑ i, Complex.normSq (B i j) := by
  obtain ⟨U, hu, hw⟩ := polar B _ (posDef_diagonal_iff.mpr (fun i =>
    Complex.zero_lt_real.mpr (he i))) h
  refine ⟨U, ?_, ?_⟩
  · intro i k
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun M => M i k) hu
  · intro j
    have d := sub_nonneg.mp (show 0 ≤ (Bᴴ*B) j j - (Uᴴ*diagonal (fun i => (η i : ℂ))*U) j j
      from hw.diag_nonneg (i:=j))
    apply Complex.real_le_real.mp
    rw [Complex.ofReal_sum,Complex.ofReal_sum]
    conv_lhs at d => rw [Matrix.mul_apply]
    conv_rhs at d => rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,conjTranspose_apply,Complex.star_def] at d
    simp only [Complex.ofReal_mul,← Complex.mul_conj]
    convert d using 1
    · apply sum_congr rfl
      intro i _
      ring
    · apply sum_congr rfl
      intro i _
      ring

theorem from_matrix (B : Matrix ι κ ℂ) (η : ι → ℝ) (cost : κ → ℝ) (A D : ℝ)
    (ha : 0 < A) (hd : 0 < D) (he : ∀ i, 0 < η i)
    (h : (B*Bᴴ-diagonal (fun i => (η i : ℂ))).PosSemidef)
    (bound : ∀ j, √(∑ i, Complex.normSq (B i j)) ≤ A*sinh (D*cost j)) :
    ∑ i, Spectral.price A D (η i) ≤ ∑ j, cost j := by
  obtain ⟨U,hu,hc⟩ := weights B η he h
  have orth : ∀ i ∈ univ, ∀ k ∈ univ, ∑ j, U i j * conj (U k j) =
      if i=k then 1 else 0 := fun i _ k _ => hu i k
  exact Spectral.sum_from_polar univ univ (fun i j => Complex.normSq (U i j)) cost η A D
    ha hd (fun i _ => (he i).le) (fun _ _ _ _ => Complex.normSq_nonneg _)
    (Spectral.frame_row _ _ U orth) (Spectral.frame_column _ _ U orth)
    (fun j _ => (sqrt_le_sqrt (hc j)).trans (bound j))

end MatrixFrame
