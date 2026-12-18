import AllRanges
import Polar
import Mathlib.Basic.Complex.BigOperators
open scoped ComplexConjugate
open Finset Real
namespace Spectral

/-- Bessel's inequality for columns of a complex array with
orthonormal rows. No square-matrix assumption is used. -/
theorem frame_column {ι κ : Type} [DecidableEq ι] (s : Finset ι) (c : Finset κ)
    (u : ι → κ → ℂ)
    (orth : ∀ i ∈ s, ∀ k ∈ s, ∑ j ∈ c, u i j * conj (u k j) = if i=k then 1 else 0)
    (j : κ) (hj : j ∈ c) :
    ∑ i ∈ s, Complex.normSq (u i j) ≤ 1 := by
  let p := fun l => ∑ i ∈ s, conj (u i j) * u i l
  let b := ∑ i ∈ s, Complex.normSq (u i j)
  have he (k) (hk : k ∈ s) : ∑ l ∈ c, p l * conj (u k l) = conj (u k j) := by
    unfold p
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_congr rfl (fun i hi => by rw [orth i hi k hk] :
      ∀ i ∈ s, conj (u i j) * (∑ l ∈ c, u i l * conj (u k l)) =
        conj (u i j) * (if i=k then 1 else 0))]
    simp [mul_ite,hk]
  have hp : p j = (b:ℂ) := by
    unfold p b
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_comm,Complex.mul_conj]
  have en : ∑ l ∈ c, Complex.normSq (p l) = b := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,← hp]
    simp_rw [← Complex.mul_conj]
    calc
      _ = ∑ l ∈ c, ∑ i ∈ s, (p l * conj (u i l)) * u i j := by
        apply sum_congr rfl
        intro l _
        have q : conj (p l) = ∑ i ∈ s, u i j * conj (u i l) := by
          simp [p, map_sum, map_mul]
        rw [q, mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = p j := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [← sum_mul, he i hi]
  have lower := single_le_sum (f := fun l => Complex.normSq (p l))
    (fun l _ => Complex.normSq_nonneg _) hj
  rw [en,hp,Complex.normSq_ofReal] at lower
  change b ≤ 1
  nlinarith [sq_nonneg (b-1)]

theorem frame_row {ι κ : Type} [DecidableEq ι] (s : Finset ι) (c : Finset κ)
    (u : ι → κ → ℂ)
    (orth : ∀ i ∈ s, ∀ k ∈ s, ∑ j ∈ c, u i j * conj (u k j) = if i=k then 1 else 0)
    (i : ι) (hi : i ∈ s) :
    ∑ j ∈ c, Complex.normSq (u i j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.mul_conj]
  simpa using orth i hi i hi

noncomputable def eig (m r : ℝ) : ℝ := (m+1)*(2*cos (r*π/m)-1)
noncomputable def amp (m : ℝ) : ℝ := (m+1)*√(m-1)/(m-1/2)

theorem price_eig {m r : ℝ} (hm : 2 ≤ m) :
    price (amp m) (m-1/2) (eig m r) = spectralTerm m r := by
  have hp : 0 < m+1 := by linarith
  have hq : 0 < m-1 := by linarith
  have hd : 0 < m-1/2 := by linarith
  unfold price eig amp spectralTerm
  rw [sqrt_mul hp.le, show m^2-1 = (m+1)*(m-1) by ring, sqrt_mul hp.le]
  congr 2
  field_simp
  rw [sq_sqrt hp.le]

theorem eig_nn (m i : ℕ) (hm : 7 ≤ m) (hi : i ∈ range ((m-1)/3)) :
    0 ≤ eig m ((i:ℝ)+1) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hi' := mem_range.mp hi
  have hk : 3*((i:ℝ)+1) ≤ m := by exact_mod_cast (show 3*(i+1) ≤ m by omega)
  have hb : ((i:ℝ)+1)*π/m ≤ π/3 := by
    field_simp
    linarith only [hk]
  have H := cos_le_cos_of_nonneg_of_le_pi (by positivity) (show π/3 ≤ π by linarith [pi_pos]) hb
  rw [cos_pi_div_three] at H
  exact mul_nonneg (by positivity) (by linarith)

/-- All degrees N=m+1 at least 8. The two remaining geometric inputs
are the orthonormal polar rows and the pointwise column estimate. -/
theorem large_from_frame {κ : Type} (m : ℕ) (hm : 7 ≤ m) (c : Finset κ) (t : κ → ℝ)
    (u : ℕ → κ → ℂ)
    (orth : ∀ i ∈ range ((m-1)/3), ∀ k ∈ range ((m-1)/3),
      ∑ j ∈ c, u i j * conj (u k j) = if i=k then 1 else 0)
    (cols : ∀ j ∈ c,
      √(∑ i ∈ range ((m-1)/3), Complex.normSq (u i j)*eig m ((i:ℝ)+1)) ≤
      amp m * sinh (((m:ℝ)-1/2)*t j)) :
    (1:ℝ)/6 < ∑ j ∈ c, t j := by
  have mp : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have dp : 0 < (m:ℝ)-1/2 := by linarith
  have ap : 0 < amp m := by
    have hh : 0 < (m:ℝ)-1 := by linarith
    unfold amp
    positivity
  have H := sum_from_polar (range ((m-1)/3)) c (fun i j => Complex.normSq (u i j)) t
    (fun i => eig m ((i:ℝ)+1)) (amp m) ((m:ℝ)-1/2) ap dp
    (fun i hi => eig_nn m i hm hi) (fun _ _ _ _ => Complex.normSq_nonneg _)
    (frame_row _ _ u orth) (frame_column _ _ u orth) cols
  simp_rw [price_eig mp] at H
  exact (all_spectral_sums m hm).trans_le H

end Spectral
