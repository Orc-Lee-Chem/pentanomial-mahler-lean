import Measure
open Polynomial Real
noncomputable section
namespace QuadLT

def Q (s : ℂ) : ℂ[X] := X^2 - C s * X + 1

theorem measure (s : ℂ) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ z + z⁻¹ = s ∧ (Q s).mahlerMeasure = ‖z‖ := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4) (show 0<2 by decide)
  let a := (s+y)/2
  let b := (s-y)/2
  have ha : a*b = 1 := by unfold a b;linear_combination -hy/4
  have hb : a+b = s := by unfold a b;ring
  obtain ⟨z,hz,he⟩ : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ z+z⁻¹=s := by
    by_cases h : 1 ≤ ‖a‖
    · exact ⟨a,h,by rw [inv_eq_of_mul_eq_one_right ha,hb]⟩
    · refine ⟨b,?_,by rw [inv_eq_of_mul_eq_one_left ha,add_comm,hb]⟩
      have hh : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul,ha,norm_one]
      nlinarith only [hh,mul_le_mul_of_nonneg_right (le_of_not_ge h) (norm_nonneg b)]
  have hn := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  have f : Q s = (X-C z)*(X-C z⁻¹) := by
    rw [Q,← he,C_add]
    have h : C z * C z⁻¹ = 1 := by rw [← C_mul,mul_inv_cancel₀ hn,C_1]
    linear_combination -h
  refine ⟨z,hz,he,?_⟩
  rw [f,mahlerMeasure_mul,mahlerMeasure_X_sub_C,mahlerMeasure_X_sub_C,
    norm_inv,max_eq_right hz,max_eq_left (inv_le_one_of_one_le₀ hz),mul_one]

theorem ge (s : ℂ) : 1 ≤ (Q s).mahlerMeasure := by
  obtain ⟨z,h,_,e⟩ := measure s
  exact e.symm ▸ h

theorem im_formula (z : ℂ) (hz : 1 ≤ ‖z‖) :
    |(z+z⁻¹).im| = |z.im| * ((‖z‖^2-1)/‖z‖^2) := by
  have h : 0 < ‖z‖ := by linarith
  have e : (z+z⁻¹).im = z.im * ((‖z‖^2-1)/‖z‖^2) := by
    rw [Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    field_simp
    ring
  rw [e,abs_mul,abs_of_nonneg (show 0 ≤ (‖z‖^2-1)/‖z‖^2 from
    div_nonneg (by nlinarith) (sq_nonneg _))]

theorem real_out (s : ℝ) (h : 1 < (Q s).mahlerMeasure) :
    |s| = (Q s).mahlerMeasure + ((Q s).mahlerMeasure)⁻¹ := by
  obtain ⟨z,hz,he,hm⟩ := measure s
  rw [hm] at h ⊢
  have hi := im_formula z hz
  rw [he,Complex.ofReal_im,abs_zero] at hi
  have hp : 0 < (‖z‖^2-1)/‖z‖^2 := div_pos (by nlinarith) (by nlinarith)
  have hz0 := abs_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_right hp.ne')
  have e : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz0)
  rw [← e,← Complex.ofReal_inv,← Complex.ofReal_add] at he
  rw [← e,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_injective he]
  rcases le_total 0 z.re with a|a
  · rw [abs_of_nonneg a,abs_of_nonneg (add_nonneg a (inv_nonneg.mpr a))]
  · rw [abs_of_nonpos a,abs_of_nonpos (add_nonpos a (inv_nonpos.mpr a)),inv_neg,neg_add]

theorem circle (s : ℝ) (hl : -2 ≤ s) (hu : s ≤ 2) : (Q s).mahlerMeasure = 1 := by
  refine le_antisymm ?_ (ge _)
  by_contra! h
  have a := (real_out s h).symm.trans_le (abs_le.mpr ⟨hl,hu⟩)
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ (Q s).mahlerMeasure by linarith)
  rw [add_mul,inv_mul_cancel₀ (by linarith : (Q s).mahlerMeasure ≠ 0)] at b
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

theorem positive (s : ℝ) (hs : 2 < s) : 1 < (Q s).mahlerMeasure ∧
    s = (Q s).mahlerMeasure + ((Q s).mahlerMeasure)⁻¹ := by
  obtain ⟨z,hz,he,hm⟩ := measure s
  have a := norm_add_le z z⁻¹
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<s),norm_inv] at a
  have h : 1 < (Q s).mahlerMeasure := by
    rw [hm]
    exact lt_of_le_of_ne hz (fun eq => by rw [← eq,inv_one] at a;linarith)
  exact ⟨h,by simpa [abs_of_pos (show 0<s by linarith)] using real_out s h⟩

theorem nonreal (s : ℂ) (hs : 1/10 < |s.im|) : 21/20 < (Q s).mahlerMeasure := by
  obtain ⟨z,hz,he,hm⟩ := measure s
  have hp : 0 < ‖z‖ := by linarith
  rw [hm]
  rw [← he,im_formula z hz] at hs
  have g : 1/10 < ‖z‖ * ((‖z‖^2-1)/‖z‖^2) :=
    hs.trans_le (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z)
      (div_nonneg (by nlinarith) (sq_nonneg _)))
  rw [show ‖z‖ * ((‖z‖^2-1)/‖z‖^2) = (‖z‖^2-1)/‖z‖ by field_simp] at g
  rw [lt_div_iff₀ hp] at g
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le]
end QuadLT
