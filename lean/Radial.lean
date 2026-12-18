import Gram
open RootEnergy Band Real Spectral
noncomputable section
namespace Radial
def weight (D : ℝ) (z : ℂ) := exp (D*log ‖z‖)
def part (D : ℝ) (z : ℂ) (j : ℕ) :=
  ((weight D z:ℂ)⁻¹ * z^j - (weight D z:ℂ) * (RootEnergy.flip z)^j)/2

theorem exact_norm (D : ℝ) (z : ℂ) (hz : 1 < ‖z‖) (j : ℕ) :
    ‖part D z j‖ = |sinh (((j:ℝ)-D)*log ‖z‖)| := by
  let t := log ‖z‖
  let a := z / (‖z‖:ℂ)
  have hp : 0 < ‖z‖ := by linarith
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ha : ‖a‖ = 1 := by simp [a,div_self hp.ne']
  have he : exp t = ‖z‖ := exp_log hp
  have h1 : z = (exp t:ℂ) * a := by rw [he]; unfold a;field_simp
  have h2 : RootEnergy.flip z = (exp (-t):ℂ) * a := by
    have e : star z * z = (‖z‖:ℂ)^2 := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    rw [RootEnergy.flip,exp_neg,he,Complex.ofReal_inv]
    apply inv_eq_of_mul_eq_one_right
    unfold a
    field_simp
    exact e
  have core : part D z j = (sinh (((j:ℝ)-D)*t):ℂ) * a^j := by
    have h3 : z^j = (exp ((j:ℝ)*t):ℂ) * a^j := by
      conv_lhs => rw [h1]
      rw [mul_pow,exp_nat_mul,Complex.ofReal_pow]
    have h4 : RootEnergy.flip z ^ j = (exp ((j:ℝ)*(-t)):ℂ) * a^j := by
      rw [h2,mul_pow,exp_nat_mul,Complex.ofReal_pow]
    rw [part,h3,h4,weight,sinh_eq,sub_mul,neg_sub,exp_sub,exp_sub,
      mul_neg,exp_neg]
    change ((exp (D*t):ℂ)⁻¹ * _ - (exp (D*t):ℂ) * _)/2 = _
    push_cast
    ring
  rw [core,norm_mul,norm_pow,ha,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem contracted (D t v : ℝ) (hd : 0 < D) (ht : 0 ≤ t) (hv : |v| ≤ D) :
    |sinh (v*t)| ≤ |v| / D * sinh (D*t) := by
  have a := sinh_contract (mul_nonneg hd.le ht) (div_nonneg (abs_nonneg v) hd.le)
    ((div_le_iff₀ hd).mpr (by simpa))
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne'] at a
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h] at a ⊢
    rw [abs_of_nonneg (sinh_nonneg_iff.mpr (mul_nonneg h ht))]
    exact a
  · rw [abs_of_nonpos h] at a ⊢
    rw [neg_mul,sinh_neg] at a
    rw [abs_of_nonpos (by rw [← sinh_zero] ;exact sinh_le_sinh.mpr (mul_nonpos_of_nonpos_of_nonneg h ht))]
    exact a

theorem coord (n : ℕ) (hn : 5 ≤ n) (z : ℂ) (hz : 1 < ‖z‖) (i : Fin (n-2)) :
    let D := (n:ℝ)-3/2
    ‖diff (h n) (weight D) z i‖ ≤ (n:ℝ)/D * sinh (D*log ‖z‖) := by
  intro D
  have hp : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < D := by unfold D;linarith
  have hi : (i.val:ℝ)+3 ≤ n := by exact_mod_cast (show i.val+3 ≤ n by omega)
  have hi0 : (0:ℝ) ≤ i.val := by positivity
  have he : diff (h n) (weight D) z i = part D z i.val - part D z (i.val+n) := by
    simp only [diff,h,part,pow_add]
    ring
  have ht := (log_pos hz).le
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [exact_norm _ _ hz,exact_norm _ _ hz,Nat.cast_add]
  refine (add_le_add (contracted D _ _ hd ht (abs_le.mpr (by unfold D;constructor <;> linarith)))
    (contracted D _ _ hd ht (abs_le.mpr (by unfold D;constructor <;> linarith)))).trans ?_
  rw [abs_of_nonpos (show (i.val:ℝ)-D ≤ 0 by unfold D; linarith),
    abs_of_nonneg (show 0 ≤ (i.val:ℝ)+n-D by unfold D;linarith)]
  exact le_of_eq (by ring)

theorem column (m : ℕ) (hm : 7 ≤ m) (z : ℂ) (hz : 1 < ‖z‖) :
    √(∑ i, Complex.normSq (diff (h (m+1)) (weight ((m:ℝ)-1/2)) z i)) ≤
      amp m * sinh (((m:ℝ)-1/2)*log ‖z‖) := by
  have hp : 7 ≤ (m:ℝ) := by exact_mod_cast hm
  let D := (m:ℝ)-1/2
  have hd : 0 < D := by unfold D;linarith
  let T := ((m:ℝ)+1)/D * sinh (D*log ‖z‖)
  have ht : 0 ≤ T := mul_nonneg (by positivity)
    (sinh_nonneg_iff.mpr (mul_nonneg hd.le (log_pos hz).le))
  have b (i : Fin (m+1-2)) :
      Complex.normSq (diff (h (m+1)) (weight D) z i) ≤ T^2 := by
    rw [Complex.normSq_eq_norm_sq]
    have hh := coord (m+1) (by omega) z hz i
    dsimp only at hh
    rw [Nat.cast_add,Nat.cast_one, show (m:ℝ)+1-3/2 = D by unfold D;ring] at hh
    exact pow_le_pow_left₀ (norm_nonneg _) hh _
  apply (sqrt_le_sqrt (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show m+1-2=m-1 by omega,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one,
    sqrt_mul (by linarith : 0 ≤ (m:ℝ)-1),sqrt_sq ht]
  unfold T D amp
  exact le_of_eq (by ring)
end Radial
