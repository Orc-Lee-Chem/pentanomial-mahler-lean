import RootBox
open Real Set Filter Topology
noncomputable section
namespace Sector

def phase (n k d : ℝ) := (k*π+d)/n
def radial (n k d a : ℝ) :=
  cosh a * cos d - (1/2+cosh (a/n)*cos (phase n k d))

theorem ray {n k : ℝ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : 3*k+1 ≤ n) :
    ∃ a θ : ℝ, a ∈ Ioo (0:ℝ) 2 ∧ k*π<n*θ ∧ n*θ<(k+1)*π ∧
      cosh a*cos (n*θ-k*π)=1/2+cosh (a/n)*cos θ ∧
      sinh a*sin (n*θ-k*π)=sinh (a/n)*sin θ := by
  have np : 0<n := by linarith
  have kp : 0<k := by linarith
  have bp : 0 < 2/n := by positivity
  have bl : 2/n ≤ 1/2 := by rw [div_le_iff₀ np];linarith
  have aux (d : ℝ) (hd : d ∈ Icc 0 (2/n)) :
      phase n k d ∈ Ioo 0 (π/3) ∧ 7/8 ≤ cos d := by
    obtain ⟨l,r⟩ := hd
    refine ⟨⟨by unfold phase;positivity,?_⟩,?_⟩
    · unfold phase
      rw [div_lt_iff₀ np]
      linarith only [mul_le_mul_of_nonneg_right hkn pi_pos.le,pi_gt_three,r,bl]
    · nlinarith only [one_sub_sq_div_two_le_cos (x := d),
        mul_nonneg (sub_nonneg.mpr (r.trans bl)) (show 0 ≤ 1/2+d by linarith)]
  have cp (d : ℝ) (hd : d ∈ Icc 0 (2/n)) : 1/2 < cos (phase n k d) := by
    have e := (aux d hd).1
    rw [← cos_pi_div_three]
    exact strictAntiOn_cos ⟨e.1.le,by linarith [e.2,pi_pos]⟩
      ⟨by positivity,by linarith [pi_pos]⟩ e.2
  have mon (d : ℝ) (hd : d ∈ Icc 0 (2/n)) :
      StrictMonoOn (radial n k d) (Icc 0 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold radial; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have sp := sinh_pos_iff.mpr hx.1
    have e := ((hasDerivAt_cosh x).mul_const (cos d)).sub
      (((((hasDerivAt_id' x).div_const n).cosh).mul_const
        (cos (phase n k d))).const_add (1/2))
    unfold radial
    erw [e.deriv]
    have s := sinh_pos_iff.mpr (div_pos hx.1 np)
    have t := sinh_le_sinh.mpr (show x/n ≤ x by
      rw [div_le_iff₀ np]; nlinarith [hx.1])
    have w : 1/n ≤ 1/4 := by rw [div_le_iff₀ np];linarith
    linarith only [mul_le_mul_of_nonneg_left (aux d hd).2 sp.le,
      mul_le_mul_of_nonneg_left (cos_le_one (phase n k d))
        (mul_nonneg s.le (show 0 ≤ 1/n by positivity)),
      mul_le_mul_of_nonneg_left w s.le,sp,t]
  have low (d : ℝ) (hd : d ∈ Icc 0 (2/n)) : radial n k d 0 < 0 := by
    simp only [radial,zero_div,cosh_zero,one_mul]
    linarith only [cp d hd,cos_le_one d]
  have high (d : ℝ) (hd : d ∈ Icc 0 (2/n)) : 0 < radial n k d 2 := by
    have c := cosh_le_cosh.mpr (show |2/n| ≤ |(1:ℝ)| by
      rw [abs_of_pos bp,abs_one];linarith)
    unfold radial
    linarith only [mul_le_mul_of_nonneg_left (aux d hd).2 (cosh_pos 2).le,
      endpoints.1,endpoints.2,c,
      mul_le_mul_of_nonneg_left (cos_le_one (phase n k d)) (cosh_pos (2/n)).le]
  obtain ⟨f,fc,hf⟩ := slice (radial n k) (2/n) (by intro a;unfold radial phase;fun_prop)
    (by intro d _;unfold radial;fun_prop) mon low high
  let g := fun d => sinh (f d)*sin d-sinh (f d/n)*sin (phase n k d)
  have gc : ContinuousOn g (Icc 0 (2/n)) := by unfold g phase; fun_prop
  have gl : g 0 < 0 := by
    have h : (0:ℝ) ∈ Icc 0 (2/n) := ⟨le_rfl,bp.le⟩
    have e := (aux 0 h).1
    have s := sin_pos_of_pos_of_lt_pi e.1 (by linarith [e.2,pi_pos])
    simp only [g,sin_zero,mul_zero,zero_sub,neg_lt_zero]
    exact mul_pos (sinh_pos_iff.mpr (div_pos (hf _ h).1.1 np)) s
  have gr : 0 < g (2/n) := by
    have a := (hf (2/n) ⟨bp.le,le_rfl⟩).1.1
    have b : 1/n < sin (2/n) := by
      have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp.le bl 2) bp.le
      rw [show 1/n = (2/n)/2 by ring]
      linarith only [sin_gt_sub_cube bp,l,bp]
    have t := Spectral.sinh_contract a.le (show 0 ≤ 1/n by positivity)
      (by rw [div_le_iff₀ np];linarith)
    rw [show 1/n*f (2/n) = f (2/n)/n by ring] at t
    unfold g
    linarith only [mul_lt_mul_of_pos_left b (sinh_pos_iff.mpr a), t,
      mul_le_mul_of_nonneg_left (cos_le_one 0) (sinh_pos_iff.mpr a).le,
      mul_le_mul_of_nonneg_left (sin_le_one (phase n k (2/n)))
        (sinh_pos_iff.mpr (div_pos a np)).le]
  obtain ⟨d,h,e⟩ := intermediate_value_Ioo bp.le gc (show (0:ℝ) ∈ Ioo (g 0) (g (2/n)) from ⟨gl,gr⟩)
  have w := hf d (Ioo_subset_Icc_self h)
  refine ⟨f d,phase n k d,w.1,?_⟩
  have ee : n*phase n k d = k*π+d := mul_div_cancel₀ _ np.ne'
  rw [ee,add_sub_cancel_left]
  exact ⟨by linarith [h.1],by linarith [h.2,pi_gt_three],sub_eq_zero.mp w.2,sub_eq_zero.mp e⟩
end Sector
end
