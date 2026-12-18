import Compress
import Radial
import Basis
import Measure
open Sines NewtonTrace RootEnergy Band Spectral Radial Real
noncomputable section
namespace MeasureLT

theorem spectrum (m : ℕ) (hm : 7 ≤ m) :
    ∑ i ∈ Finset.range ((m-1)/3), spectralTerm m ((i:ℝ)+1) ≤ (family (m+1)).logMahlerMeasure := by
  have hp : (7:ℝ) ≤ m := by exact_mod_cast hm
  have dp : 0 < (m:ℝ)-1/2 := by linarith
  have ap : 0 < amp m := by
    have ep : 0 < (m:ℝ)-1 := by linarith
    unfold amp
    positivity
  have hn : 2 ≤ m+1 := by omega
  have he (i : I m) : 0 < eta m i := by
    have a := (negative_modes m (i.val+1) (by omega) (by omega) (by omega)).mpr (by omega)
    simpa [eta] using a
  have hh := Compress.spectral (m+1) hn (h (m+1)) (weight ((m:ℝ)-1/2))
    (fun z => (exp_pos _).ne') (V m) (eta m) (amp m) ((m:ℝ)-1/2) ap dp he (orth m hm)
    (by rw [gram_eq _ (by omega)]; exact action m hm) (column m hm)
  rw [log_cost _ hn]
  apply le_trans _ hh
  unfold eta
  simp_rw [price_eig (show (2:ℝ) ≤ m by linarith)]
  rw [Fin.sum_univ_eq_sum_range (fun i => spectralTerm m ((i:ℝ)+1))]


theorem price_uniform (m r : ℝ) (hm : 2 ≤ m) :
    arsinh (√(2*cos (r*π/m)-1)) ≤ m*spectralTerm m r := by
  let d := m-1/2
  let s := √(m^2-1)
  let v := √(2*cos (r*π/m)-1)
  have mp : 0 < m := by linarith
  have dp : 0 < d := by unfold d; linarith
  have ds : d ≤ s := by
    apply le_sqrt_of_sq_le
    unfold d
    linarith
  have sp := dp.trans_le ds
  have sm : s ≤ m := (sqrt_le_left mp.le).mpr (by linarith)
  have vn : 0 ≤ v := sqrt_nonneg _
  have g : d/m*arsinh v ≤ arsinh (d*v/s) := by
    rw [← sinh_le_sinh,sinh_arsinh]
    apply (sinh_contract (arsinh_nonneg_iff.mpr vn) (div_nonneg dp.le mp.le)
      ((div_le_one mp).mpr (ds.trans sm))).trans
    rw [sinh_arsinh,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg dp.le vn) sp sm
  change arsinh v ≤ m*(arsinh (d*v/s)/d)
  rw [div_mul_eq_mul_div,div_le_iff₀ mp] at g
  rw [← mul_div_assoc,le_div_iff₀ dp]
  linarith only [g]

theorem from_sharp_log (n : ℕ) (hn : 2 ≤ n) (h : 223250/1000000 < (family n).logMahlerMeasure) :
    12501/10000 < (family n).mahlerMeasure := by
  rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure] at h
  have g := exp_lt_exp.mpr h
  rw [exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero (Actual.leading n hn).2.ne_zero)] at g
  have z := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 223250/1000000) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at z
  linarith only [z,g]

end MeasureLT
