import Compress
import Radial
import Basis
import Measure
open Sines NewtonTrace RootEnergy Band Spectral Radial Real
noncomputable section
namespace MeasureLT

theorem large_log (m : ℕ) (hm : 7 ≤ m) : 1/6 < (family (m+1)).logMahlerMeasure := by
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
  apply lt_of_lt_of_le _ hh
  unfold eta
  simp_rw [price_eig (show (2:ℝ) ≤ m by linarith)]
  rw [Fin.sum_univ_eq_sum_range (fun i => spectralTerm m ((i:ℝ)+1))]
  exact all_spectral_sums m hm

theorem large (n : ℕ) (hn : 8 ≤ n) : 59/50 < (family n).mahlerMeasure := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  apply from_cost _ (by omega)
  rw [← log_cost _ (by omega)]
  exact large_log m (by omega)
end MeasureLT
