import GMeasure
import GHeight
open Polynomial NewtonTrace
namespace Graeffe

theorem lower {n k a b : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (h : lowCheck n k a b) :
    (a:ℝ)/b < (family n).mahlerMeasure := by
  let l := iterL k (initL n)
  have he := (sandwich l).2
  unfold l at he
  rw [iter_measure,h_start n hn] at he
  have hc : (2:ℝ)^l.length*(a:ℝ)^(2^k) < (heightL l:ℝ)*(b:ℝ)^(2^k) := by
    exact_mod_cast (show 2^l.length*a^(2^k) < heightL l*b^(2^k) from h)
  by_contra! hle
  have hp : (0:ℝ)<b := by exact_mod_cast hb
  have hl := pow_le_pow_left₀ (mul_nonneg (mahlerMeasure_nonneg _) hp.le) ((le_div_iff₀ hp).mp hle) (2^k)
  rw [mul_pow] at hl
  have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ (2:ℝ)^l.length by positivity)
  rw [← mul_assoc] at hh
  have hlower := hc.trans_le (mul_le_mul_of_nonneg_right he (pow_nonneg hp.le (2^k)))
  exact hlower.not_ge hh

theorem upper {n k a b : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (h : highCheck n k a b) :
    (family n).mahlerMeasure < (a:ℝ)/b := by
  have he := (sandwich (iterL k (initL n))).1
  rw [iter_measure,h_start n hn] at he
  have hc : (heightL (iterL k (initL n)):ℝ)*(b:ℝ)^(2^k) < (a:ℝ)^(2^k) := by
    exact_mod_cast (show heightL (iterL k (initL n))*b^(2^k) < a^(2^k) from h)
  by_contra! hle
  have hp : (0:ℝ)<b := by exact_mod_cast hb
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg a) ((div_le_iff₀ hp).mp hle) (2^k)
  rw [mul_pow] at hl
  exact hc.not_ge (hl.trans (mul_le_mul_of_nonneg_right he (pow_nonneg hp.le _)))

end Graeffe
