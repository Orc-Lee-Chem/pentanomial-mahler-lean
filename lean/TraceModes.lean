import NewtonTrace
import FrameBound
open Real
namespace NewtonTrace

theorem trace_entry (N d : ℕ) (hN : 5 ≤ N) (hd : d ≤ N-3) (l : List ℂ)
    (hlen : l.length = 2*N) (hl : poly l = family N) :
    2*(ps l d).re - (ps l (N+d)).re - (ps l (N-d)).re =
    (if d=0 then (2:ℝ)*N else if d=1 then -2*N else 0) := by
  apply Spectral.entry N d (fun i => (ps l i).re) _ _ _ _ _ hN hd
  · rw [trace_zero, hlen]
    simp
  · rw [family_trace N hN l hl N (by omega) (by omega), ite_eq_left (by omega)]
    simp
  · rw [family_trace N hN l hl (N+1) (by omega) (by omega), ite_eq_left (by omega)]
    simp
  · rw [family_trace N hN l hl (N-1) (by omega) (by omega), ite_eq_left (by omega)]
    simp [Nat.cast_sub (show 1 ≤ N by omega)]
  · intro j hj hu a b c
    rw [family_trace N hN l hl j hj hu, ite_eq_right (by omega)]
    simp

noncomputable def mode (m r i : ℕ) := sin ((i:ℝ)*((r:ℝ)*π/m))

theorem sine_mode (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r < m) :
    mode m r 0 = 0 ∧ mode m r m = 0 ∧ 0 < mode m r 1 ∧
    ∀ i : ℕ, 1 ≤ i → i < m →
      2*((m:ℝ)+1)*(mode m r i-mode m r (i-1)-mode m r (i+1)) =
      -2 * Spectral.eig m r * mode m r i := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have rm : (r:ℝ) < m := by exact_mod_cast hrm
  refine ⟨by simp [mode], ?_, ?_, ?_⟩
  · unfold mode
    rw [mul_div_cancel₀ _ mp.ne', sin_nat_mul_pi]
  · simp only [mode, Nat.cast_one, one_mul]
    exact sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ mp).mpr (by rw [mul_comm π]; exact mul_lt_mul_of_pos_right rm pi_pos))
  · intro i hi _
    unfold mode Spectral.eig
    rw [Nat.cast_sub hi, Nat.cast_one, Nat.cast_succ, sub_mul, add_mul, one_mul, sin_sub, sin_add]
    ring

theorem negative_modes (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r < m) :
    0 < Spectral.eig m r ↔ r ≤ (m-1)/3 := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have rm : (r:ℝ) < m := by exact_mod_cast hrm
  have q : (r:ℝ)*π/m < π :=
    (div_lt_iff₀ mp).mpr (by rw [mul_comm π]; exact mul_lt_mul_of_pos_right rm pi_pos)
  have red : 0 < Spectral.eig m r ↔ cos (π/3) < cos ((r:ℝ)*π/m) := by
    unfold Spectral.eig
    rw [cos_pi_div_three,mul_pos_iff_of_pos_left (by positivity)]
    constructor <;> intro H <;> linarith
  rw [red]
  have e : (r:ℝ)*π/m < π/3 ↔ r ≤ (m-1)/3 := by
    have e' : (r:ℝ)*π/m < π/3 ↔ 3*(r:ℝ)<m := by
      field_simp
    rw [e']
    norm_cast
    omega
  rw [← e]
  exact strictAntiOn_cos.lt_iff_gt
    (show π/3 ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩)
    (show (r:ℝ)*π/m ∈ Set.Icc (0:ℝ) π from ⟨by positivity,q.le⟩)

end NewtonTrace
