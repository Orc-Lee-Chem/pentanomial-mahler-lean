import Arc
import Ray
open Real Set Filter Topology
noncomputable section
namespace Sector

open Polynomial
def P (n c : ℕ) : ℂ[X] := 1 - C (sig c : ℂ)*(X^(n-1)+X^n+X^(n+1)) + X^(2*n)

theorem original (n : ℕ) : P n 0 = NewtonTrace.family n := by
  simp [P,sig,NewtonTrace.family];ring

theorem lead (n c : ℕ) (hn : 2 ≤ n) :
    (P n c).natDegree = 2*n ∧ (P n c).Monic := by
  have ha : (P n c).natDegree ≤ 2*n := by
    unfold P
    compute_degree; omega
  have hb : (P n c).coeff (2*n) = 1 := by
    simp only [P, coeff_add, coeff_sub,coeff_C_mul, coeff_one, coeff_X_pow]
    split_ifs <;> first | omega | ring
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero ha (hb ▸ one_ne_zero),
    monic_of_natDegree_le_of_coeff_eq_one _ ha hb⟩

def trace (n c : ℕ) (t θ : ℝ) : Prop :=
  cosh (n*t)*cos (n*θ)=sig c*(1/2+cosh t*cos θ) ∧
  sinh (n*t)*sin (n*θ)=sig c*(sinh t*sin θ)

def point (t θ : ℝ) := Complex.exp (⟨t,θ⟩ : ℂ)

theorem radius (t θ : ℝ) : ‖point t θ‖ = exp t := Complex.norm_exp _

theorem inject {a b θ φ : ℝ} (h : θ ∈ Ioo (-π) π) (g' : φ ∈ Ioo (-π) π)
    (e : point a θ = point b φ) : θ = φ :=
  congrArg Complex.im (Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x := ⟨a,θ⟩) (y := ⟨b,φ⟩) h.1 h.2.le g'.1 g'.2.le e)

theorem trace.mirror {n c : ℕ} {t θ : ℝ} (h : trace n c t θ) : trace n c t (-θ) := by
  simp only [trace,mul_neg,cos_neg,sin_neg,neg_inj]
  exact h

theorem trace.inner {n c : ℕ} {t θ : ℝ} (h : trace n c t θ) : trace n c (-t) θ := by
  simp only [trace,mul_neg,cosh_neg,sinh_neg,neg_mul,neg_inj]
  exact h

theorem trace.root {n c : ℕ} {t θ : ℝ} (h : trace n c t θ) (hn : 2 ≤ n) :
    point t θ ∈ (P n c).roots := by
  let w : ℂ := ⟨t,θ⟩
  let z := Complex.exp w
  have zn : z ≠ 0 := Complex.exp_ne_zero _
  have e : z^n + (z^n)⁻¹ = (sig c : ℂ) * (1 + z + z⁻¹) := by
    unfold z
    rw [← Complex.exp_nat_mul,← Complex.exp_neg,← Complex.exp_neg]
    obtain ⟨a,b⟩ := h
    rw [cosh_eq,cosh_eq] at a
    rw [sinh_eq,sinh_eq] at b
    apply Complex.ext
    · simp [Complex.exp_re,Complex.exp_im,w]
      linarith only [a]
    · simp [Complex.exp_re,Complex.exp_im,w]
      linarith only [b]
  have lt : z^n*z⁻¹=z^(n-1) := by
    rw [← div_eq_mul_inv,div_eq_iff zn,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have he := congrArg (fun x : ℂ => z^n*x) e
  rw [mul_add,mul_inv_cancel₀ (pow_ne_zero n zn),mul_left_comm _ (sig c : ℂ),mul_add,mul_add,
    lt] at he
  rw [mem_roots (lead n c hn).2.ne_zero]
  change (P n c).eval z = 0
  simp only [P,eval_add,eval_sub,eval_mul,eval_C,eval_one,eval_pow,eval_X,pow_succ,
    mul_comm 2 n,pow_mul]
  linear_combination he

theorem realRay {n : ℕ} (hn : 2 ≤ n) :
    ∃ t : ℝ, 0<t ∧ trace n 0 t 0 := by
  obtain ⟨a,ha,e⟩ := zero_ray n (by exact_mod_cast hn)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine ⟨a/n,div_pos ha.1 np,?_⟩
  simp [trace,mul_div_cancel₀ _ np.ne',sig,e]

theorem offRay {n c k : ℕ} (hk : 0<k) (hkn : 3*k<n) (he : sig k = sig c) :
    ∃ t θ : ℝ, 0<t ∧ θ ∈ Ioo (0:ℝ) π ∧ k*π<n*θ ∧ n*θ<(k+1:ℝ)*π ∧ trace n c t θ := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨a,θ,ha,l,r,b,d⟩ := ray (n := n) (k := k)
    (by exact_mod_cast (show 4≤n by omega)) (by exact_mod_cast hk)
    (by exact_mod_cast (show 3*k+1≤n by omega))
  have pos := pos_of_mul_pos_right ((show 0 ≤ (k:ℝ)*π by positivity).trans_lt l) np.le
  have top : θ < π := by
    apply lt_of_mul_lt_mul_left _ np.le
    exact r.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k+1≤n by omega)) pi_pos.le)
  refine ⟨a/n,θ,div_pos ha.1 np,⟨pos,top⟩,l,r,?_⟩
  rw [cos_sub,cos_nat_mul_pi,sin_nat_mul_pi,mul_zero,add_zero] at b
  rw [sin_sub,cos_nat_mul_pi,sin_nat_mul_pi,mul_zero,sub_zero] at d
  unfold sig at he
  unfold trace sig
  rw [mul_div_cancel₀ _ np.ne',← he]
  rcases signs k with s|s <;> unfold sig at s <;> rw [s] at b d ⊢ <;>
    constructor <;> linarith only [b,d]
end Sector
end
