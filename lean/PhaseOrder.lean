import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Post-processing of a two-term asymptotic estimate. Put x = sqrt(n / (n+h)).
All centered values in these lemmas have been multiplied by n^(7/2).
These are real inequalities, not proof of the analytic estimate or of the disk certificates.
-/
namespace PhaseOrder

structure Ratio (n h x : ℝ) : Prop where
  hn : 0 < n
  hh : 0 ≤ h
  hx : 0 ≤ x
  eq : (n+h)*x^2 = n

variable {n h x : ℝ}

theorem unit (r : Ratio n h x) : x ≤ 1 := by
  by_contra! h1
  have a := mul_pos (sub_pos.mpr h1) (show 0 < x+1 by linarith only [h1])
  have b := mul_pos r.hn a
  linarith only [r.eq, b, mul_nonneg r.hh (sq_nonneg x)]

theorem pow_bounds (r : Ratio n h x) :
    0 ≤ x^3 ∧ x^3 ≤ 1 ∧ 0 ≤ x^5 ∧ x^5 ≤ 1 := by
  have a := r.hx
  have b := unit r
  have c := mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ 1+x+x^2 by positivity)
  have d := mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ 1+x+x^2+x^3+x^4 by positivity)
  exact ⟨by positivity,by linarith only [c],by positivity,by linarith only [d]⟩

theorem linear_upper (r : Ratio n h x) : 2*n*(1-x) ≤ h := by
  have a := r.hx
  have b := r.hn
  have c := r.hh
  have m : 0 ≤ (n+h)*(1-x)^2*(1+2*x) := by positivity
  have e := congrArg (fun t : ℝ => t*(1-x)) r.eq
  linarith only [m,e,r.eq]

theorem cubic_upper (r : Ratio n h x) : n*(1-x^3) ≤ 3/2*h := by
  have a := r.hx
  have b := r.hn
  have m : 0 ≤ n*(1-x)^2*(x+2) := by positivity
  linarith only [m,linear_upper r]

theorem quintic_upper (r : Ratio n h x) : n*(1-x^5) ≤ 5/2*h := by
  have a := r.hx
  have b := r.hn
  have m : 0 ≤ n*(1-x)^2*(x^3+2*x^2+3*x+4) := by positivity
  linarith only [m,linear_upper r]

theorem cubic_lower (r : Ratio n h x) :
    (3/2)*h*(n-3/2*h) ≤ n^2*(1-x^3) := by
  have a := r.hx
  have b := r.hn
  have c := r.hh
  have m : 0 ≤ (n+h)*x^2*(1-x)^2*(x+2) := by positivity
  have e := congrArg (fun t : ℝ => t*(2+x^3)) r.eq
  have k : 3*h*x^3 ≤ 2*n*(1-x^3) := by linarith only [m,e]
  linarith only [mul_le_mul_of_nonneg_left k r.hn.le,
    mul_le_mul_of_nonneg_left (cubic_upper r) r.hh]

/-- C and D are signed so the leading coefficient is positive.
    A and B are signed centered values at n and n+h on the same scale. -/
theorem signed_step (r : Ratio n h x) (C D A B bound c d : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (lc : c ≤ C) (ld : -d ≤ D)
    (lo : C*n^2+D*n-bound ≤ A)
    (hi : B ≤ C*n^2*x^3+D*n*x^5+bound)
    (gap : 2*bound < c*(3/2)*h*(n-3/2*h)-d*(5/2)*h) :
    B < A := by
  obtain ⟨_,u,_,v⟩ := pow_bounds r
  have a := mul_nonneg (sub_nonneg.mpr lc) (mul_nonneg (sq_nonneg n) (sub_nonneg.mpr u))
  have b := mul_nonneg (sub_nonneg.mpr ld) (mul_nonneg r.hn.le (sub_nonneg.mpr v))
  linarith only [a,b,lo,hi,gap,mul_le_mul_of_nonneg_left (cubic_lower r) hc,
    mul_le_mul_of_nonneg_left (quintic_upper r) hd]

theorem step (r : Ratio n h x) (C D A B bound : ℝ)
    (coeff : (0.03 ≤ C ∧ -0.001 ≤ D) ∨ (0.4 ≤ C ∧ -0.57 ≤ D))
    (regime : (h=3 ∧ 318 ≤ n ∧ bound ≤ 19) ∨ (h=6 ∧ 210 ≤ n ∧ bound ≤ 19) ∨
      (h=3 ∧ 100 ≤ n ∧ bound ≤ 6))
    (lo : C*n^2+D*n-bound ≤ A)
    (hi : B ≤ C*n^2*x^3+D*n*x^5+bound) :
    B < A := by
  rcases coeff with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · apply signed_step r C D A B bound 0.03 0.001 (by positivity) (by positivity) hc hd lo hi
    rcases regime with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩ <;> linarith only [a,b]
  · apply signed_step r C D A B bound 0.4 0.57 (by positivity) (by positivity) hc hd lo hi
    rcases regime with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩ <;> linarith only [a,b]

theorem window_upper (r : Ratio n h x) (small : h ≤ 5)
    (C D A u : ℝ) (cap : -u ≤ C) (hu : 0 ≤ u) (hd : D ≤ 0.57)
    (b : A ≤ C*n^2*x^3+D*n*x^5+19) :
    A ≤ C*n^2 + 7.5*u*n + 0.57*n + 19 := by
  obtain ⟨_,v,l,w⟩ := pow_bounds r
  have a := mul_nonneg (sub_nonneg.mpr cap) (mul_nonneg (sq_nonneg n) (sub_nonneg.mpr v))
  have e : n*(1-x^3) ≤ 7.5 := by linarith only [cubic_upper r, small]
  have f := mul_le_mul_of_nonneg_left e (mul_nonneg hu r.hn.le)
  linarith only [a,f,b,mul_le_mul_of_nonneg_right hd (mul_nonneg r.hn.le l),
    mul_le_mul_of_nonneg_left w r.hn.le]

/-- Applies to neighboring phases in the order (0,5,4,3,1,2). -/
theorem window {k y : ℝ} (p : Ratio n h x) (r : Ratio n k y)
    (hn : 210 ≤ n) (sh : h ≤ 5) (sk : k ≤ 5)
    (C D A C' D' B u v : ℝ)
    (gap : 0.059 ≤ C'-C) (caps : u+v ≤ 1.372)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (cu : -u ≤ C) (cv : C' ≤ v)
    (hd : D ≤ 0.57) (hd' : -0.57 ≤ D')
    (a : A ≤ C*n^2*x^3+D*n*x^5+19)
    (b : C'*n^2*y^3+D'*n*y^5-19 ≤ B) :
    A < B := by
  have s := window_upper p sh C D A u cu hu hd a
  have t := window_upper r sk (-C') (-D') (-B) v (by linarith only [cv]) hv
    (by linarith only [hd']) (by linarith only [b])
  linarith only [s,t,mul_le_mul_of_nonneg_right gap (sq_nonneg n),
    mul_le_mul_of_nonneg_right caps p.hn.le, hn, sq_nonneg (n-210)]

/-- For the proportional interval, this rough rational cap is only
    used for attenuation. The comparison of phases 3 and 1 still
    requires the sharp leading-coefficient inequality. -/
theorem ratio_powers (r : Ratio n h x) (cap : n+h ≤ 1.097*n) :
    20/23 ≤ x^3 ∧ 0.79 ≤ x^5 := by
  have b : 0.9547 ≤ x := by
    by_contra! h1
    have d := mul_pos (sub_pos.mpr h1)
      (show 0 < 0.9547+x by linarith only [r.hx])
    linarith only [mul_pos (add_pos_of_pos_of_nonneg r.hn r.hh) d,cap,r.hn,r.eq]
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.9547) b 3
  have f := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.9547) b 5
  constructor <;> linarith only [e,f]

/-- Every distinct pair other than phases (3,1) lies in one of four bands. -/
theorem wide_gap (X Y C E : ℝ) (lx : 20/23 ≤ X) (ux : X ≤ 1)
    (ly : 20/23 ≤ Y) (uy : Y ≤ 1)
    (bands : (C ≤ -1.3715 ∧ -0.6314 ≤ E) ∨ (C ≤ -0.6313 ∧ -0.0303 ≤ E) ∨
      (C ≤ -0.0302 ∧ 0.4017 ≤ E) ∨ (C ≤ 0.4616 ∧ 0.6099 ≤ E)) :
    0.06 ≤ E*Y-C*X := by
  have hx : 0 ≤ X := by linarith only [lx]
  have hy : 0 ≤ Y := by linarith only [ly]
  rcases bands with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    linarith only [lx,ux,ly,uy,mul_le_mul_of_nonneg_right a hx,mul_le_mul_of_nonneg_right b hy]

/-- A and B here and below are centered and scaled by the smaller index
    to the power 7/2. U and V are the attenuated leading coefficients. -/
theorem wide_order (n A B U V : ℝ) (hn : 210 ≤ n) (gap : 0.06 ≤ V-U)
    (a : A ≤ U*n^2+0.57*n+5.5) (b : V*n^2-0.57*n-5.5 ≤ B) :
    A < B := by
  linarith only [hn,a,b,sq_nonneg (n-210),mul_le_mul_of_nonneg_right gap (sq_nonneg n)]

/-- Critical pair (3,1), allowing equality of the attenuated leading terms.
    X and Y are the fifth powers of the square-root ratios. -/
theorem critical_order (n A B U V X Y D E : ℝ) (hn : 210 ≤ n)
    (leading : U ≤ V) (x0 : 0 ≤ X) (x1 : X ≤ 1) (y : 0.79 ≤ Y)
    (d : D ≤ -0.010) (e : 0.049 ≤ E)
    (a : A ≤ U*n^2+(D*n+5.5)*X) (b : V*n^2+(E*n-5.5)*Y ≤ B) :
    A < B := by
  have n0 : 0 ≤ n := by linarith only [hn]
  have y0 : 0 ≤ Y := by linarith only [y]
  have p : D*n+5.5 ≤ 0.0162*n := by
    linarith only [mul_le_mul_of_nonneg_right d n0,hn]
  have q : 0.0228*n ≤ E*n-5.5 := by
    linarith only [mul_le_mul_of_nonneg_right e n0,hn]
  linarith only [hn,a,b,mul_le_mul_of_nonneg_right leading (sq_nonneg n),
    mul_le_mul_of_nonneg_right p x0,mul_le_mul_of_nonneg_right q y0,
    mul_le_mul_of_nonneg_left x1 n0, mul_le_mul_of_nonneg_left y n0]

end PhaseOrder
