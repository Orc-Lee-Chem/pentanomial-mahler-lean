import Quadratic
open Polynomial NewtonTrace TraceRoots QuadLT
noncomputable section
namespace LiftLT

theorem on_reals (p q : ℂ[X]) (h : ∀ x : ℝ, x ≠ 0 → p.eval (x:ℂ) = q.eval (x:ℂ))
    (h0 : p.eval 0 = q.eval 0) : p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨x,rfl⟩
  by_cases a : x = 0
  · simpa [a] using h0
  exact h x a

theorem lifted (x : ℝ) (hx : x ≠ 0) (s : ℂ) :
    (Q s).eval (x:ℂ) = (x:ℂ)*((↑(x+x⁻¹):ℂ)-s) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  simp [Q]
  field_simp
  ring

theorem eval6 (x : ℝ) (hx : x ≠ 0) :
    (family 6).eval (x:ℂ) = (x:ℂ)^6 * (↑(x+x⁻¹)-1) * (ev qL (x+x⁻¹):ℂ) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  norm_num [family,lehmer_equation]
  field_simp
  ring

theorem eval7 (x : ℝ) (hx : x ≠ 0) :
    (family 7).eval (x:ℂ) = (x:ℂ)^7 * (ev q7 (x+x⁻¹):ℂ) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  norm_num [family,seven_equation]
  field_simp
  ring

def L : ℂ[X] := X^10+X^9-X^7-X^6-X^5-X^4-X^3+X+1
def lambdaL : ℝ := L.mahlerMeasure
theorem factor6 : family 6 = Q 1 * L := by
  norm_num [family,Q,L]
  ring

set_option maxHeartbeats 1500000 in
theorem six : 1 < lambdaL ∧ lambdaL < 59/50 ∧ (family 6).mahlerMeasure = lambdaL ∧
    L.eval (lambdaL:ℂ) = 0 := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,hu,hl,hr,he⟩ := trace_lehmer
  have f : family 6 = Q 1*Q a*Q b*Q c*Q d*Q e := by
    apply on_reals
    · intro x hx
      rw [eval6 x hx,he]
      simp only [eval_mul,lifted x hx,Complex.ofReal_mul,Complex.ofReal_sub]
      ring
    · norm_num [Q,family]
  have h1 : (Q 1).mahlerMeasure = 1 := by simpa using circle 1 (by norm_num) (by norm_num)
  have eql : (family 6).mahlerMeasure = lambdaL := by
    rw [factor6,mahlerMeasure_mul,h1,one_mul];rfl
  have em : lambdaL = (Q e).mahlerMeasure := by
    rw [← eql,f]
    simp only [mahlerMeasure_mul,h1,circle a ha.le (by linarith),
      circle b (by linarith) (by linarith),circle c (by linarith) (by linarith),
      circle d (by linarith) (by linarith),one_mul]
  obtain ⟨hp,et⟩ := positive e hl
  rw [← em] at hp et
  refine ⟨hp,?_,eql,?_⟩
  · have hh := et.symm.trans_lt hr
    have t := mul_lt_mul_of_pos_right hh (show 0<lambdaL by linarith)
    rw [add_mul,inv_mul_cancel₀ (by linarith : lambdaL ≠ 0)] at t
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ lambdaL-50/59 by linarith)]
  · have hz : lambdaL ≠ 0 := by linarith
    have t : (family 6).eval (lambdaL:ℂ) = 0 := by
      rw [f,eval_mul,lifted _ hz,← et,sub_self,mul_zero,mul_zero]
    rw [factor6,eval_mul,lifted _ hz,← et] at t
    exact (mul_eq_zero.mp t).resolve_left (mul_ne_zero (by exact_mod_cast hz)
      (sub_ne_zero.mpr (by exact_mod_cast (show e ≠ 1 by linarith))))

def nonreal (u v : ℝ) := (u:ℂ) + (v:ℂ)*Complex.I

theorem pairprod (x u v : ℝ) :
    ((x:ℂ)-nonreal u v)*((x:ℂ)-nonreal u (-v)) = ↑((x-u)^2+v^2) := by
  unfold nonreal
  push_cast
  linear_combination -(v:ℂ)^2 * Complex.I_sq

set_option maxHeartbeats 1800000 in
theorem seven : 59/50 < (family 7).mahlerMeasure := by
  obtain ⟨a,b,c,d,e,_,_,_,_,hl,hb,he⟩ := trace_seven
  let u := -(a+b+c+d+e)/2
  let v := Real.sqrt (betaSq a b c d e)
  have hv : v^2 = betaSq a b c d e := Real.sq_sqrt (by linarith)
  have hpos : 1/10 < v := by
    have nn : 0 ≤ v := Real.sqrt_nonneg _
    nlinarith
  have f : family 7 = Q a*Q b*Q c*Q d*Q e*(Q (nonreal u v)*Q (nonreal u (-v))) := by
    apply on_reals
    · intro x hx
      rw [eval7 x hx,he]
      simp only [eval_mul,lifted x hx]
      conv_rhs => rhs; rw [mul_mul_mul_comm]
      rw [pairprod,hv]
      rw [show (x+x⁻¹-u) = x+x⁻¹+(a+b+c+d+e)/2 by unfold u;ring]
      simp only [Complex.ofReal_mul,Complex.ofReal_sub]
      ring
    · norm_num [Q,family]
  have h1 : 21/20 < (Q (nonreal u v)).mahlerMeasure := by
    apply QuadLT.nonreal
    simpa [nonreal,abs_of_pos (show 0 < v by linarith)] using hpos
  have h2 : 21/20 < (Q (nonreal u (-v))).mahlerMeasure := by
    apply QuadLT.nonreal
    simpa [nonreal,abs_of_pos (show 0 < v by linarith)] using hpos
  have h3 : 57/50 < (Q e).mahlerMeasure := by
    obtain ⟨h,hh⟩ := positive e (by linarith)
    have h' : (57/50:ℝ)+50/57 < (Q e).mahlerMeasure + ((Q e).mahlerMeasure)⁻¹ := by linarith
    have t := mul_lt_mul_of_pos_right h' (show 0 < (Q e).mahlerMeasure by linarith)
    rw [add_mul _ _ (Q e).mahlerMeasure,add_mul,inv_mul_cancel₀ (by linarith :
      (Q e).mahlerMeasure ≠ 0)] at t
    by_contra! hh'
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ (Q e).mahlerMeasure-50/57 by linarith)]
  rw [f]
  simp only [mahlerMeasure_mul]
  have low := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (ge a) (ge b)) (ge c)) (ge d)
  apply lt_of_lt_of_le (b := (1:ℝ)*(57/50)*((21/20)*(21/20))) (by norm_num)
  exact mul_le_mul (mul_le_mul low h3.le (by norm_num) (by linarith only [low]))
    (mul_le_mul h1.le h2.le (by norm_num) (by linarith only [h1])) (by norm_num)
    (by have := ge (e:ℂ); exact mul_nonneg (by linarith only [low]) (by linarith))
end LiftLT
