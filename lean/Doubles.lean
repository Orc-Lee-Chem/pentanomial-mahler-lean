import Large
open Real Spectral
noncomputable section
namespace Dbl

def growS (v : ℕ × ℕ) := (4*v.1*(v.2+v.1),v.2^2)
def growC (v : ℕ × ℕ) :=
  if v.1 ≤ 2*v.2 then (v.1*(4*v.2-v.1),v.2^2) else (4,1)

def bound (v : ℕ × ℕ) (x : ℝ) : Prop := 0 < (v.2:ℝ) ∧ x*v.2 ≤ v.1

def defect (x : ℝ) := 2*(1-cos x)

theorem growS_ok (x : ℝ) (v : ℕ × ℕ) (h : bound v (sinh x ^ 2)) :
    bound (growS v) (sinh (2*x) ^ 2) := by
  obtain ⟨hp,he⟩ := h
  simp only [bound,growS,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    sinh_two_mul,mul_pow,cosh_sq]
  refine ⟨by positivity,?_⟩
  have hh := mul_le_mul he (add_le_add_right he (v.2:ℝ))
    (by positivity) (Nat.cast_nonneg _)
  linarith only [hh]

theorem growC_ok (x : ℝ) (v : ℕ × ℕ) (h : bound v (defect x)) :
    bound (growC v) (defect (2*x)) := by
  obtain ⟨hp,he⟩ := h
  unfold growC
  split
  · rename_i h
    have le : (v.1:ℝ) ≤ 2*v.2 := by exact_mod_cast h
    have hh := mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 4*(v.2:ℝ)-v.1-defect x*v.2 by linarith)
    simp only [bound,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (show v.1 ≤ 4*v.2 by omega),
      Nat.cast_ofNat]
    refine ⟨by positivity,?_⟩
    unfold defect at *
    rw [cos_two_mul]
    linarith only [hh]
  · simp only [bound,defect,Nat.cast_one,Nat.cast_ofNat,mul_one]
    exact ⟨by norm_num,by linarith [neg_one_le_cos (2*x)]⟩

theorem grow_iter (g : ℕ × ℕ → ℕ × ℕ) (f : ℝ → ℝ)
    (step : ∀ x v, bound v (f x) → bound (g v) (f (2*x)))
    (k : ℕ) (x : ℝ) (v : ℕ × ℕ) (h : bound v (f x)) :
    bound (g^[k] v) (f (2^k*x)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact step _ _ ih

theorem sinh_upper (x : ℝ) (h : 0 ≤ x) : sinh x ≤ x*cosh x := by
  rcases h.eq_or_lt with he|hl
  · simp [← he]
  have z := sinh_convex.slope_le_of_hasDerivAt (show (0:ℝ) ∈ Set.Ici 0 by simp)
    (show x ∈ Set.Ici (0:ℝ) from h) hl (hasDerivAt_sinh x)
  rw [slope_def_field,sinh_zero,sub_zero,sub_zero,div_le_iff₀ hl] at z
  linarith only [z]

theorem startS (a b : ℕ) (h : a < b) :
    bound (a^2,b^2-a^2) (sinh ((a:ℝ)/b)^2) := by
  have ab : (a:ℝ)<b := by exact_mod_cast h
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have he := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (by positivity : 0 ≤ (a:ℝ)/b))
    (sinh_upper _ (by positivity)) 2
  rw [mul_pow,cosh_sq,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
  simp only [bound,Nat.cast_sub (Nat.pow_le_pow_left h.le 2),Nat.cast_pow]
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) a],by linarith only [he]⟩

theorem startC (a b : ℕ) (x : ℝ) (hp : 0 < (b:ℝ)) (h : 0 ≤ x) (le : x*b ≤ a) :
    bound (a^2,b^2) (defect x) := by
  have he := one_sub_sq_div_two_le_cos (x := x)
  simp only [bound,defect,Nat.cast_pow]
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (b:ℝ)),
    pow_le_pow_left₀ (by positivity) le 2]

end Dbl
