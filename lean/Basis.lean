import Gram
open NewtonTrace Band Matrix Real Spectral Finset
noncomputable section
namespace Sines
abbrev J (m : ℕ) := Fin (m+1-2)
abbrev I (m : ℕ) := Fin ((m-1)/3)

def eta (m : ℕ) (i : I m) := eig m ((i.val:ℝ)+1)
def E (m : ℕ) : Matrix (I m) (I m) ℂ := diagonal (fun i => (eta m i:ℂ))
def sq (m : ℕ) (r : ℕ) := ∑ j : J m, mode m r (j.val+1)^2
def row (m : ℕ) (r j : ℕ) : ℂ := ↑(mode m r j / √(sq m r))
def V (m : ℕ) : Matrix (I m) (J m) ℂ :=
  Matrix.of (fun i j => row m (i.val+1) (j.val+1))

theorem eval_sum (m : ℕ) (g : ℕ → ℂ) (g0 : g 0 = 0) (gm : g m = 0) (j : J m) :
    (∑ k : J m, g (k.val+1)*val (m+1) (k.val-j.val+(j.val-k.val))) =
    2*((m:ℂ)+1)*(g (j.val+1)-g j.val-g (j.val+2)) := by
  let c := 2*((m:ℂ)+1)
  have he (k : ℕ) : g (k+1)*val (m+1) (k-j.val+(j.val-k)) =
      (if k=j.val then c*g (j.val+1) else 0) -
      (if k+1=j.val then c*g j.val else 0) -
      (if k=j.val+1 then c*g (j.val+2) else 0) := by
    unfold Band.val c
    push_cast
    split_ifs with h h1 h2 h3 h4 h5 h6 h7 h8 <;>
      first | omega | (subst_vars; ring1) |
        (rw [show k+1=j.val by omega];ring1)
  simp_rw [he,sum_sub_distrib]
  have low : (∑ k : J m, if k.val+1=j.val then c*g j.val else 0) = c*g j.val := by
    by_cases hj : j.val=0
    · simp [hj,g0]
    let t : J m := ⟨j.val-1, by omega⟩
    have e (k : J m) : k.val+1=j.val ↔ k=t := by
      rw [Fin.ext_iff]
      unfold t
      simp only
      omega
    simp [e]
  have high : (∑ k : J m, if k.val=j.val+1 then c*g (j.val+2) else 0) = c*g (j.val+2) := by
    by_cases hj : j.val+2=m
    · simp [hj,gm]
    let t : J m := ⟨j.val+1, by omega⟩
    have e (k : J m) : k.val=j.val+1 ↔ k=t := by rw [Fin.ext_iff]
    simp [e]
  rw [low,high]
  simp only [← Fin.ext_iff,sum_ite_eq',mem_univ,ite_true]
  unfold c
  ring

theorem action (m : ℕ) (hm : 7 ≤ m) :
    V m * mat (m+1) = -(E m * V m + E m * V m) := by
  ext i j : 2
  obtain ⟨a,b,_,s⟩ := sine_mode m (i.val+1) (by omega) (by omega) (by omega)
  specialize s (j.val+1) (by omega) (by omega)
  rw [Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,E,Matrix.diagonal_mul]
  change (∑ k : J m, row m (i.val+1) (k.val+1)*val (m+1) (k.val-j.val+(j.val-k.val))) = _
  rw [eval_sum m _ (by simp [row,a]) (by simp [row,b])]
  simp only [V,Matrix.of_apply,row,eta]
  have q := congrArg (fun x : ℝ => (↑(x / √(sq m (i.val+1))) : ℂ)) s
  simp only [Nat.add_sub_cancel] at q
  push_cast at q ⊢
  linear_combination q

theorem unit_row (m : ℕ) (hm : 7 ≤ m) (i : I m) : (V m * (V m)ᴴ) i i = 1 := by
  let r := i.val+1
  have hp : 0 < sq m r := by
    have h := (sine_mode m r (by omega) (by omega) (by unfold r; omega)).2.2.1
    let j : J m := ⟨0, by omega⟩
    have hh : 0 < mode m r (j.val+1)^2 := sq_pos_of_pos h
    exact hh.trans_le (single_le_sum (f:=fun k : J m => mode m r (k.val+1)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
  have ee : ∑ j : J m, (mode m r (j.val+1) / √(sq m r))^2 = 1 := by
    simp_rw [div_pow,sq_sqrt hp.le,← sum_div]
    exact div_self hp.ne'
  rw [Matrix.mul_apply]
  have hh := congrArg Complex.ofReal ee
  rw [Complex.ofReal_sum,Complex.ofReal_one] at hh
  rw [← hh]
  apply sum_congr rfl
  intro j _
  simp [V,row,r,pow_two]

theorem inj (m : ℕ) (hm : 7 ≤ m) : Function.Injective (eta m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have ran (i : I m) : ((i.val:ℝ)+1)*π/m ∈ Set.Icc (0:ℝ) π := by
    have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast (show i.val+1≤m by omega)
    exact ⟨by positivity, (div_le_iff₀ mp).mpr (by rw [mul_comm π];gcongr)⟩
  intro i j h
  unfold eta eig at h
  have a := mul_left_cancel₀ (show (m:ℝ)+1≠0 by positivity) h
  have b := strictAntiOn_cos.injOn (ran i) (ran j) (by linarith only [a])
  have c := mul_right_cancel₀ pi_pos.ne' ((div_left_inj₀ mp.ne').mp b)
  exact Fin.ext (by exact_mod_cast (add_right_cancel c))

theorem orth (m : ℕ) (hm : 7 ≤ m) : V m * (V m)ᴴ = 1 := by
  have hs : (mat (m+1))ᴴ = mat (m+1) := by
    ext i j : 2
    simp only [mat,conjTranspose_apply,Matrix.of_apply]
    rw [add_comm (j.val-i.val) (i.val-j.val)]
    unfold Band.val
    split_ifs <;> simp
  have he : (E m)ᴴ = E m := by simp [E]
  have h := action m hm
  have ha := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,hs,conjTranspose_neg,conjTranspose_add,conjTranspose_mul,he] at ha
  have e := Matrix.mul_assoc (V m) (mat (m+1)) (V m)ᴴ
  rw [h,ha,Matrix.neg_mul,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_assoc (E m),← Matrix.mul_assoc (V m) (V m)ᴴ] at e
  ext i j : 2
  rw [Matrix.one_apply]
  by_cases hij : i=j
  · subst j
    rw [unit_row m hm,ite_eq_left rfl]
  rw [ite_eq_right hij]
  have t := congrArg (fun A => A i j) e
  simp only [Matrix.neg_apply,Matrix.add_apply,E,Matrix.diagonal_mul,Matrix.mul_diagonal] at t
  have ne : (eta m i:ℂ)-(eta m j:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast ((inj m hm).ne hij))
  apply (mul_eq_zero.mp (show ((eta m i:ℂ)-(eta m j:ℂ))*(V m*(V m)ᴴ) i j=0 from ?_)).resolve_left ne
  linear_combination -t/2
end Sines
