import RootEnergy
open Matrix RootEnergy Real
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace Compress

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem half {P : Matrix ι ι ℂ} (h : (P+P).PosSemidef) : P.PosSemidef := by
  have a := h.smul (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [← two_smul ℝ P,smul_smul,show (1:ℝ)/2*2=1 by norm_num,one_smul] at a
  exact a

omit [DecidableEq κ] in
theorem project (V : Matrix ι κ ℂ) (B : Matrix κ J ℂ) (G : Matrix κ κ ℂ)
    (E : Matrix ι ι ℂ) (ho : V*Vᴴ = 1)
    (hev : V*G = -(E*V+E*V)) (hp : (G+(B*Bᴴ+B*Bᴴ)).PosSemidef) :
    ((V*B)*(V*B)ᴴ-E).PosSemidef := by
  have a := hp.mul_mul_conjTranspose_same V
  rw [Matrix.mul_add,hev,Matrix.add_mul,Matrix.neg_mul,Matrix.add_mul,
    Matrix.mul_assoc E V,ho,Matrix.mul_one,Matrix.mul_add,Matrix.add_mul,
    ← Matrix.mul_assoc V B Bᴴ, Matrix.mul_assoc (V*B) Bᴴ,← conjTranspose_mul] at a
  apply half
  convert a using 1
  abel

omit [Fintype J] in
theorem contraction (V : Matrix ι κ ℂ) (B : Matrix κ J ℂ) (ho : V*Vᴴ = 1) (j : J) :
    ∑ i, Complex.normSq ((V*B) i j) ≤ ∑ i, Complex.normSq (B i j) := by
  have e : (1 - Vᴴ*V).PosSemidef := by
    have a := posSemidef_conjTranspose_mul_self (1-Vᴴ*V)
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc Vᴴ V,← Matrix.mul_assoc V Vᴴ V,ho,Matrix.one_mul,sub_self,sub_zero] at a
    exact a
  have w := e.conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← Matrix.mul_assoc Bᴴ Vᴴ V,
    Matrix.mul_assoc (Bᴴ*Vᴴ) V B,← conjTranspose_mul] at w
  have a := sub_nonneg.mp (show 0 ≤ (Bᴴ*B) j j - ((V*B)ᴴ*(V*B)) j j from w.diag_nonneg (i:=j))
  have di {δ : Type} [Fintype δ] (X : Matrix δ J ℂ) :
      (Xᴴ*X) j j = ↑(∑ k, Complex.normSq (X k j)) := by
    rw [Matrix.mul_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj]
  rw [di,di] at a
  exact Complex.real_le_real.mp a

theorem enumerate {α : Type} [AddCommMonoid α] (l : List ℂ) (f : ℂ → α) :
    ((l : Multiset ℂ).map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    change ((z ::ₘ (l : Multiset ℂ)).map f).sum = ∑ i : Fin (l.length+1), f ((z::l).get i)
    rw [Multiset.map_cons,Multiset.sum_cons,Fin.sum_univ_succ,ih]
    simp

def columns (l : List ℂ) (v : ℂ → κ → ℂ) : Matrix κ (Fin l.length) ℂ :=
  Matrix.of (fun i j => v (l.get j) i)

omit [Fintype κ] [DecidableEq κ] in
theorem as_matrix (l : List ℂ) (v : ℂ → κ → ℂ) :
    mass (l : Multiset ℂ) v = columns l v * (columns l v)ᴴ := by
  rw [mass,enumerate]
  ext i j : 2
  rw [Matrix.sum_apply,Matrix.mul_apply]
  rfl

theorem spectral (n : ℕ) (hn : 2 ≤ n) (v : ℂ → κ → ℂ) (w : ℂ → ℝ)
    (hw : ∀ z, w z ≠ 0) (V : Matrix ι κ ℂ) (η : ι → ℝ) (A D : ℝ)
    (ha : 0 < A) (hd : 0 < D) (he : ∀ i, 0 < η i) (ho : V*Vᴴ = 1)
    (hev : let E := diagonal (fun i => (η i : ℂ))
           V * gram n v = -(E*V + E*V))
    (bound : ∀ z : ℂ, 1 < ‖z‖ →
      √(∑ i, Complex.normSq (diff v w z i)) ≤ A*sinh (D*log ‖z‖)) :
    ∑ i, Spectral.price A D (η i) ≤ ((outside n).map (fun z => log ‖z‖)).sum := by
  let l := (outside n).toList
  have el : (l : Multiset ℂ) = outside n := Multiset.coe_toList _
  let B := columns l (diff v w)
  have e : mass (outside n) (diff v w) = B*Bᴴ := by rw [← el,as_matrix]
  have hp := energy n hn v w hw
  dsimp only at hp
  rw [e] at hp
  rw [← el,enumerate]
  apply MatrixFrame.from_matrix (V*B) η (fun j => log ‖l.get j‖) A D ha hd he (project V B _ _ ho hev hp)
  intro j
  have hz : l.get j ∈ outside n := by rw [← el];exact List.get_mem l j
  exact (sqrt_le_sqrt (contraction V B ho j)).trans (bound _ (Multiset.mem_filter.mp hz).2)
end Compress
