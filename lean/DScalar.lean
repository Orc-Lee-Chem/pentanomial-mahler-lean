import Doubles
open Real Finset
noncomputable section
namespace Dbl

def funG (x : ℝ) := if 3*x<1 then arsinh (√(2*cos (x*π)-1)) else 0
def coeffOK (m r a : ℕ) : Bool :=
  let v := growS^[5] (a^2,32000000^2-a^2)
  let w := growC^[5] ((3927*r)^2,(40000*m)^2)
  decide (a < 32000000 ∧ v.1*w.2+w.1*v.2 ≤ v.2*w.2)
def rowOK (chk : ℕ → ℕ → ℕ → Bool) (m : ℕ) : List ℕ → Bool
  | [] => true
  | a::l => chk m (l.length+1) a && rowOK chk m l
def valid (m t : ℕ) (l : List ℕ) :=
  decide (l.length=(m-1)/3 ∧ t*m < l.sum) && rowOK coeffOK m l
def total (m : ℕ) := ∑ i ∈ range ((m-1)/3), funG (((i:ℝ)+1)/m)

theorem cert (m r a : ℕ) (hm : 0 < m) (hr : 3*r<m) (hc : coeffOK m r a) :
    (a:ℝ)/1000000 ≤ funG ((r:ℝ)/m) := by
  let v := growS^[5] (a^2,32000000^2-a^2)
  let w := growC^[5] ((3927*r)^2,(40000*m)^2)
  have d : a < 32000000 ∧ v.1*w.2+w.1*v.2 ≤ v.2*w.2 := of_decide_eq_true hc
  have p : (0:ℝ)<m := by exact_mod_cast hm
  let x := (r:ℝ)/m*π
  have st : bound w (defect x) := by
    have le : x/32*((↑(40000*m:ℕ)):ℝ) ≤ (↑(3927*r:ℕ):ℝ) := by
      unfold x
      push_cast
      field_simp
      linarith only [mul_le_mul_of_nonneg_left pi_lt_d4.le (Nat.cast_nonneg (α := ℝ) r),
        Nat.cast_nonneg (α := ℝ) r]
    have z := grow_iter growC defect growC_ok 5 (x/32) _
      (startC _ _ _ (by positivity) (by unfold x; positivity) le)
    rw [show (2:ℝ)^5*(x/32)=x by ring] at z
    exact z
  have ss : bound v (sinh ((a:ℝ)/1000000)^2) := by
    have z := grow_iter growS (fun y => sinh y ^ 2) growS_ok 5 _ _ (startS _ _ d.1)
    rw [show (2:ℝ)^5*((a:ℝ)/(↑(32000000:ℕ):ℝ))=a/1000000 by push_cast; ring] at z
    exact z
  have dd : (v.1:ℝ)*w.2+w.1*v.2 ≤ v.2*w.2 := by exact_mod_cast d.2
  have h : 3*((r:ℝ)/m)<1 := by
    rw [← mul_div_assoc,div_lt_iff₀ p,one_mul]
    exact_mod_cast hr
  rw [funG,ite_eq_left h,← sinh_le_sinh,sinh_arsinh]
  apply le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (mul_pos ss.1 st.1)
  have t := mul_le_mul_of_nonneg_right st.2 ss.1.le
  unfold defect x at t
  linarith only [dd,t,mul_le_mul_of_nonneg_right ss.2 st.1.le]


theorem row (chk : ℕ → ℕ → ℕ → Bool)
    (ok : ∀ m r a : ℕ, 0 < m → 3*r<m → chk m r a → (a:ℝ)/1000000 ≤ funG ((r:ℝ)/m))
    (m : ℕ) (l : List ℕ) (hm : 0 < m) (hr : l.length ≤ (m-1)/3)
    (hc : rowOK chk m l) : (l.sum:ℝ)/1000000 ≤ ∑ i ∈ range l.length, funG (((i:ℝ)+1)/m) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [rowOK,Bool.and_eq_true] at hc
    rw [List.sum_cons,Nat.cast_add,add_div,List.length_cons,sum_range_succ,add_comm]
    have ht : 3*(l.length+1) < m := by clear hc ih; simp at hr; omega
    have hl : l.length ≤ (m-1)/3 := (Nat.le_succ _).trans hr
    have t := ok m (l.length+1) a hm ht hc.1
    rw [Nat.cast_add,Nat.cast_one] at t
    exact add_le_add (ih hl hc.2) t

theorem by_row {m t : ℕ} (hm : 0 < m) (l : List ℕ) (h : valid m t l) :
    (t:ℝ)/1000000*m < total m := by
  have d : (l.length=(m-1)/3 ∧ t*m < l.sum) ∧ rowOK coeffOK m l := by
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h
  have z := row coeffOK cert m l hm d.1.1.le d.2
  rw [d.1.1] at z
  apply lt_of_lt_of_le _ z
  rw [div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right (by exact_mod_cast d.1.2) (by norm_num)

end Dbl
