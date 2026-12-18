import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Polynomial Finset
namespace NewtonTrace
noncomputable section

/-- The factor list contains labelled roots with repetitions. -/
def poly : List ℂ → ℂ[X]
  | [] => 1
  | z::l => (1 - C z * X) * poly l

def ps : List ℂ → ℕ → ℂ
  | [], _ => 0
  | z::l, n => z^n + ps l n

def conv (a b : ℕ → ℂ) (n : ℕ) := ∑ j ∈ range n, a j * b (n-j)

theorem const_one (l : List ℂ) : (poly l).coeff 0 = 1 := by
  induction l with
  | nil => simp [poly]
  | cons z l ih => simp [poly, sub_mul, mul_assoc, ih]

theorem succ_coeff (z : ℂ) (l : List ℂ) (n : ℕ) :
    (poly (z::l)).coeff (n+1) = (poly l).coeff (n+1) - z * (poly l).coeff n := by
  rw [poly,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul]

theorem conv_power (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    conv a (fun k => z^k) (n+1) = a n*z + z*conv a (fun k => z^k) n := by
  simp only [conv]
  rw [sum_range_succ, Nat.add_sub_cancel_left, pow_one, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega, pow_succ]
  ring

theorem conv_coeff (l : List ℂ) (z : ℂ) (b : ℕ → ℂ) (n : ℕ) :
    conv (poly (z::l)).coeff b (n+1) =
    conv (poly l).coeff b (n+1) - z*conv (poly l).coeff b n := by
  unfold conv
  rw [sum_range_succ',sum_range_succ' (fun j => (poly l).coeff j * b (n+1-j)) n]
  simp only [succ_coeff, const_one, Nat.add_sub_add_right, sub_mul, sum_sub_distrib,
    mul_assoc, ← mul_sum]
  ring

theorem newton (l : List ℂ) (n : ℕ) :
    (n:ℂ) * (poly l).coeff n + conv (poly l).coeff (ps l) n = 0 := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp [conv]
    | succ n => simp [conv,poly,ps,coeff_one]
  | cons z l ih =>
    cases n with
    | zero => simp [conv]
    | succ n =>
      have cv : conv (poly (z::l)).coeff (ps (z::l)) (n+1) =
          conv (poly (z::l)).coeff (fun j => z^j) (n+1) +
          conv (poly (z::l)).coeff (ps l) (n+1) := by
        simp only [conv,ps,mul_add,sum_add_distrib]
      rw [cv, conv_coeff, conv_coeff, conv_power, succ_coeff]
      have h := ih (n+1)
      rw [Nat.cast_succ] at h ⊢
      rw [show conv (poly l).coeff (ps l) n = -((n:ℂ)*(poly l).coeff n) by
           exact eq_neg_of_add_eq_zero_right (ih n),
          show conv (poly l).coeff (ps l) (n+1) = -(((n:ℂ)+1)*(poly l).coeff (n+1)) by
           exact eq_neg_of_add_eq_zero_right h]
      ring

theorem isolate (l : List ℂ) (n : ℕ) (hn : 0 < n)
    (hv : ∀ j, 0 < j → j < n → (poly l).coeff j * ps l (n-j) = 0) :
    ps l n = -((n:ℂ)*(poly l).coeff n) := by
  have h := newton l n
  unfold conv at h
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)
    (fun j hj hj0 => hv j (Nat.pos_of_ne_zero hj0) (mem_range.mp hj)),
    Nat.sub_zero, const_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

def family (N : ℕ) : ℂ[X] := 1 - X^(N-1) - X^N - X^(N+1) + X^(2*N)

theorem family_coeff (N j : ℕ) (hN : 5 ≤ N) (hj : 0 < j) (hu : j ≤ 2*N-3) :
    (family N).coeff j = if j=N-1 ∨ j=N ∨ j=N+1 then -1 else 0 := by
  unfold family
  simp only [coeff_add, coeff_sub,coeff_one,coeff_X_pow]
  split_ifs <;> first | omega | ring

theorem family_trace (N : ℕ) (hN : 5 ≤ N) (l : List ℂ) (hl : poly l = family N)
    (n : ℕ) (hn : 0 < n) (hu : n ≤ 2*N-3) :
    ps l n = if n=N-1 ∨ n=N ∨ n=N+1 then (n:ℂ) else 0 := by
  have small (k : ℕ) (hk : 0 < k) (hm : k < N-1) : (poly l).coeff k = 0 := by
    rw [hl, family_coeff N k hN hk (by omega), ite_eq_right (by omega)]
  have hs (k : ℕ) (hk : 0 < k) (hm : k < N-1) : ps l k = 0 := by
    rw [isolate l k hk, small k hk hm, mul_zero, neg_zero]
    intro j hj hjk
    rw [small j hj (by omega),zero_mul]
  rw [isolate l n hn, hl, family_coeff N n hN hn hu]
  · split <;> ring
  · intro j hj hjn
    by_cases h : j < N-1
    · rw [small j hj h,zero_mul]
    · rw [hs (n-j) (by omega) (by omega),mul_zero]

theorem trace_zero (l : List ℂ) : ps l 0 = (l.length:ℂ) := by
  induction l <;> simp_all [ps, add_comm]

end
end NewtonTrace
