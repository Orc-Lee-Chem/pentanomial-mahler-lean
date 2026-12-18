import GList
import Measure
open Polynomial NewtonTrace
noncomputable section
namespace Graeffe

def horner (x : ℂ[X]) : List ℤ → ℂ[X]
  | [] => 0
  | a::l => C (a:ℂ)+x*horner x l

theorem h_add (x : ℂ[X]) (l r : List ℤ) :
    horner x (addL l r) = horner x l + horner x r := by
  induction l generalizing r with
  | nil => simp [addL,horner]
  | cons a l ih =>
    cases r with
    | nil => simp [addL,horner]
    | cons b r =>
      simp only [addL,horner,ih,Int.cast_add,C_add]
      ring

theorem h_scale (x : ℂ[X]) (a : ℤ) (l : List ℤ) :
    horner x (l.map (a*·)) = C (a:ℂ) * horner x l := by
  induction l with
  | nil => simp [horner]
  | cons b l ih =>
    simp only [List.map_cons,horner,ih,Int.cast_mul,C_mul]
    ring

theorem h_mul (x : ℂ[X]) (l r : List ℤ) :
    horner x (mulL l r) = horner x l * horner x r := by
  induction l with
  | nil => simp [mulL,horner]
  | cons a l ih =>
    simp only [mulL,h_add,h_scale,horner,ih,Int.cast_zero,C_0]
    ring

theorem h_split (x : ℂ[X]) (l : List ℤ) :
    horner x l = horner (x^2) (splitL l).1+x*horner (x^2) (splitL l).2 := by
  induction l with
  | nil => simp [splitL,horner]
  | cons a l ih =>
    rw [horner,ih,splitL]
    dsimp only
    rw [horner]
    ring

theorem h_step (x : ℂ[X]) (l : List ℤ) :
    horner (x^2) (stepL l) = horner x l * horner (-x) l := by
  have neg (y : List ℤ) : horner (x^2) (y.map (-·)) = -horner (x^2) y := by
    simpa using h_scale (x^2) (-1) y
  unfold stepL
  dsimp only
  rw [h_add,horner,neg,h_mul,h_mul,h_split x l,h_split (-x) l,neg_sq]
  simp only [Int.cast_zero,C_0]
  ring

theorem h_comp (x : ℂ[X]) (l : List ℤ) :
    (horner X l).comp x = horner x l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp only [horner,add_comp,C_comp,mul_comp,X_comp,ih]

theorem zeros (n : ℕ) (l : List ℤ) :
    horner X (List.replicate n 0 ++ l) = X^n * horner X l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,horner,ih,pow_succ]
    simp only [Int.cast_zero,C_0]
    ring

theorem h_start (n : ℕ) (hn : 2 ≤ n) : horner X (initL n) = family n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [initL,show 2+k-2=k by omega,List.append_assoc,List.cons_append,List.nil_append]
  rw [horner,zeros,horner,horner,horner,zeros,horner,horner]
  rw [family,show 2+k-1=k+1 by omega,show 2*(2+k)=k+k+4 by omega]
  simp only [Int.cast_one,Int.cast_neg,C_neg,C_1,pow_add]
  ring

end Graeffe
