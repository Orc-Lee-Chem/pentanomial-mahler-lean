import Actual
import MatrixFrame
import TraceModes
open Polynomial NewtonTrace Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace RootEnergy
variable {ι : Type}

def flip (z : ℂ) := (star z)⁻¹
def outside (n : ℕ) := (family n).roots.filter (fun z => 1 < ‖z‖)
def circle (n : ℕ) := (family n).roots.filter (fun z => ‖z‖ = 1)

theorem split_roots (n : ℕ) (hn : 2 ≤ n) :
    outside n + (outside n).map flip + circle n = (family n).roots := by
  unfold outside flip circle
  rw [Actual.pairing n hn]
  let R := (family n).roots
  suffices ∀ s : Multiset ℂ, s.filter (fun z => 1 < ‖z‖) + s.filter (fun z => ‖z‖ < 1) +
      s.filter (fun z => ‖z‖ = 1) = s from this R
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rcases lt_trichotomy ‖a‖ 1 with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le,ih]
    · simp [h,ih]
    · simp [h,h.ne',not_lt.mpr h.le,ih]

theorem flip_unit {z : ℂ} (h : ‖z‖ = 1) : flip z = z := by
  have he : z * star z = 1 := by rw [Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h];simp
  exact (inv_eq_of_mul_eq_one_left he)

def cross (x y : ι → ℂ) := vecMulVec x (star y)
def term (v : ℂ → ι → ℂ) (z : ℂ) := cross (v z) (v (flip z))
def gram (n : ℕ) (v : ℂ → ι → ℂ) := ((family n).roots.map (term v)).sum
def diff (v : ℂ → ι → ℂ) (w : ℂ → ℝ) (z : ℂ) (i : ι) :=
  ((w z:ℂ)⁻¹ * v z i - (w z:ℂ) * v (flip z) i)/2
def mean (v : ℂ → ι → ℂ) (w : ℂ → ℝ) (z : ℂ) (i : ι) :=
  ((w z:ℂ)⁻¹ * v z i + (w z:ℂ) * v (flip z) i)/2
def mass (s : Multiset ℂ) (v : ℂ → ι → ℂ) :=
  (s.map (fun z => cross (v z) (v z))).sum

theorem pair (v : ℂ → ι → ℂ) (w : ℂ → ℝ) (z : ℂ) (hw : w z ≠ 0) :
    term v z + term v (flip z) +
    (cross (diff v w z) (diff v w z) + cross (diff v w z) (diff v w z)) =
    cross (mean v w z) (mean v w z) + cross (mean v w z) (mean v w z) := by
  have hf : flip (flip z) = z := by simp [flip]
  have hw' : (w z : ℂ) ≠ 0 := by exact_mod_cast hw
  ext i j : 2
  simp [term,hf,cross,vecMulVec,diff,mean]
  field_simp
  ring

theorem psd (s : Multiset ℂ) (v : ℂ → ι → ℂ) : (mass s v).PosSemidef := by
  induction s using Multiset.induction_on with
  | empty => simp [mass,← nonneg_iff_posSemidef]
  | @cons a s ih =>
    simpa [mass,cross] using (posSemidef_vecMulVec_self_star (v a)).add ih

theorem energy (n : ℕ) (hn : 2 ≤ n) (v : ℂ → ι → ℂ) (w : ℂ → ℝ) (hw : ∀ z, w z ≠ 0) :
    let D := mass (outside n) (diff v w)
    (gram n v + (D+D)).PosSemidef := by
  have c : ((circle n).map (term v)).sum = mass (circle n) v := by
    unfold mass
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    rw [term,flip_unit (Multiset.mem_filter.mp hz).2]
  have o (s : Multiset ℂ) : (s.map (term v)).sum + ((s.map flip).map (term v)).sum +
      (mass s (diff v w)+mass s (diff v w)) = mass s (mean v w)+mass s (mean v w) := by
    induction s using Multiset.induction_on with
    | empty => simp [mass]
    | @cons z s ih =>
      have h := pair v w z (hw z)
      simp only [mass,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      linear_combination (norm := abel) h + ih
  dsimp only
  unfold gram
  rw [← split_roots n hn,Multiset.map_add,Multiset.map_add,Multiset.sum_add,
    Multiset.sum_add,c,add_right_comm, o]
  exact ((psd _ _).add (psd _ _)).add (psd _ _)

theorem traces (n d : ℕ) (hn : 5 ≤ n) (hd : d ≤ n-3) :
    let l := (family n).roots.toList
    2*(ps l d).re - (ps l (n+d)).re - (ps l (n-d)).re =
      if d=0 then (2:ℝ)*n else if d=1 then -2*n else 0 := by
  have h := Actual.actual n (by omega)
  exact trace_entry n d hn hd _ h.1 h.2
end RootEnergy
