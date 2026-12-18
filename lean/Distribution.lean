import Bounds
open Polynomial
open scoped Classical
noncomputable section
namespace Sector

theorem partition (R : Multiset ℂ) :
    (R.filter (fun z => 1 < ‖z‖)).card + (R.filter (fun z => ‖z‖ < 1)).card +
      (R.filter (fun z => ‖z‖ = 1)).card = R.card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.filter_cons,Multiset.card_cons]
    split_ifs <;> simp only [Multiset.card_add,Multiset.card_singleton,Multiset.card_zero] <;>
      first | omega | linarith | exact False.elim ((show ¬ ‖a‖ = 1 by assumption) (by linarith))

theorem total (n c : ℕ) :
    (zone n c (fun x => 1 < x)).card + (zone n c (fun x => x < 1)).card +
      (zone n c (fun x => x = 1)).card = (P n c).roots.toFinset.card := by
  have h := partition (P n c).roots.toFinset.val
  exact h

theorem distribution (n c : ℕ) (hn : 2 ≤ n) (hc : c ≤ 1) :
    (P n c).roots.Nodup ∧ (P n c).roots.card = 2*n ∧
    ((P n c).roots.filter (fun z => 1 < ‖z‖)).card = ell n c ∧
    ((P n c).roots.filter (fun z => ‖z‖ < 1)).card = ell n c ∧
    ((P n c).roots.filter (fun z => ‖z‖ = 1)).card = 2*(n-ell n c) := by
  have top := card_roots' (P n c)
  rw [(lead n c hn).1] at top
  have r := total n c
  obtain ⟨a,b⟩ := away hn hc
  have e := circles hn hc
  have d := Multiset.toFinset_card_le (P n c).roots
  have lower (B : ℝ → Prop) : (zone n c B).card ≤
      ((P n c).roots.filter (fun z => B ‖z‖)).card := by
    unfold zone
    rw [← Multiset.toFinset_filter]
    exact Multiset.toFinset_card_le _
  have x := a.trans (lower _)
  have y := b.trans (lower _)
  have z := e.trans (lower _)
  have h := partition (P n c).roots
  exact ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega),by omega,by omega,by omega,by omega⟩

theorem minus (n : ℕ) (hn : 2 ≤ n) :
    (NewtonTrace.family n).roots.Nodup ∧ (NewtonTrace.family n).roots.card = 2*n ∧
    ((NewtonTrace.family n).roots.filter (fun z => 1 < ‖z‖)).card = 2*((n-1)/6)+1 ∧
    ((NewtonTrace.family n).roots.filter (fun z => ‖z‖ < 1)).card = 2*((n-1)/6)+1 ∧
    ((NewtonTrace.family n).roots.filter (fun z => ‖z‖ = 1)).card = 2*(n-(2*((n-1)/6)+1)) := by
  rw [← original]
  exact distribution n 0 hn (by decide)

theorem plus (n : ℕ) (hn : 2 ≤ n) :
    (P n 1).roots.Nodup ∧ (P n 1).roots.card = 2*n ∧
    ((P n 1).roots.filter (fun z => 1 < ‖z‖)).card = 2*((n+2)/6) ∧
    ((P n 1).roots.filter (fun z => ‖z‖ < 1)).card = 2*((n+2)/6) ∧
    ((P n 1).roots.filter (fun z => ‖z‖ = 1)).card = 2*(n-2*((n+2)/6)) := by
  simpa only [ell,count,show (1:ℕ) ≠ 0 by decide,↓reduceIte,Nat.add_zero] using distribution n 1 hn le_rfl

end Sector
end
