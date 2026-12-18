import NewtonTrace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.ComputeDegree
open Polynomial NewtonTrace
noncomputable section
namespace Actual

theorem leading (n : ℕ) (hn : 2 ≤ n) :
    (family n).natDegree = 2*n ∧ (family n).Monic := by
  have ha : (family n).natDegree ≤ 2*n := by
    unfold family
    compute_degree; omega
  have hb : (family n).coeff (2*n) = 1 := by
    simp only [family, coeff_add, coeff_sub, coeff_one, coeff_X_pow]
    split_ifs <;> first | omega | ring
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero ha (hb ▸ one_ne_zero),
    monic_of_natDegree_le_of_coeff_eq_one _ ha hb⟩

theorem reciprocal (n : ℕ) (hn : 2 ≤ n) : (family n).reverse = family n := by
  rw [reverse,(leading n hn).1]
  simp only [family,reflect_add,reflect_sub,reflect_one,reflect_monomial,
    revAt_le (show n-1 ≤ 2*n by omega), revAt_le (show n ≤ 2*n by omega),
    revAt_le (show n+1 ≤ 2*n by omega),revAt_le (le_refl (2*n)),
    show 2*n-(n-1)=n+1 by omega,show 2*n-n=n by omega,
    show 2*n-(n+1)=n-1 by omega,Nat.sub_self,pow_zero]
  ring

theorem from_list (l : List ℂ) :
    ((Multiset.map (fun x => X - C x) (l : Multiset ℂ)).prod).reverse = poly l := by
  induction l with
  | nil => simp [poly,reverse,reflect_one]
  | cons z l ih =>
    change ((Multiset.map (fun x => X - C x) (z ::ₘ (l : Multiset ℂ))).prod).reverse = _
    rw [Multiset.map_cons,Multiset.prod_cons,reverse_mul_of_domain,ih,poly]
    rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]

theorem actual (n : ℕ) (hn : 2 ≤ n) :
    (family n).roots.toList.length = 2*n ∧ poly (family n).roots.toList = family n := by
  have hs := IsAlgClosed.splits (family n)
  have he := hs.eq_prod_roots_of_monic (leading n hn).2
  constructor
  · rw [Multiset.length_toList,← hs.natDegree_eq_card_roots,(leading n hn).1]
  · rw [← from_list, Multiset.coe_toList, ← he, reciprocal n hn]

theorem nonzero (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : z ∈ (family n).roots) : z ≠ 0 := by
  intro he
  subst z
  have h := (mem_roots (leading n hn).2.ne_zero).mp hz
  rw [IsRoot,← coeff_zero_eq_eval_zero, ← (actual n hn).2, const_one] at h
  exact one_ne_zero h

theorem invert_list (l : List ℂ) (hl : ∀ z ∈ l, z ≠ 0) :
    (poly l).roots = (l : Multiset ℂ).map (fun z => z⁻¹) := by
  induction l with
  | nil => simp [poly]
  | cons z l ih =>
    have hz := hl z (by simp)
    have hne : poly (z::l) ≠ 0 := by
      intro h
      simpa [h] using const_one (z::l)
    have he : 1 - C z * X = C (-z) * (X - C z⁻¹) := by
      rw [mul_sub,C_neg,neg_mul,neg_mul,← C_mul,mul_inv_cancel₀ hz,C_1]
      ring
    rw [poly] at hne
    rw [poly,roots_mul hne,he,roots_C_mul _ (neg_ne_zero.mpr hz),roots_X_sub_C,
      ih (fun w hw => hl w (by simp [hw]))]
    simp

theorem perm (n : ℕ) (hn : 2 ≤ n) :
    (family n).roots.map (fun z => (star z)⁻¹) = (family n).roots := by
  have hc : (family n).roots.map (starRingEnd ℂ) = (family n).roots := by
    rw [roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      (IsAlgClosed.splits (family n)).natDegree_eq_card_roots.symm]
    simp [family]
  have hi := invert_list (family n).roots.toList (by simpa using nonzero n hn)
  rw [(actual n hn).2,Multiset.coe_toList] at hi
  change (family n).roots.map ((fun z : ℂ => z⁻¹) ∘ (starRingEnd ℂ)) = _
  rw [← Multiset.map_map,hc,← hi]

theorem pairing (n : ℕ) (hn : 2 ≤ n) :
    ((family n).roots.filter (fun z => 1 < ‖z‖)).map (fun z => (star z)⁻¹) =
      (family n).roots.filter (fun z => ‖z‖ < 1) := by
  conv_rhs => rw [← perm n hn, Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro z hz
  simp only [Function.comp_apply,norm_inv,norm_star]
  exact (inv_lt_one₀ (norm_pos_iff.mpr (nonzero n hn z hz))).symm
end Actual
