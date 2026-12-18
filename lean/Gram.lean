import RootEnergy
open NewtonTrace Polynomial Matrix RootEnergy
open scoped ComplexConjugate
noncomputable section
namespace Band

def h (n : ℕ) (z : ℂ) (i : Fin (n-2)) := z^i.val*(1-z^n)
def val (n d : ℕ) : ℂ := if d=0 then (2:ℂ)*n else if d=1 then -2*n else 0
def mat (n : ℕ) : Matrix (Fin (n-2)) (Fin (n-2)) ℂ :=
  Matrix.of fun i j => val n (i.val-j.val+(j.val-i.val))

theorem inv_roots (n : ℕ) (hn : 2 ≤ n) :
    (family n).roots.map (fun z => z⁻¹) = (family n).roots := by
  have hi := Actual.invert_list (family n).roots.toList (by simpa using Actual.nonzero n hn)
  rw [(Actual.actual n hn).2,Multiset.coe_toList] at hi
  exact hi.symm

def p (s : Multiset ℂ) (k : ℕ) := (s.map (fun z => z^k)).sum

theorem to_ps (s : Multiset ℂ) (k : ℕ) : p s k = ps s.toList k := by
  have a (l : List ℂ) : p (l : Multiset ℂ) k = ps l k := by
    induction l with
    | nil => simp [p,ps]
    | cons z l ih =>
      change p (z ::ₘ (l : Multiset ℂ)) k = _
      simp [p,ps] at ih ⊢
      exact ih
  simpa using a s.toList

theorem moment (n d : ℕ) (hn : 5 ≤ n) (hd : d ≤ n-3) :
    2*p (family n).roots d - p (family n).roots (n+d) - p (family n).roots (n-d) = val n d := by
  obtain ⟨hl,he⟩ := Actual.actual n (by omega)
  simp only [to_ps]
  by_cases h0 : d = 0
  · subst d
    rw [NewtonTrace.trace_zero,hl,Nat.add_zero,Nat.sub_zero,family_trace n hn _ he _ (by omega) (by omega)]
    simp [val]
    ring
  have hz := family_trace n hn _ he d (by omega) (by omega)
  rw [hz,ite_eq_right (by omega),
    family_trace n hn _ he (n+d) (by omega) (by omega),
    family_trace n hn _ he (n-d) (by omega) (by omega)]
  by_cases h1 : d = 1
  · subst d
    rw [ite_eq_left (by omega),ite_eq_left (by omega),Nat.cast_sub (show 1 ≤ n by omega)]
    simp [val]
    ring
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [val,h0,h1]

theorem formula (z : ℂ) (hz : z ≠ 0) (n i j : ℕ) (hi : j ≤ i) (hd : i-j ≤ n) :
    z^i*(1-z^n)*(z⁻¹^j*(1-z⁻¹^n)) =
      2*z^(i-j) - z^(n+(i-j)) - (z⁻¹)^(n-(i-j)) := by
  have he : z^i = z^(i-j)*z^j := by rw [← pow_add,Nat.sub_add_cancel hi]
  have he' : (z⁻¹)^(n-(i-j)) = z^(i-j)/z^n := by
    rw [inv_pow,pow_sub₀ _ hz hd,← div_eq_mul_inv,inv_div]
  rw [he,he',pow_add,inv_pow,inv_pow]
  field_simp
  ring

theorem gram_apply {ι : Type} (n : ℕ) (v : ℂ → ι → ℂ) (i j : ι) :
    gram n v i j = ((family n).roots.map (fun z => v z i * star (v (flip z) j))).sum := by
  unfold gram
  generalize (family n).roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih,term,cross,vecMulVec] at *

theorem tri (n : ℕ) (hn : 5 ≤ n) (i j : Fin (n-2)) (hi : j.val ≤ i.val) :
    gram n (h n) i j = val n (i.val-j.val) := by
  let d := i.val-j.val
  rw [gram_apply,← moment n _ hn (by omega)]
  have he (z : ℂ) : star (h n (flip z) j) = h n z⁻¹ j := by simp [h,RootEnergy.flip]
  simp_rw [he]
  have e : p (family n).roots (n-d) =
      ((family n).roots.map (fun z => (z⁻¹)^(n-d))).sum := by
    unfold p
    conv_lhs => rw [← inv_roots n (by omega),Multiset.map_map]
    rfl
  change _ = 2*p _ d - p _ (n+d) - p _ (n-d)
  rw [e]
  have g : ∀ s : Multiset ℂ, (∀ z ∈ s, z ≠ 0) →
      (s.map (fun z => h n z i * h n z⁻¹ j)).sum =
      2*p s d - p s (n+d) - (s.map (fun z => (z⁻¹)^(n-d))).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [p]
    | @cons a s ih =>
      intro ha
      specialize ih (fun z hz => ha z (by simp [hz]))
      simp only [p,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      have hh : h n a i * h n a⁻¹ j = 2*a^d-a^(n+d)-(a⁻¹)^(n-d) :=
        formula a (ha a (by simp)) n _ _ hi (by omega)
      rw [ih,hh]
      ring
  exact g _ (Actual.nonzero n (by omega))

theorem symmetry (n : ℕ) (hn : 5 ≤ n) (i j : Fin (n-2)) :
    gram n (h n) i j = gram n (h n) j i := by
  rw [gram_apply,gram_apply]
  conv_lhs => rw [← inv_roots n (by omega),Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp [Function.comp_apply,h,RootEnergy.flip,mul_comm]

theorem gram_eq (n : ℕ) (hn : 5 ≤ n) : gram n (h n) = mat n := by
  ext i j : 2
  change _ = val n (i.val-j.val+(j.val-i.val))
  rcases le_total j.val i.val with a|a
  · rw [tri n hn i j a,Nat.sub_eq_zero_of_le a,add_zero]
  · rw [symmetry n hn,tri n hn j i a,Nat.sub_eq_zero_of_le a,zero_add]
end Band
