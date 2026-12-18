import DiskBridge
import PhaseOrder
open Polynomial Filter Finset
open scoped Classical Topology
noncomputable section
namespace Sector.Cert

def value (n c : ℕ) : ℝ := (P n c).logMahlerMeasure
def phase (n c : ℕ) : ℕ := (n+3*c)%6
def sign (n c : ℕ) : ℝ := if phase n c ∈ ({1,2,3} : Finset ℕ) then 1 else -1

def separated (n c k b : ℕ) : Prop :=
  ∃ (s u : Finset ℂ) (R r : ℝ) (lo hi a d : ℂ → ℝ),
    Witness n c s R lo hi ∧ Witness k b u r a d ∧
    ∏ z ∈ s, hi z < ∏ z ∈ u, a z

theorem separated.lt {n c k b : ℕ} (h : separated n c k b)
    (hn : 2 ≤ n) (hc : c ≤ 1) (hk : 2 ≤ k) (hb : b ≤ 1) :
    value n c < value k b := by
  obtain ⟨_,_,_,_,_,_,_,_,t,v,gap⟩ := h
  exact compare hn hc hk hb t v gap

/-- Finite data and the scaled analytic estimates are explicit obligations. -/
theorem alternating (n c : ℕ) (hn : 2 ≤ n) (hc : c ≤ 1)
    (small : n < 100 → if phase n c ∈ ({1,2,3} : Finset ℕ)
      then separated (n+3) (1-c) n c else separated n c (n+3) (1-c))
    (large : 100 ≤ n → ∃ C D x L : ℝ, PhaseOrder.Ratio n 3 x ∧
      ((0.03 ≤ C ∧ -0.001 ≤ D) ∨ (0.4 ≤ C ∧ -0.57 ≤ D)) ∧
      C*(n:ℝ)^2 + D*n - 5.4 ≤ ((n:ℝ)^3 * Real.sqrt n)*(sign n c*(value n c-L)) ∧
      ((n:ℝ)^3 * Real.sqrt n)*(sign n c*(value (n+3) (1-c)-L)) ≤
        C*(n:ℝ)^2*x^3 + D*n*x^5 + 5.4) :
    phase (n+3) (1-c) = phase n c ∧
    sign n c * value (n+3) (1-c) < sign n c * value n c := by
  refine ⟨by unfold phase;omega,?_⟩
  by_cases h : n < 100
  · specialize small h
    unfold sign
    split at small
    · rename_i e
      simp only [e,↓reduceIte,one_mul]
      exact small.lt (by omega) (by omega) hn hc
    · rename_i e
      simp only [e,↓reduceIte,neg_one_mul,neg_lt_neg_iff]
      exact small.lt hn hc (by omega) (by omega)
  obtain ⟨C,D,x,L,r,cf,lo,hi⟩ := large (by omega)
  have nn : (100:ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
  have lt := PhaseOrder.step r C D _ _ 5.4 cf (Or.inr (Or.inr ⟨rfl,nn,by norm_num⟩)) lo hi
  have cmp := lt_of_mul_lt_mul_left lt (by positivity)
  linarith only [cmp]

/-- Comparison of the two critical phases at the inclusive endpoint. -/
theorem endpoint (i c j d : ℕ) (n H L U V X Y D E : ℝ) (hn : 210 ≤ n) (hH : 0 < H)
    (lead : U ≤ V) (x0 : 0 ≤ X) (x1 : X ≤ 1) (y : 0.79 ≤ Y)
    (d3 : D ≤ -0.010) (d1 : 0.049 ≤ E)
    (upper : H*(value i c-L) ≤ U*n^2+(D*n+5.5)*X)
    (lower : V*n^2+(E*n-5.5)*Y ≤ H*(value j d-L)) :
    value i c < value j d := by
  have h := PhaseOrder.critical_order n _ _ U V X Y D E hn lead x0 x1 y d3 d1 upper lower
  linarith only [lt_of_mul_lt_mul_left h hH.le]

/-- A negative scaled limiting gap forces an eventual inversion. -/
theorem reversal (i c j d : ℕ → ℕ) (scale : ℕ → ℝ) (u v : ℝ)
    (h : u < v) (pos : ∀ᶠ n in atTop, 0 < scale n)
    (limit : Tendsto (fun n => scale n*(value (j n) (d n) - value (i n) (c n)))
      atTop (𝓝 (u-v))) :
    ∀ᶠ n in atTop, value (j n) (d n) < value (i n) (c n) := by
  filter_upwards [pos,limit.eventually (gt_mem_nhds (sub_neg.mpr h))] with n hn lt
  change scale n * (value (j n) (d n) - value (i n) (c n)) < 0 at lt
  exact sub_neg.mp (neg_of_mul_neg_right lt hn.le)

/-- The six checked anchor values exclude the entire unbounded part of a ranking. -/
theorem excludeTail (c : ℕ) (cut L : ℝ) (low : cut < L)
    (anchors : ∀ n : ℕ, 315 ≤ n → n ≤ 320 → cut < value n c)
    (step : ∀ n : ℕ, 315 ≤ n → value n c < value (n+6) c ∨ L ≤ value (n+6) c)
    (n : ℕ) (hn : 315 ≤ n) : cut < value n c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 320
    · exact anchors n hn small
    have e : n-6+6=n := by omega
    have w := step (n-6) (by omega)
    rw [e] at w
    exact w.elim ((ih (n-6) (by omega) (by omega)).trans) low.trans_le

end Sector.Cert
end
