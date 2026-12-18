import Distribution
import Disk
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Sector
namespace Cert

theorem monotoneProduct (s : Finset ℂ) (f g : ℂ → ℝ)
    (h : ∀ z ∈ s, 0 ≤ f z ∧ f z ≤ g z) :
    0 ≤ ∏ z ∈ s, f z ∧ ∏ z ∈ s, f z ≤ ∏ z ∈ s, g z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s e ih =>
    rw [prod_insert e,prod_insert e]
    obtain ⟨ha,hb⟩ := h a (mem_insert_self _ _)
    obtain ⟨hc,hd⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    exact ⟨mul_nonneg ha hc,mul_le_mul hb hd hc (ha.trans hb)⟩

theorem outerProduct (s : Multiset ℂ) :
    (s.map (fun x => max 1 ‖x‖)).prod =
      ((s.filter (fun x => 1 < ‖x‖)).map (fun x => ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases h : 1 < ‖a‖
    · simp [h,max_eq_right h.le,ih]
    · simp [h,max_eq_left (le_of_not_gt h),ih]

structure Witness (n c : ℕ) (s : Finset ℂ) (R : ℝ) (lo hi : ℂ → ℝ) : Prop where
  count : s.card = ell n c
  disjoint : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*R ≤ ‖x-y‖
  exterior : ∀ z ∈ s, 1+R ≤ ‖z‖
  test : ∀ z ∈ s, ∃ w : ℂ, ∃ r : ℝ, 0 ≤ r ∧ ‖z-w‖+r ≤ R ∧
    2*(n:ℝ)*‖(P n c).eval w‖ < r * ‖(derivative (P n c)).eval w‖
  endpoints : ∀ z ∈ s, 0 ≤ lo z ∧ lo z ≤ ‖z‖-R ∧ ‖z‖+R ≤ hi z

variable {n c : ℕ} {s : Finset ℂ} {R : ℝ} {lo hi : ℂ → ℝ}

theorem certify (hn : 2 ≤ n) (hc : c ≤ 1) (t : Witness n c s R lo hi) :
    (∀ z ∈ s, ∃! a : ℂ, a ∈ (P n c).roots ∧ ‖z-a‖ < R) ∧
    (∏ z ∈ s, lo z) ≤ (P n c).mahlerMeasure ∧
    (P n c).mahlerMeasure ≤ ∏ z ∈ s, hi z := by
  let U := (P n c).roots.filter (fun z => 1 < ‖z‖)
  have h := distribution n c hn hc
  have nd : U.Nodup := h.1.filter _
  have ext (z : ℂ) (hz : z ∈ s) (a : ℂ) (ha : a ∈ (P n c).roots) (d : ‖z-a‖ < R) :
      a ∈ U.toFinset := by
    refine Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ha,?_⟩)
    linarith only [norm_sub_norm_le z a,t.exterior z hz,d]
  have hits (z : ℂ) (hz : z ∈ s) : ∃ a : ℂ, a ∈ U.toFinset ∧ ‖z-a‖ < R := by
    obtain ⟨w,r,hr,hw,test⟩ := t.test z hz
    obtain ⟨a,ha,da⟩ := Disk.near (lead n c hn).2 w r hr (by
      rw [(lead n c hn).1,Nat.cast_mul,Nat.cast_ofNat];exact test)
    have d : ‖z-a‖ < R := by
      linarith only [norm_sub_le_norm_sub_add_norm_sub z w a,hw,da]
    exact ⟨a,ext z hz a ha d,d⟩
  choose! f hf df using hits
  have sep (x : ℂ) (hx : x ∈ s) (y : ℂ) (hy : y ∈ s) (a : ℂ)
      (dx : ‖x-a‖ < R) (dy : ‖y-a‖ < R) : x = y := by
    by_contra e
    linarith only [t.disjoint x hx y hy e,norm_sub_le_norm_sub_add_norm_sub x a y,
      norm_sub_rev a y,dx,dy]
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy e
    exact sep x hx y hy (f y) (by rw [← e];exact df x hx) (df y hy)
  have eq : s.image f = U.toFinset := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact hf x hx
    rw [card_image_iff.mpr inj,t.count,Multiset.toFinset_card_eq_card_iff_nodup.mpr nd]
    exact le_of_eq h.2.2.1
  constructor
  · intro z hz
    refine ⟨f z,⟨(Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (hf z hz))).1,df z hz⟩,?_⟩
    intro a ha
    have mem := ext z hz a ha.1 ha.2
    rw [← eq] at mem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
    rw [sep z hz y hy _ ha.2 (df y hy)]
  have mv : (P n c).mahlerMeasure = ∏ z ∈ s, ‖f z‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,(lead n c hn).2.leadingCoeff,
      norm_one,one_mul,outerProduct]
    have aux : ∏ z ∈ U.toFinset, ‖z‖ = (U.map (fun z => ‖z‖)).prod := by
      change (U.toFinset.val.map (fun z => ‖z‖)).prod = _
      rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
    rw [← eq,prod_image inj] at aux
    exact aux.symm
  rw [mv]
  constructor
  · apply (monotoneProduct s lo (fun z => ‖f z‖) ?_).2
    intro z hz
    exact ⟨(t.endpoints z hz).1,by
      linarith only [(t.endpoints z hz).2.1,norm_sub_norm_le z (f z),df z hz]⟩
  · apply (monotoneProduct s (fun z => ‖f z‖) hi ?_).2
    intro z hz
    exact ⟨norm_nonneg _,by
      linarith only [(t.endpoints z hz).2.2,norm_sub_norm_le (f z) z,norm_sub_rev (f z) z,df z hz]⟩


/-- Scaled evaluation identities are the interface to the Gaussian integer check. -/
theorem scaledTest (w : ℂ) (a b d e : ℤ) (H T r : ℝ)
    (hH : 0 < H) (hT : 0 < T) (hr : 0 ≤ r)
    (A : (a:ℝ)^2+(b:ℝ)^2 = (H*‖(P n c).eval w‖)^2)
    (B : (d:ℝ)^2+(e:ℝ)^2 = (H/T*‖(derivative (P n c)).eval w‖)^2)
    (test : (2*(n:ℝ))^2*((a:ℝ)^2+(b:ℝ)^2) < r^2*((d:ℝ)^2+(e:ℝ)^2)) :
    2*(n:ℝ)*‖(P n c).eval w‖ < (r/T)*‖(derivative (P n c)).eval w‖ := by
  rw [A,B,← mul_pow,← mul_pow] at test
  have pos : 0 ≤ r*(H/T*‖(derivative (P n c)).eval w‖) := by positivity
  have h := lt_of_pow_lt_pow_left₀ 2 pos test
  apply lt_of_mul_lt_mul_left _ hH.le
  convert h using 1 <;> ring

theorem compare {k b : ℕ} {u : Finset ℂ} {r : ℝ} {a d : ℂ → ℝ}
    (hn : 2 ≤ n) (hc : c ≤ 1) (hk : 2 ≤ k) (hb : b ≤ 1)
    (t : Witness n c s R lo hi) (v : Witness k b u r a d)
    (gap : ∏ z ∈ s, hi z < ∏ z ∈ u, a z) :
    (P n c).logMahlerMeasure < (P k b).logMahlerMeasure := by
  have one := leadingCoeff_le_mahlerMeasure (P n c)
  rw [(lead n c hn).2.leadingCoeff,norm_one] at one
  rw [logMahlerMeasure_eq_log_MahlerMeasure,logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_lt_log (by linarith only [one])
    (((certify hn hc t).2.2.trans_lt gap).trans_le (certify hk hb v).2.1)

end Cert
end Sector
end
