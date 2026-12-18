import RootBox
open Real Set Filter Topology
noncomputable section
namespace Sector

def count (n c : ℕ) := if c = 0 then (n-1)/6 else (n+2)/6
def ell (n c : ℕ) := 2*count n c + if c=0 then 1 else 0
def sig (c : ℕ) := (-1:ℝ)^c
def grid (n j : ℕ) := (j:ℝ)*π/n
def g (n c : ℕ) (θ : ℝ) := sig c * cos (n*θ) - (1/2+cos θ)

theorem signs (j : ℕ) : sig j = 1 ∨ sig j = -1 := by
  rcases Nat.even_or_odd j with e|e
  · exact Or.inl e.neg_one_pow
  · exact Or.inr e.neg_one_pow

theorem flip (j : ℕ) : sig (j+1) = -sig j := by simp [sig,pow_succ]

theorem right_pos {f : ℝ → ℝ} {a b d : ℝ} (h : a < b) (ha : 0 ≤ f a)
    (hd : HasDerivAt f d a) (hp : 0 < d) : ∃ t ∈ Ioo a b, 0 < f t := by
  obtain ⟨x,hx,hb,hs⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin).and
    (((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt_const (sub_pos.mpr h)).and
      (hd.tendsto_slope_zero_right.eventually_const_lt hp))).exists
  change 0 < x at hx
  rw [smul_eq_mul] at hs
  have p := pos_of_mul_pos_right hs (inv_nonneg.mpr hx.le)
  exact ⟨a+x,⟨by linarith,by linarith⟩,by linarith⟩

theorem arc {n c j : ℕ} (hn : 2 ≤ n) (hc : c ≤ 1) (hj : ell n c ≤ j) (hjn : j < n) :
    ∃ θ ∈ Ioc (grid n j) (grid n (j+1)), θ ∈ Ioo (0:ℝ) π ∧ g n c θ = 0 := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have eg (i : ℕ) : (n:ℝ)*grid n i = i*π := mul_div_cancel₀ _ np.ne'
  have gl : 0 ≤ grid n j := by unfold grid;positivity
  have gr : grid n (j+1) ≤ π := by
    unfold grid
    rw [div_le_iff₀ np,mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) pi_pos.le
  have gg : grid n j < grid n (j+1) := by
    unfold grid
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_cast;omega) pi_pos) np
  have gg' := gg.trans_le gr
  have val (i : ℕ) : g n c (grid n i) = sig c * sig i - (1/2+cos (grid n i)) := by
    unfold g
    rw [eg,cos_nat_mul_pi]
    rfl
  have upper (i : ℕ) (e : 3*i ≥ n) (hi : grid n i ≤ π) :
      cos (grid n i) ≤ 1/2 := by
    have le : π/3 ≤ grid n i := by
      unfold grid
      rw [le_div_iff₀ np]
      have h : (n:ℝ) ≤ 3*i := by exact_mod_cast e
      linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
    rw [← cos_pi_div_three]
    exact strictAntiOn_cos.antitoneOn ⟨by positivity,by linarith [pi_pos]⟩
      ⟨by unfold grid;positivity,hi⟩ le
  have eq : sig c*sig j=1 ∨ sig c*sig j= -1 := by
    rcases signs c with h|h <;> rcases signs j with e|e <;> simp [h,e]
  have cont : Continuous (g n c) := by unfold g;fun_prop
  suffices hh : ∃ θ ∈ Ioc (grid n j) (grid n (j+1)), g n c θ = 0 by
    obtain ⟨θ,h,q⟩ := hh
    refine ⟨θ,h,⟨gl.trans_lt h.1,lt_of_le_of_ne (h.2.trans gr) ?_⟩,q⟩
    intro hθ
    rw [hθ] at q
    unfold g at q
    rw [cos_nat_mul_pi,cos_pi] at q
    change sig c*sig n-(1/2+(-1))=0 at q
    rcases signs c with a|a <;> rcases signs n with b|b <;> rw [a,b] at q <;> norm_num at q
  rcases eq with e|e
  · have step : ell n c < j := by
      by_contra! h
      rw [le_antisymm h hj] at e
      unfold ell at e
      interval_cases c <;> norm_num [sig,pow_add,pow_mul] at e
    have u := upper j (by unfold ell count at step;split at step <;> omega) gg'.le
    have l : 0 ≤ g n c (grid n j) := by rw [val,e];linarith
    have r : g n c (grid n (j+1)) < 0 := by
      rw [val,flip,mul_neg,e]
      linarith [neg_one_le_cos (grid n (j+1))]
    have t : 0 < grid n j := by
      have jp : 0<j := by omega
      unfold grid;positivity
    have d : HasDerivAt (g n c) (sin (grid n j)) (grid n j) := by
      have f := ((((hasDerivAt_id' (grid n j)).const_mul (n:ℝ)).cos).const_mul (sig c)).sub
        ((hasDerivAt_cos (grid n j)).const_add (1/2))
      rw [eg,sin_nat_mul_pi] at f
      simp only [neg_zero,zero_mul,mul_zero,zero_sub,neg_neg] at f
      exact f
    obtain ⟨x,xh,xp⟩ := right_pos gg l d (sin_pos_of_pos_of_lt_pi t gg')
    obtain ⟨a,b,c'⟩ := intermediate_value_Ioo' xh.2.le cont.continuousOn
      (show (0:ℝ) ∈ Ioo (g n c (grid n (j+1))) (g n c x) from ⟨r,xp⟩)
    exact ⟨a,⟨xh.1.trans b.1,b.2.le⟩,c'⟩
  · have l : g n c (grid n j) < 0 := by
      rw [val,e];linarith [neg_one_le_cos (grid n j)]
    have r : 0 ≤ g n c (grid n (j+1)) := by
      rw [val,flip,mul_neg,e]
      linarith [upper (j+1) (by unfold ell count at hj;split at hj <;> omega) gr]
    obtain ⟨a,b,c'⟩ := intermediate_value_Icc gg.le cont.continuousOn
      (show (0:ℝ) ∈ Icc (g n c (grid n j)) (g n c (grid n (j+1))) from ⟨l.le,r⟩)
    exact ⟨a,⟨lt_of_le_of_ne b.1 (by intro h;rw [← h] at c';linarith),b.2⟩,c'⟩
end Sector
end
