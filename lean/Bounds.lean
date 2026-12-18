import SectorPolar
open Real Set Filter Topology
noncomputable section
namespace Sector

open Finset
open scoped Classical
def zone (n c : ℕ) (B : ℝ → Prop) : Finset ℂ :=
  (P n c).roots.toFinset.filter (fun z => B ‖z‖)

theorem bound {n c m : ℕ} (hn : 2 ≤ n) (B : ℝ → Prop)
    (t θ : Fin m → ℝ) (hi : Function.Injective θ)
    (h : ∀ i, θ i ∈ Ioo (0:ℝ) π ∧ trace n c (t i) (θ i) ∧ B (exp (t i)))
    (e : ℕ) (he : e = 0 ∨ e = 1 ∧ ∃ x, trace n c x 0 ∧ B (exp x)) :
    2*m+e ≤ (zone n c B).card := by
  let a := fun i => point (t i) (θ i)
  let b := fun i => point (t i) (-θ i)
  have pa (i) : θ i ∈ Ioo (-π) π := ⟨by linarith [(h i).1.1,pi_pos],(h i).1.2⟩
  have pb (i) : -θ i ∈ Ioo (-π) π := ⟨by linarith [(h i).1.2],by linarith [(h i).1.1,pi_pos]⟩
  have ia : Function.Injective a := fun i j r => hi (inject (pa i) (pa j) r)
  have ib : Function.Injective b := fun i j r => hi (neg_injective (inject (pb i) (pb j) r))
  let U := Finset.univ.image a ∪ Finset.univ.image b
  have hu : U.card = 2*m := by
    have d : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j,_,r⟩ := Finset.mem_image.mp h2
      linarith only [inject (pb j) (pa i) r,(h i).1.1,(h j).1.1]
    unfold U
    rw [card_union_of_disjoint d,card_image_of_injective _ ia,card_image_of_injective _ ib]
    simp [two_mul]
  have inc {x y : ℝ} (f : trace n c x y) (g' : B (exp x)) : point x y ∈ zone n c B :=
    mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (f.root hn),by rwa [radius]⟩
  have sub : U ⊆ zone n c B := by
    intro z hz
    rcases mem_union.mp hz with p|p
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp p
      exact inc (h i).2.1 (h i).2.2
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp p
      exact inc (h i).2.1.mirror (h i).2.2
  rcases he with rfl|⟨rfl,x,hx,y⟩
  · rw [← hu,Nat.add_zero];exact card_le_card sub
  have ne : point x 0 ∉ U := by
    have po : (0:ℝ) ∈ Ioo (-π) π := ⟨neg_lt_zero.mpr pi_pos,pi_pos⟩
    intro z
    rcases mem_union.mp z with p|p
    · obtain ⟨i,_,r⟩ := Finset.mem_image.mp p
      exact (h i).1.1.ne' (inject (pa i) po r)
    · obtain ⟨i,_,r⟩ := Finset.mem_image.mp p
      linarith only [inject (pb i) po r,(h i).1.1]
  rw [← hu,← card_insert_of_notMem ne]
  exact card_le_card (insert_subset (inc hx y) sub)

theorem circles {n c : ℕ} (hn : 2 ≤ n) (hc : c ≤ 1) :
    2*(n-ell n c) ≤ (zone n c (fun x => x = 1)).card := by
  let j := fun i : Fin (n-ell n c) => ell n c + i.val
  have hh (i : Fin (n-ell n c)) := arc (j := j i) hn hc
    (by unfold j;omega) (by unfold j;omega)
  choose θ f g' e using hh
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have less (a b) (h : a < b) : θ a < θ b := by
    have le : j a+1 ≤ j b := by unfold j;omega
    have q : grid n (j a+1) ≤ grid n (j b) := by
      unfold grid
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le) pi_pos.le) np.le
    exact ((f a).2.trans q).trans_lt (f b).1
  refine bound hn (fun x => x = 1) (fun _ => 0) θ (StrictMono.injective (fun _ _ => less _ _)) ?_ 0 (Or.inl rfl)
  intro i
  refine ⟨g' i,?_,exp_zero⟩
  have u := sub_eq_zero.mp (e i : sig c * cos (n*θ i) - (1/2+cos (θ i))=0)
  simp only [trace,mul_zero,cosh_zero,one_mul,sinh_zero,zero_mul, and_true]
  rw [← u]
  rcases signs c with q|q <;> rw [q] <;> ring

def index (c i : ℕ) := 2*i+2-c
theorem away {n c : ℕ} (hn : 2 ≤ n) (hc : c ≤ 1) :
    ell n c ≤ (zone n c (fun x => 1 < x)).card ∧
    ell n c ≤ (zone n c (fun x => x < 1)).card := by
  let k := fun i : Fin (count n c) => index c i.val
  have ee (i : Fin (count n c)) : sig (k i) = sig c := by
    unfold k index sig
    have e : 2*i.val+2-c = 2*i.val+(2-c) := by omega
    rw [e,pow_add,pow_mul]
    interval_cases c <;> norm_num
  have hh (i : Fin (count n c)) := offRay (n := n) (k := k i)
    (by unfold k index;omega) (by
      have q := i.isLt
      unfold count at q
      unfold k index
      split at q <;> omega) (ee i)
  choose t θ p ang a b g' using hh
  have inj : Function.Injective θ := by
    apply StrictMono.injective
    intro i j h
    have u : (k i:ℝ)+1 ≤ k j := by exact_mod_cast (show k i+1≤k j by unfold k index;omega)
    exact lt_of_mul_lt_mul_left (((b i).trans_le (mul_le_mul_of_nonneg_right u pi_pos.le)).trans
      (a j)) (Nat.cast_nonneg n)
  unfold ell
  constructor
  · refine bound hn _ t θ inj (fun i => ⟨ang i,g' i,one_lt_exp_iff.mpr (p i)⟩) _ ?_
    split
    · rename_i h
      subst c
      obtain ⟨w,pw,q⟩ := realRay hn
      exact Or.inr ⟨rfl,w,q,one_lt_exp_iff.mpr pw⟩
    · exact Or.inl rfl
  · refine bound hn _ (fun i => -t i) θ inj
      (fun i => ⟨ang i,(g' i).inner,exp_lt_one_iff.mpr (neg_lt_zero.mpr (p i))⟩) _ ?_
    split
    · rename_i h
      subst c
      obtain ⟨w,pw,q⟩ := realRay hn
      exact Or.inr ⟨rfl,-w,q.inner,exp_lt_one_iff.mpr (neg_lt_zero.mpr pw)⟩
    · exact Or.inl rfl
end Sector
end
