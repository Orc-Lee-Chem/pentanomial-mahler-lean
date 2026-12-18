import AnalyticTail
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.IntervalCases

namespace TraceRoots
open Real Set
noncomputable section

def ev : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => c + x * ev cs x

def peel : List ℝ → ℝ → List ℝ
  | [], _ => []
  | _::cs, r => ev cs r :: peel cs r

theorem div_step (cs : List ℝ) (r x : ℝ) :
    ev cs x = ev cs r + (x-r)*ev (peel cs r) x := by
  induction cs with
  | nil => simp [ev, peel]
  | cons c cs ih =>
    rw [ev, ev, peel, ev, ih]
    ring

theorem keep (cs : List ℝ) (r x : ℝ) (h : r < x)
    (hr : ev cs r = 0) (hx : ev cs x = 0) : ev (peel cs r) x = 0 := by
  rw [div_step cs r x, hr, zero_add] at hx
  exact (mul_eq_zero.mp hx).resolve_left (sub_pos.mpr h).ne'

def reduced (cs : List ℝ) (a b c d e : ℝ) :=
  peel (peel (peel (peel (peel cs a) b) c) d) e

theorem five (cs : List ℝ) (a b c d e : ℝ) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (ha : ev cs a = 0) (hb : ev cs b = 0)
    (hc : ev cs c = 0) (hd : ev cs d = 0) (he : ev cs e = 0) (x : ℝ) :
    ev cs x = (x-a)*(x-b)*(x-c)*(x-d)*(x-e)*ev (reduced cs a b c d e) x := by
  have B := keep cs a b hab ha hb
  have C := keep cs a c (by linarith) ha hc
  have D := keep cs a d (by linarith) ha hd
  have E := keep cs a e (by linarith) ha he
  have C' := keep _ b c hbc B C
  have D' := keep _ b d (by linarith) B D
  have E' := keep _ b e (by linarith) B E
  have D'' := keep _ c d hcd C' D'
  have E'' := keep _ c e (by linarith) C' E'
  have E₃ := keep _ d e hde D'' E''
  unfold reduced
  rw [div_step cs a x, ha, div_step _ b x, B, div_step _ c x, C',
    div_step _ d x, D'', div_step _ e x, E₃]
  ring

theorem continuous_ev (cs : List ℝ) : Continuous (ev cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

def q7 : List ℝ := [-1,-8,0,14,0,-7,0,1]
def qL : List ℝ := [3,4,-5,-5,1,1]

theorem seven_equation (x : ℝ) :
    ev q7 x = x^7-7*x^5+14*x^3-8*x-1 := by simp [q7,ev]; ring

theorem lehmer_equation (x : ℝ) :
    ev qL x = x^5+x^4-5*x^3-5*x^2+4*x+3 := by simp [qL,ev]; ring

def betaSq (a b c d e : ℝ) :=
  (a+b+c+d+e)^2/4 + (a^2+b^2+c^2+d^2+e^2)/2 - 7

set_option maxHeartbeats 1500000 in
theorem quotient_seven (a b c d e x : ℝ) :
    ev (reduced q7 a b c d e) x =
    (x+(a+b+c+d+e)/2)^2 + betaSq a b c d e := by
  simp [q7,reduced,peel,ev,betaSq]
  ring

theorem quotient_lehmer (a b c d e x : ℝ) :
    ev (reduced qL a b c d e) x = 1 := by simp [qL,reduced,peel,ev]

theorem root_Ioo (cs : List ℝ) (l u : ℝ) (h : l ≤ u)
    (hs : ev cs l * ev cs u < 0) : ∃ x ∈ Ioo l u, ev cs x = 0 := by
  rcases mul_neg_iff.mp hs with ⟨hl,hu⟩|⟨hl,hu⟩
  · exact intermediate_value_Ioo' h (continuous_ev cs).continuousOn ⟨hu,hl⟩
  · exact intermediate_value_Ioo h (continuous_ev cs).continuousOn ⟨hl,hu⟩

set_option maxHeartbeats 2000000 in
theorem trace_seven :
    ∃ a b c d e : ℝ, a < b ∧ b < c ∧ c < d ∧ d < 0 ∧ 20192/10000 < e ∧
    1/100 < betaSq a b c d e ∧
    ∀ x : ℝ, ev q7 x = (x-a)*(x-b)*(x-c)*(x-d)*(x-e)*
      ((x+(a+b+c+d+e)/2)^2 + betaSq a b c d e) := by
  obtain ⟨a,⟨_,au⟩,ha⟩ := root_Ioo q7 (-19771/10000) (-19770/10000)
    (by norm_num) (by norm_num [q7,ev])
  obtain ⟨b,⟨bl,bu⟩,hb⟩ := root_Ioo q7 (-15161/10000) (-15160/10000)
    (by norm_num) (by norm_num [q7,ev])
  obtain ⟨c,⟨cl,cu⟩,hc⟩ := root_Ioo q7 (-8482/10000) (-8481/10000)
    (by norm_num) (by norm_num [q7,ev])
  obtain ⟨d,⟨dl,du⟩,hd⟩ := root_Ioo q7 (-1287/10000) (-1286/10000)
    (by norm_num) (by norm_num [q7,ev])
  obtain ⟨e,⟨el,eu⟩,he⟩ := root_Ioo q7 (20192/10000) (20193/10000)
    (by norm_num) (by norm_num [q7,ev])
  refine ⟨a,b,c,d,e,by linarith,by linarith,by linarith,by linarith,el,?_,?_⟩
  · unfold betaSq
    linarith only [au,bu,cu,du,el,eu,sq_nonneg (a+19770/10000),sq_nonneg (b+15160/10000),
      sq_nonneg (c+8481/10000),sq_nonneg (d+1286/10000),sq_nonneg (e-20192/10000),
      sq_nonneg (a+b+c+d+e+3063/1250)]
  · intro x
    rw [five q7 a b c d e (by linarith) (by linarith) (by linarith) (by linarith)
      ha hb hc hd he, quotient_seven]

theorem trace_lehmer :
    ∃ a b c d e : ℝ, -2 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 1 ∧
    2 < e ∧ e < 59/50+50/59 ∧
    ∀ x : ℝ, ev qL x = (x-a)*(x-b)*(x-c)*(x-d)*(x-e) := by
  obtain ⟨a,⟨al,au⟩,ha⟩ := root_Ioo qL (-2) (-3/2) (by norm_num) (by norm_num [qL,ev])
  obtain ⟨b,⟨bl,bu⟩,hb⟩ := root_Ioo qL (-3/2) (-1) (by norm_num) (by norm_num [qL,ev])
  obtain ⟨c,⟨cl,cu⟩,hc⟩ := root_Ioo qL (-1) 0 (by norm_num) (by norm_num [qL,ev])
  obtain ⟨d,⟨dl,du⟩,hd⟩ := root_Ioo qL 0 1 (by norm_num) (by norm_num [qL,ev])
  obtain ⟨e,⟨el,eu⟩,he⟩ := root_Ioo qL 2 (59/50+50/59) (by norm_num) (by norm_num [qL,ev])
  refine ⟨a,b,c,d,e,al,by linarith,by linarith,by linarith,du,el,eu,?_⟩
  intro x
  rw [five qL a b c d e (by linarith) (by linarith) (by linarith) (by linarith)
    ha hb hc hd he, quotient_lehmer, mul_one]

theorem exp_sixth : 59/50 < exp (1/6) := by
  have H : (59/50:ℝ)^6 < exp (1/6)^6 := by
    rw [← exp_nat_mul]
    norm_num
    linarith only [exp_one_gt_d9]
  exact lt_of_not_ge (fun h => H.not_ge (pow_le_pow_left₀ (exp_pos _).le h _))

theorem below_six (n : ℕ) (hn : 2 ≤ n) (hu : n < 6) :
    ∃ x ∈ Ioo (59/50:ℝ) 2, x^(2*n)-x^(n+1)-x^n-x^(n-1)+1 = 0 := by
  apply intermediate_value_Ioo (show (59/50:ℝ) ≤ 2 by norm_num)
    (f := fun x : ℝ => x^(2*n)-x^(n+1)-x^n-x^(n-1)+1) (by fun_prop)
  constructor <;> interval_cases n <;> norm_num

end
end TraceRoots
