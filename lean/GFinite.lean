import GProof
import GCases2
import GCases20
import GCases32
import GCases39
import Mathlib.Tactic.IntervalCases
open Polynomial NewtonTrace
namespace Graeffe

theorem five : 121/100 < (family 5).mahlerMeasure ∧ (family 5).mahlerMeasure < 122/100 :=
  ⟨lower (by decide) (by decide) c5,upper (by decide) (by decide) h5⟩

theorem twelve : 124/100 < (family 12).mahlerMeasure ∧ (family 12).mahlerMeasure < 125/100 :=
  ⟨lower (by decide) (by decide) c12,upper (by decide) (by decide) h12⟩

set_option maxHeartbeats 3200000 in
theorem finite_gap (n : ℕ) (hn : 2 ≤ n) (hu : n < 44)
    (a : n ≠ 5) (b : n ≠ 6) (c : n ≠ 12) :
    12501/10000 < (family n).mahlerMeasure := by
  interval_cases n
  · exact lower (by decide) (by decide) c2
  · exact lower (by decide) (by decide) c3
  · exact lower (by decide) (by decide) c4
  · omega
  · omega
  · exact lower (by decide) (by decide) c7
  · exact lower (by decide) (by decide) c8
  · exact lower (by decide) (by decide) c9
  · exact lower (by decide) (by decide) c10
  · exact lower (by decide) (by decide) c11
  · omega
  · exact lower (by decide) (by decide) c13
  · exact lower (by decide) (by decide) c14
  · exact lower (by decide) (by decide) c15
  · exact lower (by decide) (by decide) c16
  · exact lower (by decide) (by decide) c17
  · exact lower (by decide) (by decide) c18
  · exact lower (by decide) (by decide) c19
  · exact lower (by decide) (by decide) c20
  · exact lower (by decide) (by decide) c21
  · exact lower (by decide) (by decide) c22
  · exact lower (by decide) (by decide) c23
  · exact lower (by decide) (by decide) c24
  · exact lower (by decide) (by decide) c25
  · exact lower (by decide) (by decide) c26
  · exact lower (by decide) (by decide) c27
  · exact lower (by decide) (by decide) c28
  · exact lower (by decide) (by decide) c29
  · exact lower (by decide) (by decide) c30
  · exact lower (by decide) (by decide) c31
  · exact lower (by decide) (by decide) c32
  · exact lower (by decide) (by decide) c33
  · exact lower (by decide) (by decide) c34
  · exact lower (by decide) (by decide) c35
  · exact lower (by decide) (by decide) c36
  · exact lower (by decide) (by decide) c37
  · exact lower (by decide) (by decide) c38
  · exact lower (by decide) (by decide) c39
  · exact lower (by decide) (by decide) c40
  · exact lower (by decide) (by decide) c41
  · exact lower (by decide) (by decide) c42
  · exact lower (by decide) (by decide) c43

end Graeffe
