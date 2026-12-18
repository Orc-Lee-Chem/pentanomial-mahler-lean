import FiniteBasis
import Mathlib.Tactic.IntervalCases
namespace Spectral
set_option maxHeartbeats 1500000

theorem bound_7 : (1:ℝ)/6 < ∑ i ∈ Finset.range 2, spectralTerm 7 ((i:ℝ)+1) := by
  have h1 := term_rational 7 1 (8370/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 7 2 (4020/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2]

theorem bound_8 : (1:ℝ)/6 < ∑ i ∈ Finset.range 2, spectralTerm 8 ((i:ℝ)+1) := by
  have h1 := term_rational 8 1 (8679/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 8 2 (5786/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2]

theorem bound_9 : (1:ℝ)/6 < ∑ i ∈ Finset.range 2, spectralTerm 9 ((i:ℝ)+1) := by
  have h1 := term_witness 9 1 (4/5) _ (by norm_num) sinh_four_fifths (by norm_num)
  have h2 := term_witness 9 2 (5/8) _ (by norm_num) sinh_five_eighths (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2]

theorem bound_10 : (1:ℝ)/6 < ∑ i ∈ Finset.range 3, spectralTerm 10 ((i:ℝ)+1) := by
  have h1 := term_rational 10 1 (9057/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 10 2 (7395/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 10 3 (3019/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3]

theorem bound_11 : (1:ℝ)/6 < ∑ i ∈ Finset.range 3, spectralTerm 11 ((i:ℝ)+1) := by
  have h1 := term_rational 11 1 (9180/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 11 2 (7842/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 11 3 (4851/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3]

theorem bound_12 : (1:ℝ)/6 < ∑ i ∈ Finset.range 3, spectralTerm 12 ((i:ℝ)+1) := by
  have h1 := term_rational 12 1 (9276/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 12 2 (8172/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 12 3 (5889/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3]

theorem bound_13 : (1:ℝ)/6 < ∑ i ∈ Finset.range 4, spectralTerm 13 ((i:ℝ)+1) := by
  have h1 := term_rational 13 1 (9354/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 13 2 (8425/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 13 3 (6593/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 13 4 (2225/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4]

theorem bound_14 : (1:ℝ)/6 < ∑ i ∈ Finset.range 4, spectralTerm 14 ((i:ℝ)+1) := by
  have h1 := term_rational 14 1 (9417/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 14 2 (8624/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 14 3 (7109/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 14 4 (4143/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4]

theorem bound_15 : (1:ℝ)/6 < ∑ i ∈ Finset.range 4, spectralTerm 15 ((i:ℝ)+1) := by
  have h1 := term_rational 15 1 (9470/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 15 2 (8784/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 15 3 (7504/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 15 4 (5207/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4]

theorem bound_16 : (1:ℝ)/6 < ∑ i ∈ Finset.range 5, spectralTerm 16 ((i:ℝ)+1) := by
  have h1 := term_rational 16 1 (9515/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 16 2 (8915/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 16 3 (7816/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 16 4 (5943/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 16 5 (1485/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5]

theorem bound_17 : (1:ℝ)/6 < ∑ i ∈ Finset.range 5, spectralTerm 17 ((i:ℝ)+1) := by
  have h1 := term_rational 17 1 (9553/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 17 2 (9024/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 17 3 (8067/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 17 4 (6495/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 17 5 (3571/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5]

theorem bound_18 : (1:ℝ)/6 < ∑ i ∈ Finset.range 5, spectralTerm 18 ((i:ℝ)+1) := by
  have h1 := term_rational 18 1 (9585/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 18 2 (9116/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 18 3 (8275/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 18 4 (6927/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 18 5 (4653/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5]

theorem bound_19 : (1:ℝ)/6 < ∑ i ∈ Finset.range 6, spectralTerm 19 ((i:ℝ)+1) := by
  have h1 := term_rational 19 1 (9614/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 19 2 (9194/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 19 3 (8447/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 19 4 (7275/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 19 5 (5406/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 19 6 (513/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6]

theorem bound_20 : (1:ℝ)/6 < ∑ i ∈ Finset.range 6, spectralTerm 20 ((i:ℝ)+1) := by
  have h1 := term_rational 20 1 (9639/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 20 2 (9261/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 20 3 (8594/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 20 4 (7561/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 20 5 (5978/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 20 6 (3087/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6]

theorem bound_21 : (1:ℝ)/6 < ∑ i ∈ Finset.range 6, spectralTerm 21 ((i:ℝ)+1) := by
  have h1 := term_rational 21 1 (9661/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 21 2 (9319/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 21 3 (8718/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 21 4 (7801/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 21 5 (6431/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 21 6 (4188/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6]

theorem bound_22 : (1:ℝ)/6 < ∑ i ∈ Finset.range 7, spectralTerm 22 ((i:ℝ)+1) := by
  have h1 := term_rational 22 1 (9681/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 22 2 (9369/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 22 3 (8826/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 22 4 (8004/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 22 5 (6802/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 22 6 (4951/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := term_nonneg (m := 22) (r := 7) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6, h7]

theorem bound_23 : (1:ℝ)/6 < ∑ i ∈ Finset.range 7, spectralTerm 23 ((i:ℝ)+1) := by
  have h1 := term_rational 23 1 (9698/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 23 2 (9414/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 23 3 (8920/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 23 4 (8178/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 23 5 (7111/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 23 6 (5534/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := term_rational 23 7 (2658/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6, h7]

theorem bound_24 : (1:ℝ)/6 < ∑ i ∈ Finset.range 7, spectralTerm 24 ((i:ℝ)+1) := by
  have h1 := term_rational 24 1 (9714/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 24 2 (9453/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 24 3 (9002/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 24 4 (8328/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 24 5 (7372/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 24 6 (6001/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := term_rational 24 7 (3786/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6, h7]

theorem bound_25 : (1:ℝ)/6 < ∑ i ∈ Finset.range 8, spectralTerm 25 ((i:ℝ)+1) := by
  have h1 := term_rational 25 1 (9729/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 25 2 (9488/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 25 3 (9074/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 25 4 (8459/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 25 5 (7597/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 25 6 (6386/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := term_rational 25 7 (4558/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := term_nonneg (m := 25) (r := 8) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

theorem bound_26 : (1:ℝ)/6 < ∑ i ∈ Finset.range 8, spectralTerm 26 ((i:ℝ)+1) := by
  have h1 := term_rational 26 1 (9742/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 26 2 (9520/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 26 3 (9138/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 26 4 (8575/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 26 5 (7791/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 26 6 (6710/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := term_rational 26 7 (5148/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := term_rational 26 8 (2264/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

theorem bound_27 : (1:ℝ)/6 < ∑ i ∈ Finset.range 8, spectralTerm 27 ((i:ℝ)+1) := by
  have h1 := term_rational 27 1 (9753/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_rational 27 2 (9548/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_rational 27 3 (9195/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_rational 27 4 (8677/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_rational 27 5 (7961/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_rational 27 6 (6987/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := term_rational 27 7 (5623/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := term_rational 27 8 (3431/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ]
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The explicit lower-bound expression for every N=m+1 at least 8. -/
theorem all_spectral_sums (m : ℕ) (hm : 7 ≤ m) :
    (1:ℝ)/6 < ∑ i ∈ Finset.range ((m-1)/3), spectralTerm m ((i:ℝ)+1) := by
  by_cases h : 28 ≤ m
  · exact analytic_tail m h
  interval_cases m
  · exact bound_7
  · exact bound_8
  · exact bound_9
  · exact bound_10
  · exact bound_11
  · exact bound_12
  · exact bound_13
  · exact bound_14
  · exact bound_15
  · exact bound_16
  · exact bound_17
  · exact bound_18
  · exact bound_19
  · exact bound_20
  · exact bound_21
  · exact bound_22
  · exact bound_23
  · exact bound_24
  · exact bound_25
  · exact bound_26
  · exact bound_27

end Spectral
