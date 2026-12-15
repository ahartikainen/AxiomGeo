import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.CensoredRobust

/-- Distance to a feasible observation interval. This is a deterministic
censored residual, not the normalized censored statistical likelihood. -/
def intervalResidual (lo hi x : ℝ) : ℝ := max 0 (max (lo-x) (x-hi))

theorem residual_nonnegative (lo hi x : ℝ) : 0 ≤ intervalResidual lo hi x := le_max_left _ _

theorem residual_zero_iff (lo hi x : ℝ) : intervalResidual lo hi x = 0 ↔ lo ≤ x ∧ x ≤ hi := by
  constructor
  · intro h
    have hl : lo-x ≤ intervalResidual lo hi x := (le_max_left _ _).trans (le_max_right _ _)
    have hr : x-hi ≤ intervalResidual lo hi x := (le_max_right _ _).trans (le_max_right _ _)
    rw [h] at hl hr
    exact ⟨by linarith, by linarith⟩
  · intro h
    unfold intervalResidual
    rw [max_eq_left (max_le (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2))]

theorem residual_below (lo hi x : ℝ) (h : lo ≤ hi) (hx : x ≤ lo) :
    intervalResidual lo hi x = lo-x := by
  unfold intervalResidual
  rw [max_eq_left (show x-hi ≤ lo-x by linarith), max_eq_right (sub_nonneg.mpr hx)]

theorem residual_above (lo hi x : ℝ) (h : lo ≤ hi) (hx : hi ≤ x) :
    intervalResidual lo hi x = x-hi := by
  unfold intervalResidual
  rw [max_eq_right (show lo-x ≤ x-hi by linarith), max_eq_right (sub_nonneg.mpr hx)]

theorem residual_translation (lo hi x b : ℝ) :
    intervalResidual (lo+b) (hi+b) (x+b) = intervalResidual lo hi x := by
  unfold intervalResidual
  rw [show lo+b-(x+b)=lo-x by ring, show x+b-(hi+b)=x-hi by ring]

theorem residual_one_sided_lipschitz (lo hi x y : ℝ) :
    intervalResidual lo hi x ≤ intervalResidual lo hi y+|x-y| := by
  have hl : lo-y ≤ intervalResidual lo hi y := (le_max_left _ _).trans (le_max_right _ _)
  have hr : y-hi ≤ intervalResidual lo hi y := (le_max_right _ _).trans (le_max_right _ _)
  have h0 := residual_nonnegative lo hi y
  unfold intervalResidual
  apply max_le (add_nonneg h0 (abs_nonneg _))
  apply max_le
  · linarith only [hl, neg_abs_le (x-y)]
  · linarith only [hr, le_abs_self (x-y)]

theorem residual_lipschitz (lo hi x y : ℝ) :
    |intervalResidual lo hi x-intervalResidual lo hi y| ≤ |x-y| := by
  rw [abs_le]
  have h1 := residual_one_sided_lipschitz lo hi x y
  have h2 := residual_one_sided_lipschitz lo hi y x
  rw [abs_sub_comm y x] at h2
  exact ⟨by linarith only [h2], by linarith only [h1]⟩

/-- Huber objective with positive threshold, quadratic near zero and linear
in the tails. The residual sign is arbitrary. -/
def huber (delta r : ℝ) : ℝ := if |r| ≤ delta then r^2/2 else delta*(|r|-delta/2)

theorem huber_even (delta r : ℝ) : huber delta (-r) = huber delta r := by
  unfold huber; rw [abs_neg]; split_ifs <;> ring

theorem huber_at_zero (delta : ℝ) (hd : 0 ≤ delta) : huber delta 0 = 0 := by
  simp [huber, hd]

theorem huber_nonnegative (delta r : ℝ) (hd : 0 ≤ delta) : 0 ≤ huber delta r := by
  unfold huber
  split_ifs with h
  · positivity
  · exact mul_nonneg hd (by linarith only [hd, lt_of_not_ge h])

theorem huber_strict_minimum (delta r : ℝ) (hd : 0 < delta) (hr : r ≠ 0) : 0 < huber delta r := by
  unfold huber
  split_ifs with h
  · exact div_pos (sq_pos_of_ne_zero hr) (by norm_num)
  · exact mul_pos hd (by linarith only [hd, lt_of_not_ge h])

theorem huber_boundary (delta : ℝ) (hd : 0 ≤ delta) :
    huber delta delta = delta^2/2 ∧ delta*(|delta|-delta/2) = delta^2/2 := by
  rw [abs_of_nonneg hd]
  constructor
  · simp [huber, abs_of_nonneg hd]
  · ring

theorem huber_bounded_by_quadratic (delta r : ℝ) : huber delta r ≤ r^2/2 := by
  unfold huber
  split_ifs with h
  · exact le_rfl
  · have hs : |r|^2=r^2 := by
      rcases le_total 0 r with hp|hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn]; ring
    nlinarith only [sq_nonneg (|r|-delta), hs]

end AxiomGeo.CensoredRobust
