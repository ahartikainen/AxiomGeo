import Mathlib

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace AxiomGeo.MidpointBound

def midpoint (a b : ℝ) : ℝ := (a+b)/2

def panel (a b sample : ℝ) : ℝ := (b-a)*sample

/-- A deliberately conservative radius for a Lipschitz panel (the sharper
integrated tent bound is not claimed here). -/
def radius (a b L : ℝ) : ℝ := L*(b-a)^2/2

theorem midpoint_in_interval (a b : ℝ) (hab : a ≤ b) : midpoint a b ∈ Icc a b := by
  unfold midpoint
  constructor <;> linarith

theorem distance_from_midpoint (a b x : ℝ) (hx : x ∈ Icc a b) :
    |x-midpoint a b| ≤ (b-a)/2 := by
  apply abs_le.mpr
  unfold midpoint
  exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

theorem radius_nonnegative (a b L : ℝ) (hL : 0 ≤ L) : 0 ≤ radius a b L := by
  unfold radius
  positivity

/-- Actual interval-integral error, conditional on integrability and a
pointwise Lipschitz bound relative to the midpoint. No smoothness or
transcendental oracle is asserted by the executable rational code. -/
theorem midpoint_integral_bound (f : ℝ → ℝ) (a b L : ℝ) (hab : a ≤ b) (hL : 0 ≤ L)
    (hint : IntervalIntegrable f volume a b)
    (hLip : ∀ x ∈ Icc a b, |f x-f (midpoint a b)| ≤ L * |x-midpoint a b|) :
    |(∫ x in a..b, f x)-panel a b (f (midpoint a b))| ≤ radius a b L := by
  have hbound : ∀ x ∈ uIoc a b, ‖f x-f (midpoint a b)‖ ≤ L*((b-a)/2) := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs]
    exact (hLip x hx').trans (mul_le_mul_of_nonneg_left (distance_from_midpoint a b x hx') hL)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x-f (midpoint a b)) hbound
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const] at hb
  simp only [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hb
  unfold panel radius
  calc
    |(∫ x in a..b, f x)-(b-a)*f (midpoint a b)| ≤ L*((b-a)/2)*(b-a) := hb
    _ = L*(b-a)^2/2 := by ring

theorem constant_panel_exact (a b c : ℝ) :
    (∫ _ in a..b, c) = panel a b c := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, panel]

/-- An independent absolute error in the sample propagates linearly with
panel width. Useful for interval-certified oracle values. -/
theorem sample_error (a b s t e : ℝ) (hab : a ≤ b) (he : |s-t| ≤ e) :
    |panel a b s-panel a b t| ≤ (b-a)*e := by
  have h : panel a b s-panel a b t = (b-a)*(s-t) := by
    unfold panel
    ring
  rw [h, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab)

end AxiomGeo.MidpointBound
