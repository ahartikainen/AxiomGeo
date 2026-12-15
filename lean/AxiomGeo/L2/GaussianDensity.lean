import Mathlib

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace AxiomGeo.GaussianDensity

/-- Centred Gaussian density parametrized by the positive coefficient of
x^2 in the exponent (half precision). Uses the existing exact Gaussian
integral in Mathlib, not numerical quadrature. -/
def normalizer (b : ℝ) : ℝ := Real.sqrt (Real.pi/b)

def density (b x : ℝ) : ℝ := (normalizer b)⁻¹ * Real.exp (-b*x^2)

theorem normalizer_positive (b : ℝ) (hb : 0 < b) : 0 < normalizer b :=
  Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)

theorem density_positive (b x : ℝ) (hb : 0 < b) : 0 < density b x :=
  mul_pos (inv_pos.mpr (normalizer_positive b hb)) (Real.exp_pos _)

theorem density_integrable (b : ℝ) (hb : 0 < b) : Integrable (density b) := by
  have h : Integrable (fun x : ℝ => Real.exp (-b*x^2)) := integrable_exp_neg_mul_sq hb
  exact h.const_mul ((normalizer b)⁻¹)

theorem density_normalized (b : ℝ) (hb : 0 < b) : (∫ x : ℝ, density b x) = 1 := by
  change (∫ x : ℝ, (normalizer b)⁻¹ * Real.exp (-b*x^2)) = 1
  rw [integral_const_mul, integral_gaussian]
  change (normalizer b)⁻¹ * normalizer b = 1
  exact inv_mul_cancel₀ (ne_of_gt (normalizer_positive b hb))

theorem density_even (b x : ℝ) : density b (-x) = density b x := by
  unfold density
  rw [show (-x)^2 = x^2 by ring]

theorem density_ratio (b x : ℝ) (hb : 0 < b) : density b x/density b 0 = Real.exp (-b*x^2) := by
  have hn := ne_of_gt (normalizer_positive b hb)
  unfold density
  simp only [pow_two, mul_zero, Real.exp_zero, mul_one]
  field_simp [hn] <;> ring

end AxiomGeo.GaussianDensity
