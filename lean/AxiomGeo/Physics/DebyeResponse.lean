import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.DebyeResponse

/-- Single relaxation 1/(1+i omega tau) under exp(+i omega t).
Use explicit quadratures to avoid hiding the frequency sign convention. -/
def inPhase (u : ℝ) : ℝ := 1/(1+u^2)

def quadrature (u : ℝ) : ℝ := -u/(1+u^2)

theorem den_positive (u : ℝ) : 0 < 1+u^2 := by positivity

theorem inverse_real_equation (u : ℝ) : inPhase u-u*quadrature u = 1 := by
  unfold inPhase quadrature
  field_simp [ne_of_gt (den_positive u)] <;> ring

theorem inverse_imag_equation (u : ℝ) : quadrature u+u*inPhase u = 0 := by
  unfold inPhase quadrature
  field_simp [ne_of_gt (den_positive u)] <;> ring

theorem positive_real (u : ℝ) : 0 < inPhase u := one_div_pos.mpr (den_positive u)

theorem quadrature_sign (u : ℝ) (hu : 0 ≤ u) : quadrature u ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (den_positive u).le

theorem modulus_squared (u : ℝ) : inPhase u ^ 2+quadrature u ^ 2 = inPhase u := by
  unfold inPhase quadrature
  field_simp [ne_of_gt (den_positive u)] <;> ring

theorem passive_modulus (u : ℝ) : inPhase u ^ 2+quadrature u ^ 2 ≤ 1 := by
  rw [modulus_squared]
  unfold inPhase
  apply (div_le_iff₀ (den_positive u)).2
  nlinarith [sq_nonneg u]

theorem relaxation_product_recovered (u : ℝ) : -quadrature u/inPhase u = u := by
  have hp := ne_of_gt (positive_real u)
  apply (div_eq_iff hp).2
  linarith only [inverse_imag_equation u]

theorem frequency_time_tradeoff (omega tau scale : ℝ) (hs : scale ≠ 0) :
    inPhase ((scale*omega)*(tau/scale)) = inPhase (omega*tau) ∧
      quadrature ((scale*omega)*(tau/scale)) = quadrature (omega*tau) := by
  have he : (scale*omega)*(tau/scale) = omega*tau := by field_simp [hs] <;> ring
  rw [he]
  exact ⟨rfl,rfl⟩

end AxiomGeo.DebyeResponse
