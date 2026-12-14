import Mathlib

set_option autoImplicit false

namespace AxiomGeo.Magnetics

/-- Axial magnetic flux density for an ideal aligned point dipole in a
homogeneous medium with permeability mu. Distance must be positive. -/
noncomputable def axialField (mu moment distance : ℝ) : ℝ :=
  mu / (2 * Real.pi) * (moment / distance ^ 3)

theorem axial_same_scaled_moment (mu m1 m2 r1 r2 : ℝ)
    (h : m1 / r1 ^ 3 = m2 / r2 ^ 3) :
    axialField mu m1 r1 = axialField mu m2 r2 := by
  simp only [axialField, h]

/-- A single axial observation cannot distinguish these two moment-distance pairs. -/
theorem axial_witness (mu : ℝ) : axialField mu 1 1 = axialField mu 8 2 := by
  apply axial_same_scaled_moment
  norm_num

end AxiomGeo.Magnetics
