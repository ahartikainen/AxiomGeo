import Mathlib

set_option autoImplicit false

namespace AxiomGeo.DC

/-- Ideal surface point electrodes in a homogeneous isotropic half-space.
All distances must be positive for the physical model. A, B are current
source/sink; M, N are potential electrodes. Inputs are SI magnitudes. -/
noncomputable def transferResistance (rho rAM rBM rAN rBN : ℝ) : ℝ :=
  rho / (2 * Real.pi) * (1 / rAM - 1 / rBM - 1 / rAN + 1 / rBN)

noncomputable def wennerResistance (rho spacing : ℝ) : ℝ := rho / (2 * Real.pi * spacing)
noncomputable def wennerApparentResistivity (spacing resistance : ℝ) : ℝ :=
  2 * Real.pi * spacing * resistance

theorem wenner_from_four_electrodes (rho spacing : ℝ) (hs : 0 < spacing) :
    transferResistance rho spacing (2 * spacing) (2 * spacing) spacing =
      wennerResistance rho spacing := by
  unfold transferResistance wennerResistance
  field_simp [ne_of_gt hs, ne_of_gt Real.pi_pos] <;> ring

theorem wenner_exact_inverse (rho spacing : ℝ) (hs : 0 < spacing) :
    wennerApparentResistivity spacing (wennerResistance rho spacing) = rho := by
  unfold wennerApparentResistivity wennerResistance
  field_simp [ne_of_gt hs, ne_of_gt Real.pi_pos] <;> ring

end AxiomGeo.DC
