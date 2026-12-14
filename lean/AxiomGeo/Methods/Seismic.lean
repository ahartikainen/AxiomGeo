import Mathlib

set_option autoImplicit false

namespace AxiomGeo.Seismic

/-- Direct arrival for a homogeneous medium, with positive speed. -/
noncomputable def directTime (speed offset : ℝ) : ℝ := offset / speed

/-- Slowness factor for the critical refraction branch of a two-layer model.
Physical use requires 0 < upperSpeed < lowerSpeed. -/
noncomputable def criticalFactor (upperSpeed lowerSpeed : ℝ) : ℝ :=
  Real.sqrt (1 / upperSpeed ^ 2 - 1 / lowerSpeed ^ 2)

noncomputable def interceptTime (factor depth : ℝ) : ℝ := 2 * depth * factor
noncomputable def depthFromIntercept (factor intercept : ℝ) : ℝ := intercept / (2 * factor)

/-- Head-wave branch, not necessarily the first arrival and not valid at all offsets. -/
noncomputable def headWaveTime (lowerSpeed factor depth offset : ℝ) : ℝ :=
  interceptTime factor depth + offset / lowerSpeed

theorem exact_intercept_depth (factor depth : ℝ) (hf : 0 < factor) :
    depthFromIntercept factor (interceptTime factor depth) = depth := by
  unfold depthFromIntercept interceptTime
  field_simp [ne_of_gt hf] <;> ring

theorem head_wave_intercept (lowerSpeed factor depth : ℝ) :
    headWaveTime lowerSpeed factor depth 0 = interceptTime factor depth := by
  simp [headWaveTime]

end AxiomGeo.Seismic
