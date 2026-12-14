import AxiomGeo.L2.Calibration

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.CalibrationBounds

/-- Correct a real readout using estimated gain and bias. The true parameters
need not equal the estimates; no independent-error assumption is made. -/
def estimatedCorrection (trueGain trueBias estimatedGain estimatedBias x noise : ℝ) : ℝ :=
  (trueGain*x+trueBias+noise-estimatedBias)/estimatedGain

theorem correction_error_identity (g b gh bh x e : ℝ) (h : gh ≠ 0) :
    estimatedCorrection g b gh bh x e - x = ((g-gh)*x+(b-bh)+e)/gh := by
  unfold estimatedCorrection
  field_simp [h] <;> ring

theorem correction_error_envelope (g b gh bh x e : ℝ) (h : gh ≠ 0) :
    |estimatedCorrection g b gh bh x e - x| ≤ (|g - gh| * |x| + |b - bh| + |e|) / |gh| := by
  rw [correction_error_identity g b gh bh x e h, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg gh)
  calc
    |(g - gh) * x + (b - bh) + e| ≤ |(g - gh) * x + (b - bh)| + |e| := abs_add_le _ _
    _ ≤ (|(g - gh) * x| + |b - bh|) + |e| := add_le_add_right (abs_add_le _ _) _
    _ = |g - gh| * |x| + |b - bh| + |e| := by rw [abs_mul]

end AxiomGeo.CalibrationBounds
