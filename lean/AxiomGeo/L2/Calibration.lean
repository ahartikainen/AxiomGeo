import AxiomGeo.Foundations.Calibration
import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.AffineCalibration

theorem correct_predict {input output : Dimension} (c : AffineCalibration input output) :
    Function.LeftInverse c.correct c.predict := by
  intro x
  exact Quantity.si_injective input (c.correct_predict_value x)

theorem predict_correct {input output : Dimension} (c : AffineCalibration input output) :
    Function.RightInverse c.correct c.predict := by
  intro y
  exact Quantity.si_injective output (c.predict_correct_value y)

theorem predict_injective {input output : Dimension} (c : AffineCalibration input output) :
    Function.Injective c.predict := c.correct_predict.injective

/-- The inferred scalar gain from two distinct known calibration inputs. -/
def fitGain (x₁ x₂ y₁ y₂ : ℝ) : ℝ := (y₂ - y₁) / (x₂ - x₁)

def fitOffset (x₁ x₂ y₁ y₂ : ℝ) : ℝ := y₁ - fitGain x₁ x₂ y₁ y₂ * x₁

theorem fit_gain_exact (x₁ x₂ gain offset : ℝ) (hx : x₂ ≠ x₁) :
    fitGain x₁ x₂ (gain * x₁ + offset) (gain * x₂ + offset) = gain := by
  have h : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx
  unfold fitGain
  field_simp [h] <;> ring

theorem fit_offset_exact (x₁ x₂ gain offset : ℝ) (hx : x₂ ≠ x₁) :
    fitOffset x₁ x₂ (gain * x₁ + offset) (gain * x₂ + offset) = offset := by
  unfold fitOffset
  rw [fit_gain_exact _ _ _ _ hx]
  ring

theorem fit_predict_first (x₁ x₂ y₁ y₂ : ℝ) :
    fitGain x₁ x₂ y₁ y₂ * x₁ + fitOffset x₁ x₂ y₁ y₂ = y₁ := by
  unfold fitOffset
  ring

theorem fit_predict_second (x₁ x₂ y₁ y₂ : ℝ) (hx : x₂ ≠ x₁) :
    fitGain x₁ x₂ y₁ y₂ * x₂ + fitOffset x₁ x₂ y₁ y₂ = y₂ := by
  have h : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx
  unfold fitOffset fitGain
  field_simp [h] <;> ring

theorem fit_gain_nonzero (x₁ x₂ y₁ y₂ : ℝ) (hx : x₂ ≠ x₁) (hy : y₂ ≠ y₁) :
    fitGain x₁ x₂ y₁ y₂ ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hy) (sub_ne_zero.mpr hx)

theorem one_standard_ambiguity (x gain offset delta : ℝ) :
    (gain + delta) * x + (offset - delta * x) = gain * x + offset := by ring

theorem correction_error {input output : Dimension} (c : AffineCalibration input output)
    (x : Quantity input) (noise : ℝ) :
    (c.correct ⟨(c.predict x).si + noise⟩).si = x.si + noise / c.gain.si := by
  change (c.gain.si * x.si + c.offset.si + noise - c.offset.si) / c.gain.si =
    x.si + noise / c.gain.si
  field_simp [c.gain_ne_zero] <;> ring

end AxiomGeo.AffineCalibration
