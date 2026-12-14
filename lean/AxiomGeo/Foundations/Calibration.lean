import AxiomGeo.Foundations.Quantity

set_option autoImplicit false

noncomputable section

namespace AxiomGeo

/-- An invertible affine sensor response on canonical SI coordinates.
The gain has output/input dimension; the offset has output dimension. -/
structure AffineCalibration (input output : Dimension) where
  gain : Quantity (Dimension.sub output input)
  offset : Quantity output
  gain_ne_zero : gain.si ≠ 0

namespace AffineCalibration

def predict {input output : Dimension} (c : AffineCalibration input output)
    (x : Quantity input) : Quantity output := ⟨c.gain.si * x.si + c.offset.si⟩

def correct {input output : Dimension} (c : AffineCalibration input output)
    (y : Quantity output) : Quantity input := ⟨(y.si - c.offset.si) / c.gain.si⟩

theorem correct_predict_value {input output : Dimension} (c : AffineCalibration input output)
    (x : Quantity input) : (c.correct (c.predict x)).si = x.si := by
  change (c.gain.si * x.si + c.offset.si - c.offset.si) / c.gain.si = x.si
  field_simp [c.gain_ne_zero] <;> ring

theorem predict_correct_value {input output : Dimension} (c : AffineCalibration input output)
    (y : Quantity output) : (c.predict (c.correct y)).si = y.si := by
  change c.gain.si * ((y.si - c.offset.si) / c.gain.si) + c.offset.si = y.si
  field_simp [c.gain_ne_zero] <;> ring

end AffineCalibration
end AxiomGeo
