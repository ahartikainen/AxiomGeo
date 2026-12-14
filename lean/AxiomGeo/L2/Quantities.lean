import AxiomGeo.Foundations.Quantity

set_option autoImplicit false
noncomputable section

namespace AxiomGeo

namespace Dimension

def temperatureDim : Dimension := ⟨0, 0, 0, 0, 1, 0, 0⟩
def accelerationDim : Dimension := ⟨0, 1, -2, 0, 0, 0, 0⟩
def densityDim : Dimension := ⟨1, -3, 0, 0, 0, 0, 0⟩
def magneticFluxDensityDim : Dimension := ⟨1, 0, -2, -1, 0, 0, 0⟩
def magneticMomentDim : Dimension := ⟨0, 2, 0, 1, 0, 0, 0⟩
def permeabilityDim : Dimension := ⟨1, 1, -2, -2, 0, 0, 0⟩
def resistanceDim : Dimension := ⟨1, 2, -3, -2, 0, 0, 0⟩
def gravConstantDim : Dimension := ⟨-1, 3, -2, 0, 0, 0, 0⟩
def volumeDim : Dimension := ⟨0, 3, 0, 0, 0, 0, 0⟩

theorem one_add (a : Dimension) : add one a = a := by
  exact (add_comm one a).trans (add_one a)

theorem add_sub_cancel (a b : Dimension) : sub (add a b) b = a := by
  cases a
  cases b
  simp [add, sub]

theorem sub_add_cancel (a b : Dimension) : add (sub a b) b = a := by
  cases a
  cases b
  simp [add, sub]

theorem gpr_depth_dimension : add velocityDim timeDim = lengthDim := by decide

theorem dc_resistance_dimension : sub resistivityDim lengthDim = resistanceDim := by decide

theorem sphere_mass_dimension : add volumeDim densityDim = massDim := by decide

theorem gravity_dimension :
    sub (add gravConstantDim massDim) (add lengthDim lengthDim) = accelerationDim := by decide

theorem dipole_field_dimension :
    sub (add permeabilityDim magneticMomentDim) volumeDim = magneticFluxDensityDim := by decide

theorem decay_argument_dimension : add frequencyDim timeDim = one := by decide

end Dimension

namespace Quantity

theorem add_sub_value {d : Dimension} (x y : Quantity d) :
    (sub (add x y) y).si = x.si := by
  change x.si + y.si - y.si = x.si
  ring

theorem mul_div_value {d e : Dimension} (x : Quantity d) (y : Quantity e)
    (hy : y.si ≠ 0) : (div (mul x y) y hy).si = x.si := by
  change (x.si * y.si) / y.si = x.si
  field_simp [hy] <;> ring

theorem si_injective (d : Dimension) : Function.Injective (@Quantity.si d) := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

end Quantity

namespace LinearUnit

theorem convert_self {d : Dimension} (u : LinearUnit d) (x : ℝ) :
    convert u u x = x := fromSI_toSI u x

theorem convert_compose {d : Dimension} (a b c : LinearUnit d) (x : ℝ) :
    convert b c (convert a b x) = convert a c x := by
  unfold convert
  change (b.toSI (b.fromSI (a.toSI x))).si / c.scale = (a.toSI x).si / c.scale
  rw [toSI_fromSI_value]

theorem convert_inverse {d : Dimension} (a b : LinearUnit d) :
    Function.LeftInverse (convert b a) (convert a b) := by
  intro x
  rw [convert_compose, convert_self]

end LinearUnit

/-- A positive affine scale for absolute coordinates, such as temperature.
Differences use only the scale, never the offset. -/
structure AffineUnit (d : Dimension) where
  scale : ℝ
  offset : ℝ
  scale_pos : 0 < scale

namespace AffineUnit

def toSI {d : Dimension} (u : AffineUnit d) (x : ℝ) : Quantity d :=
  ⟨u.scale * x + u.offset⟩
def fromSI {d : Dimension} (u : AffineUnit d) (x : Quantity d) : ℝ :=
  (x.si - u.offset) / u.scale

def convert {d : Dimension} (a b : AffineUnit d) (x : ℝ) : ℝ := b.fromSI (a.toSI x)

def differenceToSI {d : Dimension} (u : AffineUnit d) (x : ℝ) : Quantity d :=
  ⟨u.scale * x⟩

theorem from_to {d : Dimension} (u : AffineUnit d) (x : ℝ) :
    u.fromSI (u.toSI x) = x := by
  change (u.scale * x + u.offset - u.offset) / u.scale = x
  field_simp [ne_of_gt u.scale_pos] <;> ring

theorem to_from {d : Dimension} (u : AffineUnit d) (x : Quantity d) :
    u.toSI (u.fromSI x) = x := by
  apply Quantity.si_injective d
  change u.scale * ((x.si - u.offset) / u.scale) + u.offset = x.si
  field_simp [ne_of_gt u.scale_pos] <;> ring

theorem convert_compose {d : Dimension} (a b c : AffineUnit d) (x : ℝ) :
    convert b c (convert a b x) = convert a c x := by
  unfold convert
  rw [to_from]

theorem difference_correct {d : Dimension} (u : AffineUnit d) (x y : ℝ) :
    (Quantity.sub (u.toSI x) (u.toSI y)).si = (u.differenceToSI (x - y)).si := by
  change (u.scale * x + u.offset) - (u.scale * y + u.offset) = u.scale * (x - y)
  ring

end AffineUnit
end AxiomGeo
