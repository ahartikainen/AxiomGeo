import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo

/-- An absolute coordinate is not a vector increment. Point addition is
intentionally absent; only differences and translations are provided. -/
structure QuantityPoint (d : Dimension) where
  si : ℝ

namespace QuantityPoint

variable {d : Dimension}

def difference (a b : QuantityPoint d) : Quantity d := ⟨a.si-b.si⟩
def shift (a : QuantityPoint d) (v : Quantity d) : QuantityPoint d := ⟨a.si+v.si⟩
def fromUnit (u : AffineUnit d) (x : ℝ) : QuantityPoint d := ⟨u.scale*x+u.offset⟩
def toUnit (u : AffineUnit d) (x : QuantityPoint d) : ℝ := (x.si-u.offset)/u.scale

theorem shift_difference (a b : QuantityPoint d) : shift b (difference a b) = a := by
  cases a
  cases b
  simp [shift, difference]

theorem difference_shift (a : QuantityPoint d) (v : Quantity d) : difference (shift a v) a = v := by
  apply Quantity.si_injective d
  change a.si+v.si-a.si=v.si
  ring

theorem difference_unit_offset_free (u : AffineUnit d) (a b : ℝ) :
    difference (fromUnit u a) (fromUnit u b) = u.differenceToSI (a-b) := by
  apply Quantity.si_injective d
  change (u.scale*a+u.offset)-(u.scale*b+u.offset)=u.scale*(a-b)
  ring

theorem unit_roundtrip (u : AffineUnit d) (x : ℝ) : toUnit u (fromUnit u x) = x := by
  exact AffineUnit.from_to u x

theorem point_roundtrip (u : AffineUnit d) (x : QuantityPoint d) : fromUnit u (toUnit u x) = x := by
  cases x with
  | mk x =>
    have he : u.scale*((x-u.offset)/u.scale)+u.offset=x := by
      field_simp [ne_of_gt u.scale_pos] <;> ring
    simp only [fromUnit, toUnit]
    rw [he]

end QuantityPoint
end AxiomGeo
