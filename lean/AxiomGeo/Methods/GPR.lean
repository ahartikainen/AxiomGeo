import AxiomGeo.Inverse.Identifiability

set_option autoImplicit false

noncomputable section

namespace AxiomGeo.GPR

/-- Normal-incidence, zero-offset two-way travel time in a homogeneous layer.
Physical use requires positive speed and nonnegative depth. -/
def arrival (speed depth timeZero : ℝ) : ℝ := 2 * depth / speed + timeZero

def depthFromArrival (speed measuredTime timeZero : ℝ) : ℝ :=
  speed * (measuredTime - timeZero) / 2

theorem exact_depth (speed depth timeZero : ℝ) (hs : 0 < speed) :
    depthFromArrival speed (arrival speed depth timeZero) timeZero = depth := by
  unfold depthFromArrival arrival
  field_simp [ne_of_gt hs] <;> ring

/-- Timing offset and layer depth can trade off in a single arrival observation. -/
theorem timing_depth_tradeoff (speed depth timeZero delta : ℝ) (hs : 0 < speed) :
    arrival speed (depth + speed * delta / 2) (timeZero - delta) =
      arrival speed depth timeZero := by
  unfold arrival
  field_simp [ne_of_gt hs] <;> ring

/-- Positive depths and nonnegative offsets, using illustrative canonical SI values. -/
theorem timing_witness : arrival 100000000 1 (2 / 100000000) = arrival 100000000 2 0 := by
  norm_num [arrival]

end AxiomGeo.GPR
