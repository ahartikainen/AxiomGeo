import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.AcousticInterface

/-- Normal-incidence scalar pressure amplitudes at an interface between
two positive acoustic impedances. The backward particle velocity has the
opposite sign. Elastic oblique incidence and mode conversion are separate. -/
def reflection (Z1 Z2 : ℝ) : ℝ := (Z2-Z1)/(Z1+Z2)

def transmission (Z1 Z2 : ℝ) : ℝ := 2*Z2/(Z1+Z2)

theorem pressure_continuity (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    1+reflection Z1 Z2 = transmission Z1 Z2 := by
  unfold reflection transmission
  have hn := ne_of_gt (add_pos h1 h2)
  field_simp [hn] <;> ring

theorem velocity_continuity (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    (1-reflection Z1 Z2)/Z1 = transmission Z1 Z2/Z2 := by
  unfold reflection transmission
  have hn := ne_of_gt (add_pos h1 h2)
  field_simp [hn,ne_of_gt h1,ne_of_gt h2] <;> ring

theorem coefficients_unique (Z1 Z2 r t : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2)
    (hp : 1+r=t) (hv : (1-r)/Z1=t/Z2) : r = reflection Z1 Z2 ∧ t = transmission Z1 Z2 := by
  have hh : (1-r)*Z2=t*Z1 := (div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)).mp hv
  have hr : r = reflection Z1 Z2 := by
    unfold reflection
    apply (eq_div_iff (ne_of_gt (add_pos h1 h2))).2
    rw [← hp] at hh
    nlinarith only [hh]
  constructor
  · exact hr
  · rw [← hp,hr,pressure_continuity Z1 Z2 h1 h2]

theorem power_conservation (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    reflection Z1 Z2 ^ 2+Z1/Z2*transmission Z1 Z2 ^ 2 = 1 := by
  unfold reflection transmission
  have hn := ne_of_gt (add_pos h1 h2)
  field_simp [hn,ne_of_gt h2] <;> ring

theorem matched_interface (Z : ℝ) (hZ : 0 < Z) : reflection Z Z = 0 ∧ transmission Z Z = 1 := by
  constructor
  · simp [reflection]
  · unfold transmission
    apply (div_eq_iff (ne_of_gt (add_pos hZ hZ))).2
    ring

end AxiomGeo.AcousticInterface
