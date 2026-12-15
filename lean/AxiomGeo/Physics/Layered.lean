import AxiomGeo.Physics.EMWaves

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Layered

/-- Two homogeneous isotropic slabs of positive thickness and resistivity.
These are uniform-current normal and uniform-field tangential reductions,
not the surface point-electrode layered-earth Green function. -/
def seriesResistance (h₁ h₂ ρ₁ ρ₂ : ℝ) : ℝ := h₁*ρ₁+h₂*ρ₂

def sheetConductance (h₁ h₂ ρ₁ ρ₂ : ℝ) : ℝ := h₁/ρ₁+h₂/ρ₂

def perpendicular (h₁ h₂ ρ₁ ρ₂ : ℝ) : ℝ := seriesResistance h₁ h₂ ρ₁ ρ₂/(h₁+h₂)

def tangential (h₁ h₂ ρ₁ ρ₂ : ℝ) : ℝ := (h₁+h₂)/sheetConductance h₁ h₂ ρ₁ ρ₂

def normalTime (h₁ h₂ p₁ p₂ : ℝ) : ℝ := h₁*p₁+h₂*p₂

theorem normal_voltage_sum (h₁ h₂ ρ₁ ρ₂ j : ℝ) :
    h₁*(ρ₁*j)+h₂*(ρ₂*j) = seriesResistance h₁ h₂ ρ₁ ρ₂*j := by
  unfold seriesResistance
  ring

theorem tangential_current_sum (h₁ h₂ ρ₁ ρ₂ e : ℝ) :
    h₁*(e/ρ₁)+h₂*(e/ρ₂) = sheetConductance h₁ h₂ ρ₁ ρ₂*e := by
  unfold sheetConductance
  simp only [div_eq_mul_inv]
  ring

theorem series_positive (h₁ h₂ ρ₁ ρ₂ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hr₁ : 0 < ρ₁) (hr₂ : 0 < ρ₂) :
    0 < seriesResistance h₁ h₂ ρ₁ ρ₂ := by
  unfold seriesResistance
  positivity

theorem sheet_positive (h₁ h₂ ρ₁ ρ₂ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hr₁ : 0 < ρ₁) (hr₂ : 0 < ρ₂) :
    0 < sheetConductance h₁ h₂ ρ₁ ρ₂ := by
  unfold sheetConductance
  positivity

theorem perpendicular_homogeneous (h₁ h₂ ρ : ℝ) (hh : h₁+h₂ ≠ 0) :
    perpendicular h₁ h₂ ρ ρ = ρ := by
  unfold perpendicular seriesResistance
  field_simp [hh] <;> ring

theorem parallel_homogeneous (h₁ h₂ ρ : ℝ) (hh : h₁+h₂ ≠ 0) (hr : ρ ≠ 0) :
    tangential h₁ h₂ ρ ρ = ρ := by
  have hs : sheetConductance h₁ h₂ ρ ρ = (h₁+h₂)/ρ := by
    unfold sheetConductance
    ring
  unfold tangential
  rw [hs]
  field_simp [hh, hr] <;> ring

theorem perpendicular_swap (h₁ h₂ ρ₁ ρ₂ : ℝ) :
    perpendicular h₁ h₂ ρ₁ ρ₂ = perpendicular h₂ h₁ ρ₂ ρ₁ := by
  simp only [perpendicular, seriesResistance, add_comm]

theorem parallel_swap (h₁ h₂ ρ₁ ρ₂ : ℝ) :
    tangential h₁ h₂ ρ₁ ρ₂ = tangential h₂ h₁ ρ₂ ρ₁ := by
  simp only [tangential, sheetConductance, add_comm]

/-- Exact contrast identity behind the directional effective resistivity bound. -/
theorem contrast_identity (h₁ h₂ ρ₁ ρ₂ : ℝ) (hr₁ : ρ₁ ≠ 0) (hr₂ : ρ₂ ≠ 0) :
    seriesResistance h₁ h₂ ρ₁ ρ₂ * sheetConductance h₁ h₂ ρ₁ ρ₂ - (h₁+h₂)^2 =
      h₁*h₂*(ρ₁-ρ₂)^2/(ρ₁*ρ₂) := by
  unfold seriesResistance sheetConductance
  field_simp [hr₁, hr₂] <;> ring

theorem directional_order (h₁ h₂ ρ₁ ρ₂ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hr₁ : 0 < ρ₁) (hr₂ : 0 < ρ₂) :
    tangential h₁ h₂ ρ₁ ρ₂ ≤ perpendicular h₁ h₂ ρ₁ ρ₂ := by
  have hs := sheet_positive h₁ h₂ ρ₁ ρ₂ hh₁ hh₂ hr₁ hr₂
  have hh : 0 < h₁+h₂ := add_pos hh₁ hh₂
  have hc := contrast_identity h₁ h₂ ρ₁ ρ₂ (ne_of_gt hr₁) (ne_of_gt hr₂)
  have hn : 0 ≤ h₁*h₂*(ρ₁-ρ₂)^2/(ρ₁*ρ₂) := by positivity
  unfold tangential perpendicular
  apply (le_div_iff₀ hh).2
  calc
    (h₁+h₂)/sheetConductance h₁ h₂ ρ₁ ρ₂*(h₁+h₂) =
        (h₁+h₂)^2/sheetConductance h₁ h₂ ρ₁ ρ₂ := by
      ring
    _ ≤ seriesResistance h₁ h₂ ρ₁ ρ₂ := by
      apply (div_le_iff₀ hs).2
      nlinarith only [hc, hn]

theorem normal_time_split (h₁ h₂ p : ℝ) : normalTime h₁ h₂ p p = (h₁+h₂)*p := by
  unfold normalTime
  ring

theorem normal_time_swap (h₁ h₂ p₁ p₂ : ℝ) :
    normalTime h₁ h₂ p₁ p₂ = normalTime h₂ h₁ p₂ p₁ := by
  unfold normalTime
  ring

theorem round_trip_positive (h₁ h₂ p₁ p₂ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    0 < 2*normalTime h₁ h₂ p₁ p₂ := by
  unfold normalTime
  positivity

/-- Vertical travel time alone cannot distinguish simultaneous inverse scaling
of all slownesses and scaling of the thicknesses. -/
theorem normal_time_scale_ambiguity (h₁ h₂ p₁ p₂ s : ℝ) (hs : s ≠ 0) :
    normalTime (s*h₁) (s*h₂) (p₁/s) (p₂/s) = normalTime h₁ h₂ p₁ p₂ := by
  unfold normalTime
  field_simp [hs] <;> ring

theorem thickness_from_total_time (h₁ h₂ p₁ p₂ : ℝ) (hp : p₁ ≠ p₂) :
    (normalTime h₁ h₂ p₁ p₂-(h₁+h₂)*p₂)/(p₁-p₂) = h₁ := by
  unfold normalTime
  field_simp [sub_ne_zero.mpr hp] <;> ring

end AxiomGeo.Layered
