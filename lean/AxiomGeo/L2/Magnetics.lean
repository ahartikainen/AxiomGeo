import AxiomGeo.Methods.Magnetics
import AxiomGeo.L2.Inverse
import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Magnetics

def momentFromField (mu distance field : ℝ) : ℝ := (2 * Real.pi * field) * distance ^ 3 / mu

theorem recover_moment (mu moment distance : ℝ) (hm : mu ≠ 0) (hr : 0 < distance) :
    momentFromField mu distance (axialField mu moment distance) = moment := by
  unfold momentFromField axialField
  field_simp [hm, ne_of_gt hr, ne_of_gt Real.pi_pos] <;> ring

theorem axial_of_recovered_moment (mu distance field : ℝ) (hm : mu ≠ 0) (hr : 0 < distance) :
    axialField mu (momentFromField mu distance field) distance = field := by
  unfold momentFromField axialField
  field_simp [hm, ne_of_gt hr, ne_of_gt Real.pi_pos] <;> ring

theorem axial_linear (mu m₁ m₂ distance : ℝ) :
    axialField mu (m₁ + m₂) distance = axialField mu m₁ distance + axialField mu m₂ distance := by
  unfold axialField
  ring

theorem axial_scaling (mu moment distance scale : ℝ) (hs : 0 < scale) (hr : 0 < distance) :
    axialField mu (scale ^ 3 * moment) (scale * distance) = axialField mu moment distance := by
  apply axial_same_scaled_moment
  field_simp [ne_of_gt hs, ne_of_gt hr] <;> ring

structure AxialModel where
  moment : ℝ
  distance : ℝ
  distance_pos : 0 < distance

def AxialModel.predict (mu : ℝ) (m : AxialModel) : ℝ := axialField mu m.moment m.distance

def AxialModel.scaledMoment (m : AxialModel) : ℝ := m.moment / m.distance ^ 3

theorem scaled_moment_recovered (mu : ℝ) (hm : mu ≠ 0) (m : AxialModel) :
    (2 * Real.pi * AxialModel.predict mu m) / mu = m.scaledMoment := by
  unfold AxialModel.predict AxialModel.scaledMoment axialField
  have hr := m.distance_pos
  field_simp [hm, ne_of_gt hr, ne_of_gt Real.pi_pos] <;> ring

theorem scaled_moment_identifiable (mu : ℝ) (hm : mu ≠ 0) :
    Inverse.Identifiable (AxialModel.predict mu) AxialModel.scaledMoment :=
  Inverse.identifiable_of_recovery (AxialModel.predict mu) AxialModel.scaledMoment
    (fun y => 2 * Real.pi * y / mu) (scaled_moment_recovered mu hm)

def axialA : AxialModel := ⟨1, 1, by norm_num⟩
def axialB : AxialModel := ⟨8, 2, by norm_num⟩

theorem axial_distance_not_identifiable (mu : ℝ) :
    ¬ Inverse.Identifiable (AxialModel.predict mu) AxialModel.distance := by
  have he : Inverse.Equivalent (AxialModel.predict mu) axialA axialB := axial_witness mu
  apply Inverse.not_identifiable_of_witness (AxialModel.predict mu) AxialModel.distance he
  norm_num [axialA, axialB]

theorem axial_moment_not_identifiable (mu : ℝ) :
    ¬ Inverse.Identifiable (AxialModel.predict mu) AxialModel.moment := by
  have he : Inverse.Equivalent (AxialModel.predict mu) axialA axialB := axial_witness mu
  apply Inverse.not_identifiable_of_witness (AxialModel.predict mu) AxialModel.moment he
  norm_num [axialA, axialB]

end AxiomGeo.Magnetics
