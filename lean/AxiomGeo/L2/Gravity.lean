import AxiomGeo.Methods.Gravity
import AxiomGeo.L2.Inverse
import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Gravity

/-- Exterior sphere law evaluated directly above the centre. -/
theorem centre_anomaly (G depth : ℝ) (s : Sphere) (hd : 0 < depth) :
    verticalAnomaly G s depth 0 = G * excessMass s / depth ^ 2 := by
  unfold verticalAnomaly
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq_eq_abs,
    abs_of_pos hd]
  field_simp [ne_of_gt hd] <;> ring

def massFromCentre (G depth anomaly : ℝ) : ℝ := anomaly * depth ^ 2 / G

theorem recover_mass (G depth : ℝ) (s : Sphere) (hG : G ≠ 0) (hd : 0 < depth) :
    massFromCentre G depth (verticalAnomaly G s depth 0) = excessMass s := by
  rw [centre_anomaly G depth s hd]
  unfold massFromCentre
  field_simp [hG, ne_of_gt hd] <;> ring

theorem exterior_mass_recovery (G depth : ℝ) (hG : G ≠ 0) (hd : 0 < depth)
    (s : ExteriorSphere depth) :
    massFromCentre G depth (profile G depth s 0) = excessMass s.val :=
  recover_mass G depth s.val hG hd

theorem exterior_mass_identifiable (G depth : ℝ) (hG : G ≠ 0) (hd : 0 < depth) :
    Inverse.Identifiable (profile G depth) (fun s => excessMass s.val) :=
  Inverse.identifiable_of_recovery (profile G depth) (fun s => excessMass s.val)
    (fun p => massFromCentre G depth (p 0)) (exterior_mass_recovery G depth hG hd)

theorem profile_equivalence_iff_mass (G depth : ℝ) (hG : G ≠ 0) (hd : 0 < depth)
    (a b : ExteriorSphere depth) :
    Inverse.Equivalent (profile G depth) a b ↔ excessMass a.val = excessMass b.val := by
  constructor
  · exact exterior_mass_identifiable G depth hG hd a b
  · intro hm
    change profile G depth a = profile G depth b
    funext x
    exact anomaly_same_excess_mass G depth x a.val b.val hm

def densityFromMass (radius mass : ℝ) : ℝ := mass / ((4 * Real.pi / 3) * radius ^ 3)

theorem recover_density (s : Sphere) :
    densityFromMass s.radius (excessMass s) = s.densityContrast := by
  have h : (4 * Real.pi / 3) * s.radius ^ 3 ≠ 0 := by
    have hp : 0 < Real.pi := Real.pi_pos
    have hr := s.radius_pos
    positivity
  change ((4 * Real.pi / 3) * s.radius ^ 3 * s.densityContrast) /
    ((4 * Real.pi / 3) * s.radius ^ 3) = s.densityContrast
  field_simp [h, ne_of_gt s.radius_pos, ne_of_gt Real.pi_pos] <;> ring

theorem radius_not_identifiable (G : ℝ) :
    ¬ Inverse.Identifiable (profile G 3) (fun s => s.val.radius) := by
  apply Inverse.not_identifiable_of_witness (profile G 3) (fun s => s.val.radius)
    (witnesses_equivalent G)
  norm_num [witnessA, witnessB, sphereA, sphereB]

theorem density_not_identifiable (G : ℝ) :
    ¬ Inverse.Identifiable (profile G 3) (fun s => s.val.densityContrast) := by
  apply Inverse.not_identifiable_of_witness (profile G 3) (fun s => s.val.densityContrast)
    (witnesses_equivalent G)
  norm_num [witnessA, witnessB, sphereA, sphereB]

end AxiomGeo.Gravity
