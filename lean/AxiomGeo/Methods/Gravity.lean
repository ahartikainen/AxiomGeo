import AxiomGeo.Inverse.Identifiability

set_option autoImplicit false

namespace AxiomGeo.Gravity

structure Sphere where
  radius : ℝ
  densityContrast : ℝ
  radius_pos : 0 < radius

/-- Signed excess mass of a uniform sphere. -/
noncomputable def excessMass (s : Sphere) : ℝ :=
  (4 * Real.pi / 3) * s.radius ^ 3 * s.densityContrast

/-- Down-positive anomaly for exterior points at surface offset x and centre depth.
This formula is restricted to exterior observations by ExteriorSphere below. -/
noncomputable def verticalAnomaly (G : ℝ) (s : Sphere) (depth x : ℝ) : ℝ :=
  G * excessMass s * depth / ((x ^ 2 + depth ^ 2) * Real.sqrt (x ^ 2 + depth ^ 2))

abbrev ExteriorSphere (depth : ℝ) := {s : Sphere // s.radius < depth}

noncomputable def profile (G depth : ℝ) (s : ExteriorSphere depth) (x : ℝ) : ℝ :=
  verticalAnomaly G s.val depth x

theorem anomaly_same_excess_mass (G depth x : ℝ) (a b : Sphere)
    (h : excessMass a = excessMass b) :
    verticalAnomaly G a depth x = verticalAnomaly G b depth x := by
  simp only [verticalAnomaly, h]

noncomputable def sphereA : Sphere := ⟨1, 8, by norm_num⟩
noncomputable def sphereB : Sphere := ⟨2, 1, by norm_num⟩

noncomputable def witnessA : ExteriorSphere 3 := ⟨sphereA, by norm_num [sphereA]⟩
noncomputable def witnessB : ExteriorSphere 3 := ⟨sphereB, by norm_num [sphereB]⟩

theorem witness_mass_equal : excessMass sphereA = excessMass sphereB := by
  norm_num [excessMass, sphereA, sphereB] <;> ring

theorem witnesses_distinct : witnessA ≠ witnessB := by
  intro h
  have hr := congrArg (fun s : ExteriorSphere 3 => s.val.radius) h
  norm_num [witnessA, witnessB, sphereA, sphereB] at hr

theorem witnesses_equivalent (G : ℝ) :
    Inverse.Equivalent (profile G 3) witnessA witnessB := by
  change profile G 3 witnessA = profile G 3 witnessB
  funext x
  exact anomaly_same_excess_mass G 3 x sphereA sphereB witness_mass_equal

theorem profile_not_injective (G : ℝ) : ¬ Function.Injective (profile G 3) :=
  Inverse.not_injective_of_equivalent (profile G 3) witnesses_distinct (witnesses_equivalent G)

theorem no_exact_sphere_recovery (G : ℝ) (recover : (ℝ → ℝ) → ExteriorSphere 3) :
    ¬ Function.LeftInverse recover (profile G 3) :=
  Inverse.no_exact_recovery (profile G 3) recover witnesses_distinct (witnesses_equivalent G)

end AxiomGeo.Gravity
