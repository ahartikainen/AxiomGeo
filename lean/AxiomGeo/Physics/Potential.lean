import AxiomGeo.L2.DC
import AxiomGeo.L2.Gravity

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Potential

/-- Radial potential and its outward negative gradient, away from the origin. -/
def radialPotential (k r : ℝ) : ℝ := k * r⁻¹

def radialField (k r : ℝ) : ℝ := k / r^2

theorem radial_potential_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (radialPotential k) (-radialField k r) r := by
  unfold radialPotential radialField
  convert (hasDerivAt_inv hr).const_mul k using 1 <;> ring

theorem radial_flux_constant (k r : ℝ) (hr : r ≠ 0) :
    r^2 * radialField k r = k := by
  unfold radialField
  field_simp [hr] <;> ring

/-- The conservative radial flux is constant away from the source. Its
radial derivative is zero (the spherical reduction of source-free divergence). -/
theorem radial_flux_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => s^2 * radialField k s) 0 r := by
  have hpow : HasDerivAt (fun s : ℝ => s^2) (2*r) r := by
    convert (hasDerivAt_id' r).pow 2 using 1 <;> simp
  have hfield : HasDerivAt (radialField k) (k * (-(2*r) / (r^2)^2)) r := by
    have hi : HasDerivAt (fun s : ℝ => (s^2)⁻¹) (-(2*r) / (r^2)^2) r := by
      convert hpow.inv (pow_ne_zero 2 hr) using 1 <;> first | rfl | (funext s; rfl)
    have hfun : radialField k = (fun s : ℝ => k * (s^2)⁻¹) := by
      funext s
      simp only [radialField, div_eq_mul_inv]
    rw [hfun]
    exact hi.const_mul k
  convert hpow.mul hfield using 1
  unfold radialField
  field_simp [hr] <;> ring

/-- Area times outward current density on a hemisphere, for positive radius.
The area law is taken as given; no distributional source is asserted. -/
def hemisphereFlux (sigma k r : ℝ) : ℝ :=
  2 * Real.pi * r^2 * (sigma * radialField k r)

theorem hemisphere_flux (sigma k r : ℝ) (hr : r ≠ 0) :
    hemisphereFlux sigma k r = 2 * Real.pi * sigma * k := by
  unfold hemisphereFlux radialField
  field_simp [hr] <;> ring

def surfaceCoefficient (rho current : ℝ) : ℝ := rho * current / (2 * Real.pi)

theorem dc_source_flux (rho current r : ℝ) (hrho : 0 < rho) (hr : 0 < r) :
    hemisphereFlux rho⁻¹ (surfaceCoefficient rho current) r = current := by
  rw [hemisphere_flux _ _ _ (ne_of_gt hr)]
  unfold surfaceCoefficient
  field_simp [ne_of_gt hrho, ne_of_gt Real.pi_pos] <;> ring

theorem dc_coefficient_unique (rho current k r : ℝ) (hrho : 0 < rho) (hr : 0 < r)
    (hf : hemisphereFlux rho⁻¹ k r = current) :
    k = surfaceCoefficient rho current := by
  rw [hemisphere_flux _ _ _ (ne_of_gt hr)] at hf
  have hp := dc_source_flux rho current r hrho hr
  rw [hemisphere_flux _ _ _ (ne_of_gt hr)] at hp
  have hne : 2 * Real.pi * rho⁻¹ ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (hf.trans hp.symm)

theorem dc_matches_point_potential (rho current r : ℝ) (hr : 0 < r) :
    radialPotential (surfaceCoefficient rho current) r = DC.pointPotential rho current r := by
  unfold radialPotential surfaceCoefficient DC.pointPotential
  field_simp [ne_of_gt hr, ne_of_gt Real.pi_pos] <;> ring

/-- A fixed horizontal offset and a varying vertical separation. -/
def offsetPotential (k x z : ℝ) : ℝ := k * (Real.sqrt (x^2+z^2))⁻¹

theorem offset_potential_derivative (k x z : ℝ) (hq : 0 < x^2+z^2) :
    HasDerivAt (offsetPotential k x)
      (-k*z / (Real.sqrt (x^2+z^2))^3) z := by
  have hpoly : HasDerivAt (fun t : ℝ => x^2+t^2) (2*z) z := by
    have hpow : HasDerivAt (fun t : ℝ => t^2) (2*z) z := by
      convert (hasDerivAt_id' z).pow 2 using 1 <;> simp
    exact hpow.const_add (x^2)
  have hroot : HasDerivAt (fun t : ℝ => Real.sqrt (x^2+t^2))
      (1 / (2 * Real.sqrt (x^2+z^2)) * (2*z)) z := by
    exact (Real.hasDerivAt_sqrt (ne_of_gt hq)).comp z hpoly
  have hn := ne_of_gt (Real.sqrt_pos.2 hq)
  unfold offsetPotential
  convert (hroot.inv hn).const_mul k using 1
  field_simp [hn] <;> ring

/-- Insulating planar boundary, except at the source: the normal derivative vanishes. -/
theorem dc_normal_derivative_zero (rho current x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (offsetPotential (surfaceCoefficient rho current) x) 0 0 := by
  have hp : 0 < x^2+(0:ℝ)^2 := by positivity
  simpa using offset_potential_derivative (surfaceCoefficient rho current) x 0 hp

/-- Positive-depth separation is used here, so the derivative of the negative
Newtonian potential with respect to separation equals the down-positive anomaly. -/
theorem sphere_exterior_vertical_derivative (G : ℝ) (s : Gravity.Sphere) (depth x : ℝ)
    (hd : s.radius < depth) :
    HasDerivAt (offsetPotential (-G * Gravity.excessMass s) x)
      (Gravity.verticalAnomaly G s depth x) depth := by
  have hdp : 0 < depth := lt_trans s.radius_pos hd
  have hq : 0 < x^2+depth^2 := by positivity
  have h := offset_potential_derivative (-G * Gravity.excessMass s) x depth hq
  convert h using 1
  unfold Gravity.verticalAnomaly
  have hcube : (Real.sqrt (x^2+depth^2))^3 =
      (x^2+depth^2) * Real.sqrt (x^2+depth^2) := by
    calc
      _ = (Real.sqrt (x^2+depth^2))^2 * Real.sqrt (x^2+depth^2) := by ring
      _ = _ := by rw [Real.sq_sqrt hq.le]
  rw [hcube] <;> ring

/-- Uniform ball, radial reduction of Poisson's equation. k = G times excess
mass. Interior and exterior formulas are defined separately; their values and
radial derivatives match at the surface. -/
def interiorPotential (k radius r : ℝ) : ℝ :=
  k * (r^2 - 3*radius^2) / (2*radius^3)

def interiorGradient (k radius r : ℝ) : ℝ := k*r/radius^3

theorem interior_potential_derivative (k radius r : ℝ) :
    HasDerivAt (interiorPotential k radius) (interiorGradient k radius r) r := by
  have hpow : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by
    convert (hasDerivAt_id' r).pow 2 using 1 <;> simp
  unfold interiorPotential interiorGradient
  convert ((hpow.sub_const (3*radius^2)).const_mul k).div_const (2*radius^3) using 1
  by_cases hr : radius = 0
  · simp [hr]
  · field_simp [hr] <;> ring

theorem interior_matches_exterior (k radius : ℝ) (hr : 0 < radius) :
    interiorPotential k radius radius = radialPotential (-k) radius := by
  unfold interiorPotential radialPotential
  field_simp [ne_of_gt hr] <;> ring

theorem interior_gradient_matches_exterior (k radius : ℝ) (hr : 0 < radius) :
    interiorGradient k radius radius = -radialField (-k) radius := by
  unfold interiorGradient radialField
  field_simp [ne_of_gt hr] <;> ring

theorem interior_flux_derivative (k radius r : ℝ) :
    HasDerivAt (fun t : ℝ => t^2 * interiorGradient k radius t)
      (3*k*r^2/radius^3) r := by
  have hpow : HasDerivAt (fun t : ℝ => t^3) (3*r^2) r := by
    convert (hasDerivAt_id' r).pow 3 using 1 <;> simp
  have hfun : (fun t : ℝ => t^2 * interiorGradient k radius t) =
      (fun t : ℝ => k*t^3/radius^3) := by
    funext t
    unfold interiorGradient
    ring
  rw [hfun]
  convert (hpow.const_mul k).div_const (radius^3) using 1 <;> ring

theorem uniform_sphere_poisson_source (G : ℝ) (s : Gravity.Sphere) (r : ℝ) (hr : 0 < r) :
    (3*(G * Gravity.excessMass s)*r^2/s.radius^3) / r^2 =
      4*Real.pi*G*s.densityContrast := by
  unfold Gravity.excessMass
  field_simp [ne_of_gt hr, ne_of_gt s.radius_pos] <;> ring

theorem sphere_regular_centre (k radius : ℝ) : interiorGradient k radius 0 = 0 := by
  simp [interiorGradient]

theorem radial_field_superposition (a b r : ℝ) :
    radialField (a+b) r = radialField a r + radialField b r := by
  simp only [radialField, add_div]

end AxiomGeo.Potential
