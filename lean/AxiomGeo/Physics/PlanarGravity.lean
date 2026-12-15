import AxiomGeo.Physics.Potential

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.PlanarGravity

/-- Infinite uniform horizontal slab, with mid-plane z=0 and half thickness h.
Potential on the nonnegative half-axis, up-positive coordinate z. The
potential derivative is the down-positive gravity magnitude. These are
solutions of the planar-symmetry Poisson reduction, not finite-body kernels. -/
def interior (G rho z : ℝ) : ℝ := 2*Real.pi*G*rho*z^2

def exterior (G rho h z : ℝ) : ℝ := 4*Real.pi*G*rho*h*z-2*Real.pi*G*rho*h^2

def downField (G rho z : ℝ) : ℝ := 4*Real.pi*G*rho*z

def slabAnomaly (G rho thickness : ℝ) : ℝ := 2*Real.pi*G*rho*thickness

theorem interior_derivative (G rho z : ℝ) :
    HasDerivAt (interior G rho) (downField G rho z) z := by
  have hp : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by
    convert (hasDerivAt_id' z).pow 2 using 1 <;> simp
  have he := hp.const_mul (2*Real.pi*G*rho)
  have hd : downField G rho z = (2*Real.pi*G*rho)*(2*z) := by unfold downField; ring
  rw [hd]
  exact he

theorem planar_poisson_source (G rho z : ℝ) :
    HasDerivAt (downField G rho) (4*Real.pi*G*rho) z := by
  unfold downField
  simpa only [mul_one] using (hasDerivAt_id' z).const_mul (4*Real.pi*G*rho)

theorem exterior_derivative (G rho h z : ℝ) :
    HasDerivAt (exterior G rho h) (downField G rho h) z := by
  unfold exterior downField
  simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (4*Real.pi*G*rho*h)).sub_const (2*Real.pi*G*rho*h^2)

theorem exterior_source_zero (G rho h z : ℝ) :
    HasDerivAt (fun _ : ℝ => downField G rho h) 0 z := hasDerivAt_const z _

theorem surface_potential_continuity (G rho h : ℝ) : interior G rho h = exterior G rho h h := by
  unfold interior exterior
  ring

theorem surface_field_continuity (G rho h : ℝ) :
    deriv (interior G rho) h = deriv (exterior G rho h) h := by
  rw [(interior_derivative G rho h).deriv, (exterior_derivative G rho h h).deriv]

theorem slab_surface_anomaly (G rho h : ℝ) : downField G rho h = slabAnomaly G rho (2*h) := by
  unfold downField slabAnomaly
  ring

theorem areal_mass_equivalence (G rho h rho' h' : ℝ) (he : rho*h = rho'*h') :
    slabAnomaly G rho h = slabAnomaly G rho' h' := by
  unfold slabAnomaly
  calc
    2*Real.pi*G*rho*h = (2*Real.pi*G)*(rho*h) := by ring
    _ = (2*Real.pi*G)*(rho'*h') := by rw [he]
    _ = _ := by ring

theorem areal_mass_recovery (G rho thickness : ℝ) (hG : G ≠ 0) :
    slabAnomaly G rho thickness/(2*Real.pi*G) = rho*thickness := by
  unfold slabAnomaly
  field_simp [hG, ne_of_gt Real.pi_pos] <;> ring

end AxiomGeo.PlanarGravity
