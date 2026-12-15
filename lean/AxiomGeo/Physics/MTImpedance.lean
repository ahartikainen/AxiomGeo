import AxiomGeo.Physics.EMWaves

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.MTImpedance

/-- Homogeneous isotropic conducting half-space in the quasi-static limit
(displacement current neglected). With the chosen phasor convention the
surface impedance is Z = (1+i)*sqrt(mu*omega*rho/2). Here we represent its
real and imaginary parts explicitly and check the reduced impedance equation.
This does not derive the half-space solution from the full Maxwell PDE. -/
def component (mu omega rho : ℝ) : ℝ := Real.sqrt (mu*omega*rho/2)

def squaredMagnitude (mu omega rho : ℝ) : ℝ := 2*(component mu omega rho)^2

def apparentResistivity (mu omega zr zi : ℝ) : ℝ := (zr^2+zi^2)/(mu*omega)

def skinDepth (mu omega rho : ℝ) : ℝ := Real.sqrt (2*rho/(mu*omega))

theorem component_positive (mu omega rho : ℝ) (hm : 0 < mu) (hw : 0 < omega) (hr : 0 < rho) :
    0 < component mu omega rho := by
  unfold component
  exact Real.sqrt_pos.2 (by positivity)

theorem impedance_square_components (mu omega rho : ℝ) (hm : 0 < mu) (hw : 0 < omega) (hr : 0 < rho) :
    (component mu omega rho)^2-(component mu omega rho)^2 = 0 ∧
      2*component mu omega rho*component mu omega rho = mu*omega*rho := by
  constructor
  · ring
  · unfold component
    have hs := Real.sq_sqrt (show 0 ≤ mu*omega*rho/2 by positivity)
    nlinarith only [hs]

theorem magnitude_squared (mu omega rho : ℝ) (hm : 0 < mu) (hw : 0 < omega) (hr : 0 < rho) :
    squaredMagnitude mu omega rho = mu*omega*rho := by
  unfold squaredMagnitude component
  rw [Real.sq_sqrt (show 0 ≤ mu*omega*rho/2 by positivity)]
  ring

theorem homogeneous_resistivity_recovery (mu omega rho : ℝ) (hm : 0 < mu) (hw : 0 < omega) (hr : 0 < rho) :
    apparentResistivity mu omega (component mu omega rho) (component mu omega rho) = rho := by
  unfold apparentResistivity
  apply (div_eq_iff (mul_ne_zero (ne_of_gt hm) (ne_of_gt hw))).2
  have h := magnitude_squared mu omega rho hm hw hr
  unfold squaredMagnitude at h
  nlinarith only [h]

theorem positive_impedance_branch_unique (mu omega rho a b : ℝ)
    (hm : 0 < mu) (hw : 0 < omega) (hr : 0 < rho) (ha : 0 < a) (hb : 0 < b)
    (hre : a^2-b^2=0) (him : 2*a*b=mu*omega*rho) :
    a = component mu omega rho ∧ b = component mu omega rho := by
  have hab : a=b := by
    have hprod : (a-b)*(a+b)=0 := by nlinarith only [hre]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt (add_pos ha hb)))
  have hs : (component mu omega rho)^2 = mu*omega*rho/2 := by
    unfold component
    exact Real.sq_sqrt (by positivity)
  have hp := component_positive mu omega rho hm hw hr
  rw [← hab] at him
  have hz : (a-component mu omega rho)*(a+component mu omega rho)=0 := by
    nlinarith only [him,hs]
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (add_pos ha hp)))
  exact ⟨hc, hab.symm.trans hc⟩

theorem skin_depth_positive (mu omega rho : ℝ) (hm : 0 < mu) (hw : 0 < omega) (hr : 0 < rho) :
    0 < skinDepth mu omega rho := by
  unfold skinDepth
  exact Real.sqrt_pos.2 (by positivity)

theorem skin_depth_relation (mu omega rho : ℝ) (hm : 0 < mu) (hw : 0 < omega) (hr : 0 < rho) :
    (skinDepth mu omega rho)^2*(mu*omega) = 2*rho := by
  unfold skinDepth
  rw [Real.sq_sqrt (show 0 ≤ 2*rho/(mu*omega) by positivity)]
  exact ((div_eq_iff (mul_ne_zero (ne_of_gt hm) (ne_of_gt hw))).1
    (rfl : 2*rho/(mu*omega)=2*rho/(mu*omega))).symm

end AxiomGeo.MTImpedance
