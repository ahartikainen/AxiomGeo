import AxiomGeo.L2.DirectionalCalculus
import AxiomGeo.L2.RationalDimensions

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.UnitDifferentiation

/-- Differentiation under affine changes of numerical units. Physical
coordinate x=alpha*u+beta, output numerical value (f(x)-delta)/gamma.
Positive-scale units are usual; derivative relation holds for nonzero
alpha/gamma. This is a scalar unit-coordinate contract, not typed
multivariate differentiation. -/
def coordinate (alpha beta u : ℝ) : ℝ := alpha*u+beta

def converted (f : ℝ→ℝ) (alpha beta gamma delta u : ℝ) : ℝ := (f (coordinate alpha beta u)-delta)/gamma

theorem coordinate_derivative (alpha beta u : ℝ) : HasDerivAt (coordinate alpha beta) alpha u := by
  simpa only [coordinate,mul_one] using ((hasDerivAt_id' u).const_mul alpha).add_const beta

theorem converted_derivative (f : ℝ→ℝ) (alpha beta gamma delta u d : ℝ)
    (h : HasDerivAt f d (coordinate alpha beta u)) :
    HasDerivAt (converted f alpha beta gamma delta) (d*alpha/gamma) u := by
  have hh := DirectionalCalculus.scalar_composition (coordinate alpha beta) f u alpha d (coordinate_derivative alpha beta u) h
  exact (hh.sub_const delta).div_const gamma

theorem recover_derivative (alpha gamma d : ℝ) (ha : alpha≠0) (hg : gamma≠0) :
    gamma*(d*alpha/gamma)/alpha=d := by
  have h1 : gamma*(d*alpha/gamma)=d*alpha := by rw [mul_comm,div_mul_cancel₀ _ hg]
  rw [h1]; exact mul_div_cancel_right₀ _ ha

/-- Logarithmic coordinates are defined for positive dimensionless ratios.
The reference has the same physical dimension as the measured value. -/
def logRatio (ref x : ℝ) : ℝ := Real.log (x/ref)

def inverseLog (ref y : ℝ) : ℝ := ref*Real.exp y

theorem log_roundtrip (ref x : ℝ) (hr : 0<ref) (hx : 0<x) : inverseLog ref (logRatio ref x)=x := by
  unfold inverseLog logRatio; rw [Real.exp_log (div_pos hx hr),mul_comm,div_mul_cancel₀ _ (ne_of_gt hr)]

theorem inverse_roundtrip (ref y : ℝ) (hr : ref≠0) : logRatio ref (inverseLog ref y)=y := by
  unfold logRatio inverseLog
  rw [mul_comm, mul_div_cancel_right₀ _ hr,Real.log_exp]

theorem log_scale_invariant (ref x scale : ℝ) (hs : scale≠0) : logRatio (scale*ref) (scale*x)=logRatio ref x := by
  unfold logRatio
  congr 1
  rw [mul_comm scale x,mul_comm scale ref]
  exact mul_div_mul_right _ _ hs

theorem log_ratio_derivative (ref x : ℝ) (hr : ref≠0) (hx : x≠0) :
    HasDerivAt (logRatio ref) x⁻¹ x := by
  have hlin : HasDerivAt (fun s : ℝ => s/ref) (1/ref) x := (hasDerivAt_id' x).div_const ref
  have h := hlin.log (div_ne_zero hx hr)
  have hc : (1/ref)/(x/ref)=x⁻¹ := by
    field_simp [hx,hr] <;> ring
  rw [hc] at h
  exact h

end AxiomGeo.UnitDifferentiation
