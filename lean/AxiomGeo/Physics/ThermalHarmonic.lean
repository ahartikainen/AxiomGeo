import AxiomGeo.Physics.BlochRotation
import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ThermalHarmonic

/-- Periodic homogeneous half-space thermal response, with prescribed
positive depth-decay/phase coefficient k, angular frequency w and
constant diffusivity alpha. The two coefficients coincide when
w=2*alpha*k^2. The result is a real one-dimensional heat-equation solution. -/
def temperature (base a k w z t : ℝ) : ℝ := base+a*Real.exp (-(k*z))*Real.cos (w*t-k*z)

def spatialFirst (a k w z t : ℝ) : ℝ := a*k*Real.exp (-(k*z))*(Real.sin (w*t-k*z)-Real.cos (w*t-k*z))

def spatialSecond (a k w z t : ℝ) : ℝ := -2*a*k^2*Real.exp (-(k*z))*Real.sin (w*t-k*z)

def temporalFirst (a k w z t : ℝ) : ℝ := -a*w*Real.exp (-(k*z))*Real.sin (w*t-k*z)

theorem surface_temperature (base a k w t : ℝ) : temperature base a k w 0 t=base+a*Real.cos (w*t) := by simp [temperature]

theorem temperature_time_derivative (base a k w z t : ℝ) :
    HasDerivAt (fun s : ℝ => temperature base a k w z s) (temporalFirst a k w z t) t := by
  have hlin : HasDerivAt (fun s : ℝ => w*s-k*z) w t := by
    have hl := (hasDerivAt_id' t).const_mul w
    simpa only [mul_one] using hl.sub_const (k*z)
  have hc : HasDerivAt (fun s : ℝ => Real.cos (w*s-k*z)) (-Real.sin (w*t-k*z)*w) t := by
    change HasDerivAt (Real.cos ∘ fun s : ℝ => w*s-k*z) _ t
    exact (Real.hasDerivAt_cos (w*t-k*z)).comp t hlin
  have hh := (hc.const_mul (a*Real.exp (-(k*z)))).const_add base
  have hd : temporalFirst a k w z t=a*Real.exp (-(k*z))*(-Real.sin (w*t-k*z)*w) := by unfold temporalFirst; ring
  rw [hd]; exact hh

theorem decay_derivative (k z : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-(k*s))) (-k*Real.exp (-(k*z))) z := by
  simpa only [Radiometrics.decay,one_mul] using DecayProbability.decay_derivative 1 k z

theorem phase_derivatives (k w z t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (w*t-k*s)) (-k*Real.cos (w*t-k*z)) z ∧
    HasDerivAt (fun s : ℝ => Real.cos (w*t-k*s)) (k*Real.sin (w*t-k*z)) z := by
  have hl : HasDerivAt (fun s : ℝ => w*t-k*s) (-k) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul k).const_sub (w*t)
  have hs : HasDerivAt (Real.sin ∘ fun s : ℝ => w*t-k*s) (Real.cos (w*t-k*z)*(-k)) z :=
    (Real.hasDerivAt_sin (w*t-k*z)).comp z hl
  have hc : HasDerivAt (Real.cos ∘ fun s : ℝ => w*t-k*s) (-Real.sin (w*t-k*z)*(-k)) z :=
    (Real.hasDerivAt_cos (w*t-k*z)).comp z hl
  constructor
  · change HasDerivAt (Real.sin ∘ fun s : ℝ => w*t-k*s) _ z
    convert hs using 1 <;> ring
  · change HasDerivAt (Real.cos ∘ fun s : ℝ => w*t-k*s) _ z
    convert hc using 1 <;> ring

theorem temperature_depth_derivative (base a k w z t : ℝ) :
    HasDerivAt (fun s : ℝ => temperature base a k w s t) (spatialFirst a k w z t) z := by
  have he := (decay_derivative k z).const_mul a
  have hc := (phase_derivatives k w z t).2
  have hp := he.mul hc
  have ha := hp.const_add base
  have hf : (fun s : ℝ => temperature base a k w s t) =
      (fun s : ℝ => base+((fun q : ℝ => a*Real.exp (-(k*q)))*(fun q : ℝ => Real.cos (w*t-k*q))) s) := by
    funext s; rfl
  rw [hf]
  convert ha using 1 <;> first | rfl | (unfold spatialFirst; ring)

theorem spatial_first_derivative (a k w z t : ℝ) :
    HasDerivAt (fun s : ℝ => spatialFirst a k w s t) (spatialSecond a k w z t) z := by
  have he := (decay_derivative k z).const_mul (a*k)
  have hs := (phase_derivatives k w z t).1
  have hc := (phase_derivatives k w z t).2
  have hp := he.mul (hs.sub hc)
  have hf : (fun s : ℝ => spatialFirst a k w s t)=
      (fun s : ℝ => a*k*Real.exp (-(k*s)))*((fun s : ℝ => Real.sin (w*t-k*s))-(fun s : ℝ => Real.cos (w*t-k*s))) := by
    funext s; rfl
  rw [hf]
  convert hp using 1 <;> first | rfl | (unfold spatialSecond; ring)

theorem heat_equation (a k w z t alpha : ℝ) (h : w=2*alpha*k^2) :
    temporalFirst a k w z t=alpha*spatialSecond a k w z t := by rw [h]; unfold temporalFirst spatialSecond; ring

theorem envelope (base a k w z t : ℝ) :
    |temperature base a k w z t-base|≤|a|*Real.exp (-(k*z)) := by
  unfold temperature
  rw [show base+a*Real.exp (-(k*z))*Real.cos (w*t-k*z)-base=a*Real.exp (-(k*z))*Real.cos (w*t-k*z) by ring,
    abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    (mul_nonneg (abs_nonneg a) (Real.exp_pos _).le)

end AxiomGeo.ThermalHarmonic
