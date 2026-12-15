import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.BlochRotation

/-- Homogeneous field along the longitudinal axis, no relaxation or driving
pulse. Signed angular frequency encodes the precession convention. -/
def mx (a b w t : ℝ) : ℝ := a*Real.cos (w*t)-b*Real.sin (w*t)
def my (a b w t : ℝ) : ℝ := a*Real.sin (w*t)+b*Real.cos (w*t)

theorem initial_x (a b w : ℝ) : mx a b w 0=a := by simp [mx]

theorem initial_y (a b w : ℝ) : my a b w 0=b := by simp [my]

theorem sin_derivative (w t : ℝ) : HasDerivAt (fun s : ℝ => Real.sin (w*s)) (Real.cos (w*t)*w) t := by
  have hw : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  change HasDerivAt (Real.sin ∘ fun s : ℝ => w*s) (Real.cos (w*t)*w) t
  exact (Real.hasDerivAt_sin (w*t)).comp t hw

theorem cos_derivative (w t : ℝ) : HasDerivAt (fun s : ℝ => Real.cos (w*s)) (-Real.sin (w*t)*w) t := by
  have hw : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  change HasDerivAt (Real.cos ∘ fun s : ℝ => w*s) (-Real.sin (w*t)*w) t
  exact (Real.hasDerivAt_cos (w*t)).comp t hw

theorem x_equation (a b w t : ℝ) : HasDerivAt (mx a b w) (-w*my a b w t) t := by
  have h := ((cos_derivative w t).const_mul a).sub ((sin_derivative w t).const_mul b)
  have hf : mx a b w=(fun s : ℝ => a*Real.cos (w*s))-(fun s : ℝ => b*Real.sin (w*s)) := by funext s; rfl
  have hd : -w*my a b w t=a*(-Real.sin (w*t)*w)-b*(Real.cos (w*t)*w) := by unfold my; ring
  rw [hf,hd]
  exact h

theorem y_equation (a b w t : ℝ) : HasDerivAt (my a b w) (w*mx a b w t) t := by
  have h := ((sin_derivative w t).const_mul a).add ((cos_derivative w t).const_mul b)
  have hf : my a b w=(fun s : ℝ => a*Real.sin (w*s))+(fun s : ℝ => b*Real.cos (w*s)) := by funext s; rfl
  have hd : w*mx a b w t=a*(Real.cos (w*t)*w)+b*(-Real.sin (w*t)*w) := by unfold mx; ring
  rw [hf,hd]
  exact h

theorem transverse_norm (a b w t : ℝ) : (mx a b w t)^2+(my a b w t)^2=a^2+b^2 := by
  unfold mx my
  calc
    (a*Real.cos (w*t)-b*Real.sin (w*t))^2+(a*Real.sin (w*t)+b*Real.cos (w*t))^2=
        (a^2+b^2)*(Real.sin (w*t)^2+Real.cos (w*t)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem zero_frequency (a b t : ℝ) : mx a b 0 t=a ∧ my a b 0 t=b := by simp [mx,my]

theorem rotation_composition (a b w s t : ℝ) :
    mx (mx a b w s) (my a b w s) w t=mx a b w (s+t) ∧
    my (mx a b w s) (my a b w s) w t=my a b w (s+t) := by
  unfold mx my
  rw [mul_add,Real.sin_add,Real.cos_add]
  constructor <;> ring

end AxiomGeo.BlochRotation
