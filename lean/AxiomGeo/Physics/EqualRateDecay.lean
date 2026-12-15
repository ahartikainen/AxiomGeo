import AxiomGeo.Physics.DecayChain

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.EqualRateDecay

/-- The equal-rate parent/daughter limit, which is not obtained by dividing
by the vanishing rate difference in the distinct-rate formula. -/
def daughter (p0 d0 l t : ℝ) : ℝ := (d0+l*p0*t)*Real.exp (-(l*t))

theorem daughter_initial (p0 d0 l : ℝ) : daughter p0 d0 l 0=d0 := by simp [daughter]

theorem daughter_equation (p0 d0 l t : ℝ) :
    HasDerivAt (daughter p0 d0 l) (l*Radiometrics.decay p0 l t-l*daughter p0 d0 l t) t := by
  have h1 : HasDerivAt (fun x : ℝ => d0+l*p0*x) (l*p0) t := by
    have hl := (hasDerivAt_id' t).const_mul (l*p0)
    simpa only [mul_one] using hl.const_add d0
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(l*x))) (-l*Real.exp (-(l*t))) t := by
    simpa only [Radiometrics.decay,one_mul] using DecayProbability.decay_derivative 1 l t
  have h := h1.mul h2
  have hfun : daughter p0 d0 l=(fun x : ℝ => d0+l*p0*x)*(fun x => Real.exp (-(l*x))) := by
    funext x; rfl
  have hc : l*Radiometrics.decay p0 l t-l*daughter p0 d0 l t =
      (l*p0)*Real.exp (-(l*t))+(d0+l*p0*t)*(-l*Real.exp (-(l*t))) := by
    unfold daughter Radiometrics.decay; ring
  -- Mathlib's product derivative uses the same two terms (possibly swapped).
  rw [hc,hfun]
  convert h using 1 <;> ring

theorem daughter_nonnegative (p0 d0 l t : ℝ) (hp : 0≤p0) (hd : 0≤d0) (hl : 0≤l) (ht : 0≤t) :
    0≤daughter p0 d0 l t := by
  unfold daughter
  exact mul_nonneg (add_nonneg hd (mul_nonneg (mul_nonneg hl hp) ht)) (Real.exp_pos _).le

theorem total_equation (p0 d0 l t : ℝ) :
    HasDerivAt (fun x => Radiometrics.decay p0 l x+daughter p0 d0 l x) (-l*daughter p0 d0 l t) t := by
  have h := (DecayProbability.decay_derivative p0 l t).add (daughter_equation p0 d0 l t)
  convert h using 1 <;> first | rfl | ring

theorem no_decay_limit (p0 d0 t : ℝ) : daughter p0 d0 0 t=d0 := by simp [daughter]

theorem zero_parent (d0 l t : ℝ) : daughter 0 d0 l t=Radiometrics.decay d0 l t := by simp [daughter,Radiometrics.decay]

end AxiomGeo.EqualRateDecay
