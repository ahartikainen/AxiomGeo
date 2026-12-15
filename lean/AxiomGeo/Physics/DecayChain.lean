import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.DecayChain

/-- Parent -> daughter -> removed, with distinct constant real decay rates.
The parent decay is the existing exponential. Daughter is the analytic
particular solution with a homogeneous term; this is a population ODE,
not a model of recorded events or a general branching decay network. -/
def parent (p0 l : ℝ) : ℝ → ℝ := Radiometrics.decay p0 l

def daughter (p0 d0 l m : ℝ) (t : ℝ) : ℝ :=
  Radiometrics.decay d0 m t + l/(m-l)*(Radiometrics.decay p0 l t-Radiometrics.decay p0 m t)

def removed (p0 d0 l m t : ℝ) : ℝ := p0+d0-parent p0 l t-daughter p0 d0 l m t

theorem parent_initial (p0 l : ℝ) : parent p0 l 0 = p0 := by
  simp [parent,Radiometrics.decay]

theorem daughter_initial (p0 d0 l m : ℝ) : daughter p0 d0 l m 0 = d0 := by
  simp [daughter,Radiometrics.decay]

theorem parent_equation (p0 l t : ℝ) : HasDerivAt (parent p0 l) (-l*parent p0 l t) t :=
  DecayProbability.decay_derivative p0 l t

theorem daughter_equation (p0 d0 l m t : ℝ) (hlm : m-l ≠ 0) :
    HasDerivAt (daughter p0 d0 l m) (l*parent p0 l t-m*daughter p0 d0 l m t) t := by
  let P := Radiometrics.decay p0 l
  let Q := Radiometrics.decay p0 m
  let D := Radiometrics.decay d0 m
  have hp : HasDerivAt P (-l*P t) t := DecayProbability.decay_derivative p0 l t
  have hq : HasDerivAt Q (-m*Q t) t := DecayProbability.decay_derivative p0 m t
  have hd : HasDerivAt D (-m*D t) t := DecayProbability.decay_derivative d0 m t
  have hsub := hp.sub hq
  have hmul := hsub.const_mul (l/(m-l))
  have hadd := hd.add hmul
  have hfun : daughter p0 d0 l m = D + (fun x => l/(m-l)*(P-Q) x) := by
    funext x
    rfl
  have hcoef : l*parent p0 l t-m*daughter p0 d0 l m t =
      -m*D t + l/(m-l)*(-l*P t-(-m*Q t)) := by
    change l*P t-m*(D t+l/(m-l)*(P t-Q t)) = _
    apply (mul_left_cancel₀ hlm)
    have hc : l/(m-l)*(m-l) = l :=
      ((div_eq_iff hlm).1 (rfl : l/(m-l)=l/(m-l))).symm
    -- Keep the coefficient as a single atom until its denominator cancels.
    calc
      (m-l)*(l*P t-m*(D t+l/(m-l)*(P t-Q t))) =
          (m-l)*(l*P t-m*D t)-m*(l/(m-l)*(m-l))*(P t-Q t) := by ring
      _ = (m-l)*(-m*D t)+(l/(m-l)*(m-l))*(-l*P t-(-m*Q t)) := by rw [hc]; ring
      _ = (m-l)*(-m*D t+l/(m-l)*(-l*P t-(-m*Q t))) := by ring
  rw [hcoef,hfun]
  exact hadd

theorem population_conserved (p0 d0 l m t : ℝ) :
    parent p0 l t+daughter p0 d0 l m t+removed p0 d0 l m t=p0+d0 := by
  unfold removed
  ring

theorem removed_initial (p0 d0 l m : ℝ) : removed p0 d0 l m 0=0 := by
  unfold removed
  rw [parent_initial,daughter_initial]
  ring

end AxiomGeo.DecayChain
