import AxiomGeo.L2.Radiometrics
import AxiomGeo.L2.Noise

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.DecayProbability

/-- The constant-rate exponential solves the decay differential equation.
The equation is defined on the real line for the uniqueness theorem, with
physical predictions restricted to nonnegative time and population. -/
theorem decay_derivative (initial rate t : ℝ) :
    HasDerivAt (Radiometrics.decay initial rate)
      (-rate * Radiometrics.decay initial rate t) t := by
  have hlin : HasDerivAt (fun x : ℝ => -(rate*x)) (-rate) t := by
    simpa only [neg_mul, mul_one] using (hasDerivAt_id' t).const_mul (-rate)
  have houter : HasDerivAt Real.exp (Real.exp (-(rate*t))) (-(rate*t)) :=
    Real.hasDerivAt_exp _
  have hc := houter.comp t hlin
  have hcompose : (fun x : ℝ => Real.exp (-(rate*x))) =
      Real.exp ∘ (fun x : ℝ => -(rate*x)) := by
    funext x
    rfl
  have he : HasDerivAt (fun x : ℝ => Real.exp (-(rate*x)))
      (Real.exp (-(rate*t)) * -rate) t := by
    rw [hcompose]
    exact hc
  have hfun : Radiometrics.decay initial rate =
      (fun x : ℝ => initial * Real.exp (-(rate*x))) := by
    funext x
    rfl
  have hd : -rate * Radiometrics.decay initial rate t =
      initial * (Real.exp (-(rate*t)) * -rate) := by
    unfold Radiometrics.decay
    ring
  rw [hd, hfun]
  exact he.const_mul initial

theorem decay_ode (initial rate t : ℝ) :
    deriv (Radiometrics.decay initial rate) t =
      -rate * Radiometrics.decay initial rate t :=
  (decay_derivative initial rate t).deriv

/-- The integrating factor turns the specified differential equation into a
function with derivative zero everywhere. -/
theorem integrating_factor_derivative (f : ℝ → ℝ) (rate t : ℝ)
    (hf : HasDerivAt f (-rate*f t) t) :
    HasDerivAt (fun x : ℝ => f x * Real.exp (rate*x)) 0 t := by
  have hlin : HasDerivAt (fun x : ℝ => rate*x) rate t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul rate
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (rate*x))
      (Real.exp (rate*t)*rate) t := (Real.hasDerivAt_exp (rate*t)).comp t hlin
  convert hf.mul hexp using 1
  ring

theorem decay_solution_unique (f : ℝ → ℝ) (initial rate : ℝ)
    (h0 : f 0 = initial) (hf : ∀ t : ℝ, HasDerivAt f (-rate*f t) t) :
    f = Radiometrics.decay initial rate := by
  let g : ℝ → ℝ := fun t => f t*Real.exp (rate*t)
  have hg (t : ℝ) : HasDerivAt g 0 t := integrating_factor_derivative f rate t (hf t)
  have hdiff : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hzero : ∀ t : ℝ, deriv g t = 0 := fun t => (hg t).deriv
  funext t
  have hc := is_const_of_deriv_eq_zero hdiff hzero t 0
  change f t*Real.exp (rate*t) = f 0*Real.exp (rate*0) at hc
  simp only [mul_zero, Real.exp_zero, mul_one, h0] at hc
  unfold Radiometrics.decay
  rw [Real.exp_neg]
  calc
    f t = (f t*Real.exp (rate*t))*(Real.exp (rate*t))⁻¹ := by
      field_simp [Real.exp_ne_zero]
    _ = _ := by rw [hc]

/-- Cumulative removed population, not a random count or detector efficiency
model. This is a conservative primitive for the instantaneous activity. -/
def removed (initial rate t : ℝ) : ℝ := initial-Radiometrics.decay initial rate t

theorem removed_at_zero (initial rate : ℝ) : removed initial rate 0 = 0 := by
  simp [removed, Radiometrics.decay]

theorem removed_derivative (initial rate t : ℝ) :
    HasDerivAt (removed initial rate) (rate*Radiometrics.decay initial rate t) t := by
  unfold removed
  convert (decay_derivative initial rate t).const_sub initial using 1
  ring

theorem population_balance (initial rate t : ℝ) :
    Radiometrics.decay initial rate t + removed initial rate t = initial := by
  unfold removed
  ring

/-- Narrow-beam, homogeneous attenuation, without build-up/scattering.
Here rate is the linear attenuation coefficient and t is path length. -/
def transmitted (incident attenuation length : ℝ) : ℝ :=
  Radiometrics.decay incident attenuation length

theorem attenuation_ode (incident attenuation length : ℝ) :
    HasDerivAt (transmitted incident attenuation)
      (-attenuation*transmitted incident attenuation length) length :=
  decay_derivative incident attenuation length

theorem attenuation_layers (incident a b x y : ℝ) :
    transmitted (transmitted incident a x) b y =
      incident*Real.exp (-(a*x+b*y)) := by
  unfold transmitted Radiometrics.decay
  rw [show -(a*x+b*y) = -(a*x)+ -(b*y) by ring, Real.exp_add]
  ring

theorem attenuation_passive (incident attenuation length : ℝ)
    (hi : 0 ≤ incident) (ha : 0 ≤ attenuation) (hl : 0 ≤ length) :
    transmitted incident attenuation length ≤ incident := by
  unfold transmitted Radiometrics.decay
  have harg : -(attenuation*length) ≤ 0 := neg_nonpos.mpr (mul_nonneg ha hl)
  have hexp : Real.exp (-(attenuation*length)) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr harg
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hi

/-- The exponential series proves normalization, not merely a finite partial
sum close to one. For probability semantics the mean must be nonnegative. -/
theorem poisson_has_sum_one (mean : ℝ) : HasSum (Noise.poissonMass mean) 1 := by
  have hs : HasSum (fun n : ℕ => mean^n / (Nat.factorial n : ℝ)) (Real.exp mean) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp mean
  have hp := hs.mul_left (Real.exp (-mean))
  have hfun : (fun n : ℕ => Real.exp (-mean) * (mean^n / (Nat.factorial n : ℝ))) =
      Noise.poissonMass mean := by
    funext n
    simp only [Noise.poissonMass, mul_div_assoc]
  rw [hfun, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hp
  exact hp

theorem poisson_normalized (mean : ℝ) : (∑' n : ℕ, Noise.poissonMass mean n) = 1 :=
  (poisson_has_sum_one mean).tsum_eq

theorem poisson_valid_mass (mean : ℝ) (hm : 0 ≤ mean) :
    (∀ n : ℕ, 0 ≤ Noise.poissonMass mean n) ∧ HasSum (Noise.poissonMass mean) 1 :=
  ⟨fun n => Noise.poisson_mass_nonnegative mean n hm, poisson_has_sum_one mean⟩

/-- First raw moment from the count recurrence and an exact shift of the
infinite series. This does not depend on a truncated numerical calculation. -/
theorem poisson_first_moment_has_sum (mean : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)*Noise.poissonMass mean n) mean := by
  have hs : HasSum (fun n : ℕ => Noise.poissonMass mean n * mean) mean := by
    simpa only [one_mul] using (poisson_has_sum_one mean).mul_right mean
  have he : (fun n : ℕ => ((n+1 : ℕ):ℝ)*Noise.poissonMass mean (n+1)) =
      (fun n : ℕ => Noise.poissonMass mean n * mean) := by
    funext n
    push_cast
    rw [mul_comm ((n:ℝ)+1)]
    exact Noise.poisson_mass_recurrence mean n
  rw [← he] at hs
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => (n:ℝ)*Noise.poissonMass mean n) 1).1 hs
  simpa using h

theorem poisson_first_moment (mean : ℝ) :
    (∑' n : ℕ, (n:ℝ)*Noise.poissonMass mean n) = mean :=
  (poisson_first_moment_has_sum mean).tsum_eq

end AxiomGeo.DecayProbability
