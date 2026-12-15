import AxiomGeo.L2.GPR
import AxiomGeo.L2.Magnetics

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.EMWaves

/-- Homogeneous, isotropic, lossless medium. The fields below are transverse
plane waves, depending on one spatial coordinate and time. -/
def waveSpeed (mu eps : ℝ) : ℝ := (Real.sqrt (mu*eps))⁻¹

def impedance (mu eps : ℝ) : ℝ := mu*waveSpeed mu eps

theorem wave_speed_positive (mu eps : ℝ) (hm : 0 < mu) (he : 0 < eps) :
    0 < waveSpeed mu eps := inv_pos.mpr (Real.sqrt_pos.2 (mul_pos hm he))

theorem impedance_positive (mu eps : ℝ) (hm : 0 < mu) (he : 0 < eps) :
    0 < impedance mu eps := mul_pos hm (wave_speed_positive mu eps hm he)

theorem dispersion_relation (mu eps : ℝ) (hm : 0 < mu) (he : 0 < eps) :
    mu*eps*(waveSpeed mu eps)^2 = 1 := by
  have hs : 0 < Real.sqrt (mu*eps) := Real.sqrt_pos.2 (mul_pos hm he)
  unfold waveSpeed
  calc
    _ = (Real.sqrt (mu*eps))^2 * ((Real.sqrt (mu*eps))⁻¹)^2 := by
      rw [Real.sq_sqrt (mul_pos hm he).le]
    _ = _ := by field_simp [ne_of_gt hs] <;> ring

theorem impedance_relation (mu eps : ℝ) (hm : 0 < mu) (he : 0 < eps) :
    eps*waveSpeed mu eps*impedance mu eps = 1 := by
  unfold impedance
  calc
    _ = mu*eps*(waveSpeed mu eps)^2 := by ring
    _ = _ := dispersion_relation mu eps hm he

/-- The forward electric field has arbitrary differentiable waveform F.
The magnetic field is H = E/Z (not B = E/Z). -/
def electric (F : ℝ → ℝ) (v z t : ℝ) : ℝ := F (t-z/v)

def magnetic (F : ℝ → ℝ) (v Z z t : ℝ) : ℝ := electric F v z t / Z

theorem electric_time_derivative (F : ℝ → ℝ) (v z t d : ℝ)
    (hf : HasDerivAt F d (t-z/v)) :
    HasDerivAt (electric F v z) d t := by
  have ha : HasDerivAt (fun s : ℝ => s-z/v) 1 t := (hasDerivAt_id' t).sub_const _
  have hfun : electric F v z = F ∘ (fun s : ℝ => s-z/v) := by
    funext s
    rfl
  have hc := hf.comp t ha
  rw [mul_one] at hc
  rw [hfun]
  exact hc

theorem electric_space_derivative (F : ℝ → ℝ) (v z t d : ℝ)
    (hf : HasDerivAt F d (t-z/v)) :
    HasDerivAt (fun x : ℝ => electric F v x t) (-d/v) z := by
  have ha : HasDerivAt (fun x : ℝ => t-x/v) (-(1/v)) z :=
    ((hasDerivAt_id' z).div_const v).const_sub t
  have hfun : (fun x : ℝ => electric F v x t) = F ∘ (fun x : ℝ => t-x/v) := by
    funext x
    rfl
  have hd : -d/v = d * -(1/v) := by ring
  rw [hfun, hd]
  exact hf.comp z ha

theorem magnetic_time_derivative (F : ℝ → ℝ) (v Z z t d : ℝ)
    (hf : HasDerivAt F d (t-z/v)) :
    HasDerivAt (magnetic F v Z z) (d/Z) t :=
  (electric_time_derivative F v z t d hf).div_const Z

theorem magnetic_space_derivative (F : ℝ → ℝ) (v Z z t d : ℝ)
    (hf : HasDerivAt F d (t-z/v)) :
    HasDerivAt (fun x : ℝ => magnetic F v Z x t) ((-d/v)/Z) z :=
  (electric_space_derivative F v z t d hf).div_const Z

/-- Reduced Faraday and Ampere-Maxwell equations for a forward plane wave:
E_z = -mu H_t, H_z = -eps E_t. This establishes the PDE identities by actual
partial derivatives, not a discretized wave solver or a general 3D Maxwell law. -/
theorem faraday_plane_wave (F : ℝ → ℝ) (mu eps z t d : ℝ)
    (hm : 0 < mu) (he : 0 < eps) (hf : HasDerivAt F d (t-z/waveSpeed mu eps)) :
    deriv (fun x => electric F (waveSpeed mu eps) x t) z =
      -mu * deriv (magnetic F (waveSpeed mu eps) (impedance mu eps) z) t := by
  rw [(electric_space_derivative F _ z t d hf).deriv,
      (magnetic_time_derivative F _ _ z t d hf).deriv]
  unfold impedance
  field_simp [ne_of_gt hm, ne_of_gt (wave_speed_positive mu eps hm he)] <;> ring

theorem ampere_plane_wave (F : ℝ → ℝ) (mu eps z t d : ℝ)
    (hm : 0 < mu) (he : 0 < eps) (hf : HasDerivAt F d (t-z/waveSpeed mu eps)) :
    deriv (fun x => magnetic F (waveSpeed mu eps) (impedance mu eps) x t) z =
      -eps * deriv (electric F (waveSpeed mu eps) z) t := by
  rw [(magnetic_space_derivative F _ _ z t d hf).deriv,
      (electric_time_derivative F _ z t d hf).deriv]
  have hv := ne_of_gt (wave_speed_positive mu eps hm he)
  have hZ := ne_of_gt (impedance_positive mu eps hm he)
  have h := impedance_relation mu eps hm he
  field_simp [hv, hZ]
  nlinarith only [congrArg (fun x : ℝ => -d*x) h]

/-- Normal-incidence electric-field amplitude coefficients at a lossless
interface. Both impedances are positive. Backward H has opposite sign. -/
def reflection (Z1 Z2 : ℝ) : ℝ := (Z2-Z1)/(Z2+Z1)

def transmission (Z1 Z2 : ℝ) : ℝ := 2*Z2/(Z2+Z1)

theorem electric_continuity (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    1+reflection Z1 Z2 = transmission Z1 Z2 := by
  unfold reflection transmission
  field_simp [ne_of_gt (add_pos h2 h1)] <;> ring

theorem magnetic_continuity (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    (1-reflection Z1 Z2)/Z1 = transmission Z1 Z2/Z2 := by
  unfold reflection transmission
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt (add_pos h2 h1)] <;> ring

theorem interface_coefficients_unique (Z1 Z2 r t : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2)
    (hE : 1+r=t) (hH : (1-r)/Z1=t/Z2) :
    r=reflection Z1 Z2 ∧ t=transmission Z1 Z2 := by
  have hh : (1-r)*Z2=t*Z1 := (div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)).mp hH
  have hr : r=reflection Z1 Z2 := by
    unfold reflection
    apply (eq_div_iff (ne_of_gt (add_pos h2 h1))).2
    rw [← hE] at hh
    nlinarith only [hh]
  refine ⟨hr, ?_⟩
  rw [← hE, hr, electric_continuity Z1 Z2 h1 h2]

theorem power_conservation (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    (reflection Z1 Z2)^2 + (Z1/Z2)*(transmission Z1 Z2)^2 = 1 := by
  unfold reflection transmission
  field_simp [ne_of_gt h2, ne_of_gt (add_pos h2 h1)] <;> ring

theorem matched_interface (Z : ℝ) (hZ : 0 < Z) :
    reflection Z Z = 0 ∧ transmission Z Z = 1 := by
  have hn : Z+Z ≠ 0 := ne_of_gt (add_pos hZ hZ)
  constructor
  · simp [reflection]
  · unfold transmission
    field_simp [hn] <;> ring

/-- Travel-time shift along the plane wave characteristic. This links the
lossless wave solution to the ideal zero-offset radar time model. -/
theorem propagation_delay (F : ℝ → ℝ) (v z t : ℝ) :
    electric F v z (t+z/v) = F t := by
  unfold electric
  congr 1
  ring

theorem gpr_round_trip (mu eps depth timeZero : ℝ) (hm : 0 < mu) (he : 0 < eps) :
    GPR.arrival (waveSpeed mu eps) depth timeZero =
      2*depth*Real.sqrt (mu*eps)+timeZero := by
  unfold GPR.arrival waveSpeed
  rw [div_inv_eq_mul]

/-- Axial scalar magnetic potential of a point dipole, given the ideal
point-dipole potential kernel. Its negative derivative gives the axial field. -/
def axialPotential (mu moment r : ℝ) : ℝ := mu*moment/(4*Real.pi) * (r^2)⁻¹

theorem axial_dipole_gradient (mu moment r : ℝ) (hr : 0 < r) :
    HasDerivAt (axialPotential mu moment) (-Magnetics.axialField mu moment r) r := by
  have hpow : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    convert (hasDerivAt_id' r).pow 2 using 1 <;> simp
  unfold axialPotential Magnetics.axialField
  convert (hpow.inv (pow_ne_zero 2 (ne_of_gt hr))).const_mul (mu*moment/(4*Real.pi)) using 1
  field_simp [ne_of_gt hr, ne_of_gt Real.pi_pos] <;> ring

end AxiomGeo.EMWaves
