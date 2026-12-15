import AxiomGeo.Physics.EMWaves

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.BackwardEM
open EMWaves

/-- A reflected transverse wave is the forward formula with signed velocity
and signed E/H ratio both reversed. The two reduced Maxwell equations still
hold. This accounts for the opposite magnetic-field sign of a reflected wave. -/
def electricBack (F : ℝ → ℝ) (v z t : ℝ) : ℝ := electric F (-v) z t

def magneticBack (F : ℝ → ℝ) (v Z z t : ℝ) : ℝ := magnetic F (-v) (-Z) z t

theorem backward_phase (F : ℝ → ℝ) (v z t : ℝ) :
    electricBack F v z t = F (t+z/v) := by
  unfold electricBack electric
  rw [div_neg, sub_neg_eq_add]

theorem backward_impedance_sign (F : ℝ → ℝ) (v Z z t : ℝ) :
    magneticBack F v Z z t = -(electricBack F v z t/Z) := by
  unfold magneticBack magnetic electricBack
  rw [div_neg]

theorem electric_time (F : ℝ → ℝ) (v z t d : ℝ)
    (hf : HasDerivAt F d (t-z/(-v))) : HasDerivAt (electricBack F v z) d t :=
  electric_time_derivative F (-v) z t d hf

theorem electric_space (F : ℝ → ℝ) (v z t d : ℝ)
    (hf : HasDerivAt F d (t-z/(-v))) : HasDerivAt (fun x => electricBack F v x t) (d/v) z := by
  have h := electric_space_derivative F (-v) z t d hf
  have he : -d/(-v) = d/v := by simp only [div_neg, neg_div, neg_neg]
  rw [he] at h
  exact h

theorem magnetic_time (F : ℝ → ℝ) (v Z z t d : ℝ)
    (hf : HasDerivAt F d (t-z/(-v))) : HasDerivAt (magneticBack F v Z z) (-(d/Z)) t := by
  have h := magnetic_time_derivative F (-v) (-Z) z t d hf
  rw [div_neg] at h
  exact h

theorem magnetic_space (F : ℝ → ℝ) (v Z z t d : ℝ)
    (hf : HasDerivAt F d (t-z/(-v))) : HasDerivAt (fun x => magneticBack F v Z x t) (-(d/v/Z)) z := by
  have h := magnetic_space_derivative F (-v) (-Z) z t d hf
  have he : (-d/(-v))/(-Z) = -(d/v/Z) := by simp only [div_neg, neg_div, neg_neg]
  rw [he] at h
  exact h

theorem faraday_backward (F : ℝ → ℝ) (mu eps z t d : ℝ)
    (hm : 0 < mu) (he : 0 < eps) (hf : HasDerivAt F d (t-z/(-waveSpeed mu eps))) :
    deriv (fun x => electricBack F (waveSpeed mu eps) x t) z =
      -mu * deriv (magneticBack F (waveSpeed mu eps) (impedance mu eps) z) t := by
  rw [(electric_space F _ z t d hf).deriv, (magnetic_time F _ _ z t d hf).deriv]
  unfold impedance
  field_simp [ne_of_gt hm, ne_of_gt (wave_speed_positive mu eps hm he)] <;> ring

theorem ampere_backward (F : ℝ → ℝ) (mu eps z t d : ℝ)
    (hm : 0 < mu) (he : 0 < eps) (hf : HasDerivAt F d (t-z/(-waveSpeed mu eps))) :
    deriv (fun x => magneticBack F (waveSpeed mu eps) (impedance mu eps) x t) z =
      -eps * deriv (electricBack F (waveSpeed mu eps) z) t := by
  rw [(magnetic_space F _ _ z t d hf).deriv, (electric_time F _ z t d hf).deriv]
  have hv := ne_of_gt (wave_speed_positive mu eps hm he)
  have hZ := ne_of_gt (impedance_positive mu eps hm he)
  have h := impedance_relation mu eps hm he
  field_simp [hv,hZ]
  nlinarith only [congrArg (fun x : ℝ => -d*x) h]

end AxiomGeo.BackwardEM
