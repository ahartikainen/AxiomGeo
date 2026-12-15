import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.DetectorResponse

/-- Ideal nonparalyzable dead-time mean-rate model. This does not claim that
recorded counts remain Poisson or model pile-up/spectral distortion. -/
def recorded (tau rate : ℝ) : ℝ := rate/(1+tau*rate)

def corrected (tau measured : ℝ) : ℝ := measured/(1-tau*measured)

theorem denominator_positive (tau rate : ℝ) (ht : 0 ≤ tau) (hr : 0 ≤ rate) :
    0 < 1+tau*rate := by linarith [mul_nonneg ht hr]

theorem recorded_nonnegative (tau rate : ℝ) (ht : 0 ≤ tau) (hr : 0 ≤ rate) :
    0 ≤ recorded tau rate := div_nonneg hr (denominator_positive tau rate ht hr).le

theorem recorded_at_most_rate (tau rate : ℝ) (ht : 0 ≤ tau) (hr : 0 ≤ rate) :
    recorded tau rate ≤ rate := by
  unfold recorded
  apply (div_le_iff₀ (denominator_positive tau rate ht hr)).2
  nlinarith [mul_nonneg hr (mul_nonneg ht hr)]

theorem below_saturation (tau rate : ℝ) (ht : 0 ≤ tau) (hr : 0 ≤ rate) :
    tau*recorded tau rate < 1 := by
  unfold recorded
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (denominator_positive tau rate ht hr)).2
  linarith

theorem corrected_roundtrip (tau rate : ℝ) (ht : 0 ≤ tau) (hr : 0 ≤ rate) :
    corrected tau (recorded tau rate) = rate := by
  have hn := ne_of_gt (denominator_positive tau rate ht hr)
  have hc : 1-tau*recorded tau rate ≠ 0 := by
    have hb := below_saturation tau rate ht hr
    exact ne_of_gt (sub_pos.mpr hb)
  have hprod : recorded tau rate*(1+tau*rate) = rate := by
    exact ((div_eq_iff hn).1 (show rate/(1+tau*rate) = recorded tau rate from rfl)).symm
  unfold corrected
  apply (div_eq_iff hc).2
  nlinarith only [hprod]

theorem recorded_injective (tau a b : ℝ) (ht : 0 ≤ tau) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : recorded tau a = recorded tau b) : a = b := by
  have h' := congrArg (corrected tau) h
  rw [corrected_roundtrip tau a ht ha, corrected_roundtrip tau b ht hb] at h'
  exact h'

theorem correction_difference (tau a b : ℝ) (ha : 1-tau*a ≠ 0) (hb : 1-tau*b ≠ 0) :
    corrected tau a-corrected tau b = (a-b)/((1-tau*a)*(1-tau*b)) := by
  have hpa : corrected tau a*(1-tau*a) = a :=
    ((div_eq_iff ha).1 (show a/(1-tau*a) = corrected tau a from rfl)).symm
  have hpb : corrected tau b*(1-tau*b) = b :=
    ((div_eq_iff hb).1 (show b/(1-tau*b) = corrected tau b from rfl)).symm
  apply (eq_div_iff (mul_ne_zero ha hb)).2
  calc
    (corrected tau a-corrected tau b)*((1-tau*a)*(1-tau*b)) =
        (corrected tau a*(1-tau*a))*(1-tau*b) -
          (corrected tau b*(1-tau*b))*(1-tau*a) := by ring
    _ = a*(1-tau*b)-b*(1-tau*a) := by rw [hpa,hpb]
    _ = a-b := by ring

theorem correction_amplifies_error (tau a b : ℝ) (ht : 0 ≤ tau) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsa : tau*a < 1) (hsb : tau*b < 1) : |a-b| ≤ |corrected tau a-corrected tau b| := by
  have hpa : 0 < 1-tau*a := sub_pos.mpr hsa
  have hpb : 0 < 1-tau*b := sub_pos.mpr hsb
  have hp := mul_pos hpa hpb
  rw [correction_difference tau a b (ne_of_gt hpa) (ne_of_gt hpb), abs_div, abs_of_pos hp]
  apply (le_div_iff₀ hp).2
  have h1 : 1-tau*a ≤ 1 := by linarith [mul_nonneg ht ha]
  have h2 : 1-tau*b ≤ 1 := by linarith [mul_nonneg ht hb]
  have hprod : (1-tau*a)*(1-tau*b) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul h1 h2 hpb.le (by norm_num : (0:ℝ) ≤ 1)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (abs_nonneg (a-b))

end AxiomGeo.DetectorResponse
