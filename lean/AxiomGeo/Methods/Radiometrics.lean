import Mathlib

set_option autoImplicit false

noncomputable section

namespace AxiomGeo.Radiometrics

/-- Expected population/activity under a single constant-rate decay law.
For physical decay use initial >= 0, rate >= 0, time >= 0. -/
noncomputable def decay (initial rate time : ℝ) : ℝ :=
  initial * Real.exp (-(rate * time))

theorem decay_at_zero (initial rate : ℝ) : decay initial rate 0 = initial := by
  simp [decay]

theorem decay_nonnegative (initial rate time : ℝ) (h : 0 ≤ initial) :
    0 ≤ decay initial rate time := by
  exact mul_nonneg h (Real.exp_pos _).le

theorem decay_composition (initial rate t s : ℝ) :
    decay (decay initial rate t) rate s = decay initial rate (t + s) := by
  simp only [decay]
  rw [show -(rate * (t + s)) = -(rate * t) + -(rate * s) by ring, Real.exp_add]
  ring

/-- Expected count for a constant-rate ideal detector, before dead-time or pile-up.
This is a mean model, not yet a formal Poisson observation law. -/
def countMean (liveTime signalRate backgroundRate : ℝ) : ℝ :=
  liveTime * (signalRate + backgroundRate)

theorem count_mean_nonnegative (liveTime signalRate backgroundRate : ℝ)
    (ht : 0 ≤ liveTime) (hs : 0 ≤ signalRate) (hb : 0 ≤ backgroundRate) :
    0 ≤ countMean liveTime signalRate backgroundRate :=
  mul_nonneg ht (add_nonneg hs hb)

theorem count_mean_additive_time (t s signalRate backgroundRate : ℝ) :
    countMean (t + s) signalRate backgroundRate =
      countMean t signalRate backgroundRate + countMean s signalRate backgroundRate := by
  unfold countMean
  ring

end AxiomGeo.Radiometrics
