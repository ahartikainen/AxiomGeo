import AxiomGeo.Methods.Radiometrics
import AxiomGeo.L2.Inverse
import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Radiometrics

theorem decay_monotone_time (initial rate t s : ℝ)
    (hi : 0 ≤ initial) (hr : 0 ≤ rate) (ht : t ≤ s) :
    decay initial rate s ≤ decay initial rate t := by
  unfold decay
  apply mul_le_mul_of_nonneg_left _ hi
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left ht hr
  linarith

theorem decay_positive (initial rate time : ℝ) (hi : 0 < initial) :
    0 < decay initial rate time := mul_pos hi (Real.exp_pos _)

theorem decay_at_most_initial (initial rate time : ℝ)
    (hi : 0 ≤ initial) (hr : 0 ≤ rate) (ht : 0 ≤ time) :
    decay initial rate time ≤ initial := by
  have h := decay_monotone_time initial rate 0 time hi hr ht
  rw [decay_at_zero] at h
  exact h

def rateFromDecay (initial observed time : ℝ) : ℝ := -Real.log (observed / initial) / time

theorem recover_rate (initial rate time : ℝ) (hi : 0 < initial) (ht : 0 < time) :
    rateFromDecay initial (decay initial rate time) time = rate := by
  unfold rateFromDecay decay
  have h : initial * Real.exp (-(rate * time)) / initial = Real.exp (-(rate * time)) := by
    field_simp [ne_of_gt hi] <;> ring
  rw [h, Real.log_exp]
  field_simp [ne_of_gt ht] <;> ring

def halfLifeRate (halfLife : ℝ) : ℝ := Real.log 2 / halfLife

theorem decay_at_half_life (initial halfLife : ℝ) (hh : 0 < halfLife) :
    decay initial (halfLifeRate halfLife) halfLife = initial / 2 := by
  unfold decay halfLifeRate
  have h : Real.log 2 / halfLife * halfLife = Real.log 2 := by
    field_simp [ne_of_gt hh] <;> ring
  rw [h, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

def signalFromMean (liveTime backgroundRate mean : ℝ) : ℝ := mean / liveTime - backgroundRate

theorem recover_signal_rate (liveTime signalRate backgroundRate : ℝ) (ht : 0 < liveTime) :
    signalFromMean liveTime backgroundRate (countMean liveTime signalRate backgroundRate) = signalRate := by
  unfold signalFromMean countMean
  field_simp [ne_of_gt ht] <;> ring

theorem mean_of_recovered_signal (liveTime backgroundRate mean : ℝ) (ht : 0 < liveTime) :
    countMean liveTime (signalFromMean liveTime backgroundRate mean) backgroundRate = mean := by
  unfold countMean signalFromMean
  field_simp [ne_of_gt ht] <;> ring

theorem zero_exposure_no_signal (signalRate backgroundRate : ℝ) :
    countMean 0 signalRate backgroundRate = 0 := by simp [countMean]

structure CountRates where
  signal : ℝ
  background : ℝ
  signal_nonnegative : 0 ≤ signal
  background_nonnegative : 0 ≤ background

def CountRates.total (m : CountRates) : ℝ := m.signal + m.background

def CountRates.predict (liveTime : ℝ) (m : CountRates) : ℝ := countMean liveTime m.signal m.background

theorem total_rate_identifiable (liveTime : ℝ) (ht : 0 < liveTime) :
    Inverse.Identifiable (CountRates.predict liveTime) CountRates.total := by
  apply Inverse.identifiable_of_recovery _ _ (fun y : ℝ => y / liveTime)
  intro m
  unfold CountRates.predict CountRates.total countMean
  field_simp [ne_of_gt ht] <;> ring

def ratesA : CountRates := ⟨4, 1, by norm_num, by norm_num⟩
def ratesB : CountRates := ⟨3, 2, by norm_num, by norm_num⟩

theorem count_rates_equivalent (liveTime : ℝ) :
    Inverse.Equivalent (CountRates.predict liveTime) ratesA ratesB := by
  change liveTime * (4 + 1) = liveTime * (3 + 2)
  ring

theorem count_signal_not_identifiable (liveTime : ℝ) :
    ¬ Inverse.Identifiable (CountRates.predict liveTime) CountRates.signal := by
  apply Inverse.not_identifiable_of_witness (CountRates.predict liveTime) CountRates.signal
    (count_rates_equivalent liveTime)
  norm_num [ratesA, ratesB]

end AxiomGeo.Radiometrics
