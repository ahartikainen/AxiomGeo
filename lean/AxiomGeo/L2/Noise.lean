import AxiomGeo.L2.Calibration
import AxiomGeo.L2.Inverse

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Noise

/-- Independent scalar Gaussian observation, up to additive terms that do not
vary with the mean. Precision is strictly positive in the physical model. -/
def gaussianLoss (precision observation mean : ℝ) : ℝ :=
  precision * (observation - mean)^2 / 2

theorem gaussian_nonnegative (w y m : ℝ) (hw : 0 ≤ w) : 0 ≤ gaussianLoss w y m := by
  unfold gaussianLoss
  positivity

theorem gaussian_at_mean (w y : ℝ) : gaussianLoss w y y = 0 := by
  simp [gaussianLoss]

theorem gaussian_minimum (w y m : ℝ) (hw : 0 ≤ w) :
    gaussianLoss w y y ≤ gaussianLoss w y m := by
  rw [gaussian_at_mean]
  exact gaussian_nonnegative w y m hw

theorem gaussian_unique_minimum (w y m : ℝ) (hw : 0 < w)
    (h : gaussianLoss w y m = 0) : m = y := by
  unfold gaussianLoss at h
  have hz : w * (y - m)^2 = 0 := by linarith
  have hs : (y - m)^2 = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hw)
  rw [pow_two] at hs
  have hd : y - m = 0 := (mul_eq_zero.mp hs).elim id id
  linarith

theorem gaussian_scale_invariant (w y m s : ℝ) (hs : s ≠ 0) :
    gaussianLoss (w / s^2) (s*y) (s*m) = gaussianLoss w y m := by
  unfold gaussianLoss
  field_simp [hs] <;> ring

theorem gaussian_affine_invariant (w y m s b : ℝ) (hs : s ≠ 0) :
    gaussianLoss (w / s^2) (s*y+b) (s*m+b) = gaussianLoss w y m := by
  unfold gaussianLoss
  field_simp [hs] <;> ring

/-- Variance of the sum of two random variables, expressed in terms of their
second central moments. Covariance is not silently discarded. -/
def sumVariance (va vb cov : ℝ) : ℝ := va + vb + 2*cov

def differenceVariance (va vb cov : ℝ) : ℝ := va + vb - 2*cov

theorem difference_variance_shared (v : ℝ) : differenceVariance v v v = 0 := by
  unfold differenceVariance
  ring

theorem difference_variance_independent (va vb : ℝ) :
    differenceVariance va vb 0 = va + vb := by simp [differenceVariance]

theorem scaled_variance_nonnegative (gain variance : ℝ) (hv : 0 ≤ variance) :
    0 ≤ gain^2 * variance := mul_nonneg (sq_nonneg _) hv

theorem variance_correction_roundtrip (gain variance : ℝ) (hg : gain ≠ 0) :
    (gain^2 * variance) / gain^2 = variance := by
  field_simp [hg] <;> ring

/-- Exact probability mass of an ideal Poisson count with nonnegative mean.
The normalizing series and probabilistic moments are separate obligations. -/
def poissonMass (mean : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-mean) * mean^k / (Nat.factorial k : ℝ)

theorem poisson_mass_nonnegative (mean : ℝ) (k : ℕ) (hm : 0 ≤ mean) :
    0 ≤ poissonMass mean k := by
  unfold poissonMass
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hm _)) (Nat.cast_nonneg _)

theorem poisson_mass_zero_count (mean : ℝ) : poissonMass mean 0 = Real.exp (-mean) := by
  simp [poissonMass]

theorem poisson_mass_zero_mean_zero : poissonMass 0 0 = 1 := by
  simp [poissonMass]

theorem poisson_mass_zero_mean_succ (k : ℕ) : poissonMass 0 (k+1) = 0 := by
  simp [poissonMass, pow_succ]

theorem poisson_mass_recurrence (mean : ℝ) (k : ℕ) :
    poissonMass mean (k+1) * ((k:ℝ)+1) = poissonMass mean k * mean := by
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  simp only [poissonMass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hf, hk] <;> ring

theorem poisson_mean_identifiable (a b : ℝ) (h : poissonMass a 0 = poissonMass b 0) : a = b := by
  rw [poisson_mass_zero_count, poisson_mass_zero_count] at h
  have hneg : -a = -b := by simpa only [Real.log_exp] using congrArg Real.log h
  linarith

/-- Mean-dependent negative log likelihood for positive expected count.
The omitted log-factorial is constant in the model. Zero means use the
mass function, not this positive-domain objective. -/
def poissonLoss (mean : ℝ) (k : ℕ) : ℝ := mean - (k:ℝ)*Real.log mean

theorem poisson_zero_count_loss (mean : ℝ) : poissonLoss mean 0 = mean := by
  simp [poissonLoss]

theorem poisson_loss_sum (mean : ℝ) (a b : ℕ) :
    poissonLoss mean a + poissonLoss mean b = poissonLoss mean (a+b) + mean := by
  simp only [poissonLoss, Nat.cast_add]
  ring

/-- Two readings at independent exposures with a shared constant total rate.
Counts can be pooled for the rate objective; the discarded term is independent
of the rate. Both exposures and rate must be positive. -/
theorem poisson_exposure_pool (t s rate : ℝ) (a b : ℕ)
    (ht : 0 < t) (hs : 0 < s) (hr : 0 < rate) :
    poissonLoss (t*rate) a + poissonLoss (s*rate) b =
      (t+s)*rate - ((a:ℝ)+(b:ℝ))*Real.log rate -
      (a:ℝ)*Real.log t - (b:ℝ)*Real.log s := by
  unfold poissonLoss
  rw [Real.log_mul (ne_of_gt ht) (ne_of_gt hr), Real.log_mul (ne_of_gt hs) (ne_of_gt hr)]
  ring

end AxiomGeo.Noise
