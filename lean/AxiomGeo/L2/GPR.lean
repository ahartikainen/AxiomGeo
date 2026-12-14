import AxiomGeo.Methods.GPR
import AxiomGeo.L2.Inverse
import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.GPR

/-- Two-way zero-offset model with fixed known speed and timing offset. -/
theorem arrival_injective (speed timeZero : ℝ) (hs : 0 < speed) :
    Function.Injective (fun depth => arrival speed depth timeZero) := by
  have h : Function.LeftInverse (fun t => depthFromArrival speed t timeZero)
      (fun depth => arrival speed depth timeZero) := fun d => exact_depth speed d timeZero hs
  exact h.injective

theorem arrival_admissible (speed depth timeZero : ℝ) (hs : 0 < speed) (hd : 0 ≤ depth) :
    timeZero ≤ arrival speed depth timeZero := by
  have h : 0 ≤ 2 * depth / speed := div_nonneg (by positivity) hs.le
  unfold arrival
  linarith

theorem recovered_depth_nonnegative (speed measuredTime timeZero : ℝ)
    (hs : 0 < speed) (ht : timeZero ≤ measuredTime) :
    0 ≤ depthFromArrival speed measuredTime timeZero := by
  unfold depthFromArrival
  exact div_nonneg (mul_nonneg hs.le (sub_nonneg.mpr ht)) (by norm_num)

theorem arrival_of_recovered_depth (speed measuredTime timeZero : ℝ) (hs : 0 < speed) :
    arrival speed (depthFromArrival speed measuredTime timeZero) timeZero = measuredTime := by
  unfold arrival depthFromArrival
  field_simp [ne_of_gt hs] <;> ring

theorem depth_error (speed depth timeZero noise : ℝ) (hs : 0 < speed) :
    depthFromArrival speed (arrival speed depth timeZero + noise) timeZero =
      depth + speed * noise / 2 := by
  unfold arrival depthFromArrival
  field_simp [ne_of_gt hs] <;> ring

/-- Physically nonnegative depth and a nonnegative illustrative time zero. -/
structure TimedLayer where
  depth : ℝ
  timeZero : ℝ
  depth_nonnegative : 0 ≤ depth
  time_nonnegative : 0 ≤ timeZero

def TimedLayer.predict (speed : ℝ) (m : TimedLayer) : ℝ := arrival speed m.depth m.timeZero

def timedA : TimedLayer := ⟨1, 2 / 100000000, by norm_num, by norm_num⟩
def timedB : TimedLayer := ⟨2, 0, by norm_num, by norm_num⟩

theorem timed_depth_not_identifiable :
    ¬ Inverse.Identifiable (TimedLayer.predict 100000000) TimedLayer.depth := by
  have he : Inverse.Equivalent (TimedLayer.predict 100000000) timedA timedB := timing_witness
  apply Inverse.not_identifiable_of_witness (TimedLayer.predict 100000000) TimedLayer.depth he
  norm_num [timedA, timedB]

/-- A separate known time-zero observation resolves this particular ambiguity. -/
theorem calibrated_depth_identifiable (speed : ℝ) (hs : 0 < speed) :
    Inverse.Identifiable (fun m : TimedLayer => (TimedLayer.predict speed m, m.timeZero)) TimedLayer.depth := by
  apply Inverse.identifiable_of_recovery _ _ (fun y : ℝ × ℝ => depthFromArrival speed y.1 y.2)
  intro m
  exact exact_depth speed m.depth m.timeZero hs

def depthDifference (speed t₁ t₂ : ℝ) : ℝ := speed * (t₂ - t₁) / 2

theorem shared_time_zero_cancels (speed d₁ d₂ timeZero : ℝ) (hs : 0 < speed) :
    depthDifference speed (arrival speed d₁ timeZero) (arrival speed d₂ timeZero) = d₂ - d₁ := by
  unfold depthDifference arrival
  field_simp [ne_of_gt hs] <;> ring

end AxiomGeo.GPR
