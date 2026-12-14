import AxiomGeo.Methods.Seismic
import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Seismic

theorem critical_factor_positive (upper lower : ℝ) (hu : 0 < upper) (hul : upper < lower) :
    0 < criticalFactor upper lower := by
  have hl : 0 < lower := lt_trans hu hul
  have hs : upper ^ 2 < lower ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hul) (add_pos hl hu)]
  have hu2 : 0 < upper ^ 2 := pow_pos hu _
  have hl2 : 0 < lower ^ 2 := pow_pos hl _
  have hinv : (1 : ℝ) / lower ^ 2 < 1 / upper ^ 2 := by
    apply (div_lt_div_iff₀ hl2 hu2).2
    simpa using hs
  unfold criticalFactor
  exact Real.sqrt_pos.2 (sub_pos.mpr hinv)

theorem intercept_nonnegative (factor depth : ℝ) (hf : 0 < factor) (hd : 0 ≤ depth) :
    0 ≤ interceptTime factor depth := by
  unfold interceptTime
  positivity

theorem depth_from_intercept_nonnegative (factor intercept : ℝ)
    (hf : 0 < factor) (hi : 0 ≤ intercept) :
    0 ≤ depthFromIntercept factor intercept := by
  unfold depthFromIntercept
  positivity

theorem intercept_from_recovered_depth (factor intercept : ℝ) (hf : 0 < factor) :
    interceptTime factor (depthFromIntercept factor intercept) = intercept := by
  unfold interceptTime depthFromIntercept
  field_simp [ne_of_gt hf] <;> ring

theorem recover_depth_from_head_wave (lower factor depth offset : ℝ) (hf : 0 < factor) :
    depthFromIntercept factor (headWaveTime lower factor depth offset - offset / lower) = depth := by
  unfold headWaveTime
  have h : interceptTime factor depth + offset / lower - offset / lower =
      interceptTime factor depth := by ring
  rw [h]
  exact exact_intercept_depth factor depth hf

theorem two_layer_exact_depth (upper lower depth offset : ℝ) (hu : 0 < upper) (hul : upper < lower) :
    depthFromIntercept (criticalFactor upper lower)
      (headWaveTime lower (criticalFactor upper lower) depth offset - offset / lower) = depth :=
  recover_depth_from_head_wave lower (criticalFactor upper lower) depth offset
    (critical_factor_positive upper lower hu hul)

/-- Intersection of the ideal linear direct and head-wave branches, expressed
in slowness coordinates. The admissibility of a head-wave ray is separate. -/
def crossoverOffset (upperSlowness lowerSlowness intercept : ℝ) : ℝ :=
  intercept / (upperSlowness - lowerSlowness)

theorem crossover_positive (su sl intercept : ℝ) (h : sl < su) (hi : 0 < intercept) :
    0 < crossoverOffset su sl intercept := div_pos hi (sub_pos.mpr h)

theorem crossover_equal_branches (su sl intercept : ℝ) (h : sl < su) :
    su * crossoverOffset su sl intercept = intercept + sl * crossoverOffset su sl intercept := by
  have hn : su - sl ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  unfold crossoverOffset
  field_simp [hn] <;> ring

theorem branch_order (su sl intercept x : ℝ) (h : sl < su) :
    su * x ≤ intercept + sl * x ↔ x ≤ crossoverOffset su sl intercept := by
  have hp : 0 < su - sl := sub_pos.mpr h
  unfold crossoverOffset
  rw [le_div_iff₀ hp]
  constructor <;> intro hx <;> nlinarith only [hx]

end AxiomGeo.Seismic
