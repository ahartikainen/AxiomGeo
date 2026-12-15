import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.InductionWeights

/-- Two ideal low-induction cumulative depth weighting laws, with depth
normalized by coil spacing. They represent prescribed ideal surface
instrument responses, not a derivation from Maxwell equations or an
arbitrary elevated/tilted coil forward model. -/
def root (z : ℝ) : ℝ := Real.sqrt (1+4*z^2)

def vertical (z : ℝ) : ℝ := (root z)⁻¹

def horizontal (z : ℝ) : ℝ := root z-2*z

theorem root_positive (z : ℝ) : 0<root z := by
  unfold root; apply Real.sqrt_pos.2; nlinarith [sq_nonneg z]

theorem root_square (z : ℝ) : (root z)^2=1+4*z^2 := by unfold root; apply Real.sq_sqrt; nlinarith [sq_nonneg z]

theorem surface_limits : vertical 0=1 ∧ horizontal 0=1 := by norm_num [vertical,horizontal,root]

theorem rationalized_horizontal (z : ℝ) (hz : 0≤z) : horizontal z=(root z+2*z)⁻¹ := by
  have hp : 0<root z+2*z := by linarith [root_positive z]
  have h : (root z-2*z)*(root z+2*z)=1 := by nlinarith only [root_square z]
  unfold horizontal
  rw [← one_div (root z+2*z)]
  exact (eq_div_iff (ne_of_gt hp)).2 h

theorem vertical_positive (z : ℝ) : 0<vertical z := inv_pos.mpr (root_positive z)

theorem horizontal_positive (z : ℝ) (hz : 0≤z) : 0<horizontal z := by
  rw [rationalized_horizontal z hz]; apply inv_pos.mpr; linarith [root_positive z]

theorem root_monotone (x y : ℝ) (hx : 0≤x) (hxy : x≤y) : root x≤root y := by
  unfold root; apply Real.sqrt_le_sqrt
  have h := mul_nonneg (sub_nonneg.mpr hxy) (by linarith : 0≤y+x)
  nlinarith only [h]

theorem vertical_monotone (x y : ℝ) (hx : 0≤x) (hxy : x≤y) : vertical y≤vertical x := by
  unfold vertical; exact (inv_le_inv₀ (root_positive y) (root_positive x)).2 (root_monotone x y hx hxy)

theorem horizontal_monotone (x y : ℝ) (hx : 0≤x) (hxy : x≤y) : horizontal y≤horizontal x := by
  rw [rationalized_horizontal x hx,rationalized_horizontal y (hx.trans hxy)]
  have hp : 0<root x+2*x := by linarith [root_positive x]
  have hq : 0<root y+2*y := by linarith [root_positive y]
  apply (inv_le_inv₀ hq hp).2
  linarith only [root_monotone x y hx hxy,hxy]

def layerWeight (response : ℝ→ℝ) (a b : ℝ) : ℝ := response a-response b

theorem layer_weight_nonnegative (response : ℝ→ℝ) (a b : ℝ) (h : response b≤response a) :
    0≤layerWeight response a b := sub_nonneg.mpr h

theorem telescoping (response : ℝ→ℝ) (z : ℕ→ℝ) (n : ℕ) :
    (∑ i∈Finset.range n, layerWeight response (z i) (z (i+1)))=response (z 0)-response (z n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; unfold layerWeight; ring

theorem homogeneous_response (response : ℝ→ℝ) (z : ℕ→ℝ) (n : ℕ) (sigma : ℝ) (h : response (z 0)=1) :
    (∑ i∈Finset.range n, layerWeight response (z i) (z (i+1))*sigma)+response (z n)*sigma=sigma := by
  rw [← Finset.sum_mul,telescoping,h]; ring

end AxiomGeo.InductionWeights
