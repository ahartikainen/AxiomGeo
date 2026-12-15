import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.NonlinearModelBounds
variable {I : Type} [Fintype I]

/-- Weighted residual model with a supplied per-channel Taylor remainder.
Actual and linearized objectives use the same observation weights. The
bounds do not assume the Taylor model is exact, nor assert convergence of a
particular trust-region or Gauss-Newton implementation. -/
def objective (w r : I → ℝ) : ℝ := ∑ i, w i*(r i)^2

def modelError (w m e : I → ℝ) : ℝ := ∑ i, w i*(2*|m i| * e i+(e i)^2)

theorem scalar_square_error (r m e : ℝ) (he : |r-m|≤e) :
    |r^2-m^2|≤2*|m| * e+e^2 := by
  have hnon : 0≤e := (abs_nonneg _).trans he
  let d := r-m
  have hd : |d|≤e := he
  have h1 : |2*m*d|≤2*|m| * e := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) (abs_nonneg m))
  have h2 : |d^2|≤e^2 := by
    rw [abs_of_nonneg (sq_nonneg d), ← sq_abs d]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hnon (abs_nonneg d))]
  rw [show r^2-m^2=2*m*d+d^2 by dsimp [d]; ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem objective_error (w r m e : I → ℝ) (hw : ∀ i, 0≤w i) (he : ∀ i, |r i-m i|≤e i) :
    |objective w r-objective w m|≤modelError w m e := by
  unfold objective modelError
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (w i*(r i)^2-w i*(m i)^2)| ≤ ∑ i, |w i*(r i)^2-w i*(m i)^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (scalar_square_error (r i) (m i) (e i) (he i)) (hw i)

theorem guaranteed_decrease (w current r m e : I → ℝ) (hw : ∀ i, 0≤w i)
    (he : ∀ i, |r i-m i|≤e i) (hp : modelError w m e < objective w current-objective w m) :
    objective w r<objective w current := by
  have h := (abs_le.mp (objective_error w r m e hw he)).2
  linarith only [h,hp]

theorem actual_reduction_bound (w current r m e : I → ℝ) (hw : ∀ i, 0≤w i)
    (he : ∀ i, |r i-m i|≤e i) :
    objective w current-objective w m-modelError w m e≤objective w current-objective w r := by
  have h := (abs_le.mp (objective_error w r m e hw he)).2
  linarith only [h]

theorem acceptance_ratio_lower (w current r m e : I → ℝ) (hw : ∀ i, 0≤w i)
    (he : ∀ i, |r i-m i|≤e i) (hp : 0<objective w current-objective w m) :
    1-modelError w m e/(objective w current-objective w m)≤
      (objective w current-objective w r)/(objective w current-objective w m) := by
  have h := actual_reduction_bound w current r m e hw he
  rw [← div_self (ne_of_gt hp),← sub_div]
  exact div_le_div_of_nonneg_right h hp.le

end AxiomGeo.NonlinearModelBounds
