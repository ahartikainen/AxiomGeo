import AxiomGeo.L2.FiniteQuadratic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.BoxConstraints

/-- Projection onto a nonempty closed interval. Bounds are real and exact. -/
def project (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem project_feasible (lo hi x : ℝ) (h : lo ≤ hi) :
    lo ≤ project lo hi x ∧ project lo hi x ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem project_inside (lo hi x : ℝ) (hl : lo ≤ x) (hh : x ≤ hi) :
    project lo hi x = x := by
  unfold project
  rw [min_eq_right hh, max_eq_right hl]

theorem project_idempotent (lo hi x : ℝ) (h : lo ≤ hi) :
    project lo hi (project lo hi x) = project lo hi x :=
  project_inside _ _ _ (project_feasible lo hi x h).1 (project_feasible lo hi x h).2

/-- Variational inequality for the exact interval projection. -/
theorem projection_variational (lo hi x u : ℝ) (h : lo ≤ hi) (hu : lo ≤ u ∧ u ≤ hi) :
    0 ≤ (project lo hi x-x)*(u-project lo hi x) := by
  by_cases hl : x ≤ lo
  · have hp : project lo hi x = lo := by
      unfold project
      rw [min_eq_right (hl.trans h), max_eq_left hl]
    rw [hp]
    exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.1)
  · by_cases hh : hi ≤ x
    · have hp : project lo hi x = hi := by
        unfold project
        rw [min_eq_left hh, max_eq_right h]
      rw [hp]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr hu.2)
    · rw [project_inside lo hi x (le_of_not_ge hl) (le_of_not_ge hh)]
      simp

theorem projection_loss_gap (lo hi x u : ℝ) (h : lo ≤ hi) (hu : lo ≤ u ∧ u ≤ hi) :
    (u-project lo hi x)^2 ≤ (u-x)^2-(project lo hi x-x)^2 := by
  nlinarith only [projection_variational lo hi x u h hu]

theorem projection_minimum (lo hi x u : ℝ) (h : lo ≤ hi) (hu : lo ≤ u ∧ u ≤ hi) :
    (project lo hi x-x)^2 ≤ (u-x)^2 := by
  linarith only [projection_loss_gap lo hi x u h hu, sq_nonneg (u-project lo hi x)]

theorem projection_unique (lo hi x u : ℝ) (h : lo ≤ hi) (hu : lo ≤ u ∧ u ≤ hi)
    (he : (u-x)^2 = (project lo hi x-x)^2) : u = project lo hi x := by
  have hg := projection_loss_gap lo hi x u h hu
  rw [he, sub_self] at hg
  have hz : (u-project lo hi x)^2 = 0 := le_antisymm hg (sq_nonneg _)
  rw [pow_two] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

/-- Componentwise projection minimizes separable positive-weight least squares.
This does not solve a coupled NNLS or a general box-constrained matrix problem. -/
theorem separable_box_minimum {J : Type} [Fintype J] (lo hi x u w : J → ℝ)
    (hb : ∀ j, lo j ≤ hi j) (hu : ∀ j, lo j ≤ u j ∧ u j ≤ hi j)
    (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j*(project (lo j) (hi j) (x j)-x j)^2) ≤ ∑ j, w j*(u j-x j)^2 := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (projection_minimum _ _ _ _ (hb j) (hu j)) (hw j)

end AxiomGeo.BoxConstraints
