import AxiomGeo.L2.ObservationComposition

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.CovariancePropagation
open LinearIdentifiability FiniteOperators
variable {I J : Type} [Fintype I] [Fintype J]

/-- Algebraic covariance propagation for independent latent perturbations
with variances s. Equivalently a factor model A diag(s) A^T. No independence
claim is made for the resulting observed channels. -/
def covariance (A : I → J → ℝ) (s : J → ℝ) : I → I → ℝ :=
  fun i k => ∑ j, s j*A i j*A k j

theorem symmetric (A : I → J → ℝ) (s : J → ℝ) (i k : I) :
    covariance A s i k = covariance A s k i := by
  unfold covariance
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diagonal_nonnegative (A : I → J → ℝ) (s : J → ℝ) (i : I) (hs : ∀ j, 0 ≤ s j) :
    0 ≤ covariance A s i i := by
  unfold covariance
  apply Finset.sum_nonneg
  intro j _
  rw [show s j*A i j*A i j = s j*(A i j)^2 by ring]
  exact mul_nonneg (hs j) (sq_nonneg _)

theorem covariance_factor_action (A : I → J → ℝ) (s : J → ℝ) (x : I → ℝ) :
    forward (covariance A s) x = forward A (fun j => s j*forward (transpose A) x j) := by
  funext i
  unfold forward covariance transpose
  calc
    (∑ k : I, (∑ j : J, s j*A i j*A k j)*x k) =
      ∑ k : I, ∑ j : J, (s j*A i j*A k j)*x k := by simp only [Finset.sum_mul]
    _ = ∑ j : J, ∑ k : I, (s j*A i j*A k j)*x k := Finset.sum_comm
    _ = ∑ j : J, A i j*(s j*(∑ k : I, A k j*x k)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem quadratic_variance (A : I → J → ℝ) (s : J → ℝ) (x : I → ℝ) :
    FiniteOperators.inner x (forward (covariance A s) x) = ∑ j, s j*(forward (transpose A) x j)^2 := by
  rw [covariance_factor_action, FiniteOperators.inner_comm x, FiniteOperators.transpose_adjoint]
  unfold FiniteOperators.inner
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem positive_semidefinite (A : I → J → ℝ) (s : J → ℝ) (x : I → ℝ)
    (hs : ∀ j, 0 ≤ s j) : 0 ≤ FiniteOperators.inner x (forward (covariance A s) x) := by
  rw [quadratic_variance]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hs j) (sq_nonneg _))

theorem zero_factor_direction (A : I → J → ℝ) (s : J → ℝ) (x : I → ℝ)
    (h : forward (transpose A) x = fun _ => 0) :
    forward (covariance A s) x = fun _ => 0 := by
  rw [covariance_factor_action, h]
  simp only [mul_zero]
  exact forward_zero _

end AxiomGeo.CovariancePropagation
