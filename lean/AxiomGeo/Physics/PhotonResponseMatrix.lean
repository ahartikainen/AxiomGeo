import AxiomGeo.Physics.SpectralCounts
import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.PhotonResponseMatrix
variable {I J : Type} [Fintype I] [Fintype J]

/-- Finite single-event response matrix: a source event in bin j produces
at most one registered event in one channel i. Column sums can be below
one (losses). Pile-up and multiple-count emission models are excluded. -/
def response (P : I→J→ℝ) (x : J→ℝ) : I→ℝ := LinearIdentifiability.forward P x

def efficiency (P : I→J→ℝ) (j : J) : ℝ := ∑ i, P i j

theorem expected_nonnegative (P : I→J→ℝ) (x : J→ℝ) (hP : ∀ i j, 0≤P i j) (hx : ∀ j, 0≤x j) (i : I) :
    0≤response P x i := Finset.sum_nonneg (fun j _ => mul_nonneg (hP i j) (hx j))

theorem total_detected (P : I→J→ℝ) (x : J→ℝ) :
    (∑ i, response P x i)=∑ j, efficiency P j*x j := by
  unfold response LinearIdentifiability.forward efficiency
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_mul]

theorem detected_at_most_emitted (P : I→J→ℝ) (x : J→ℝ) (he : ∀ j, efficiency P j≤1) (hx : ∀ j, 0≤x j) :
    (∑ i, response P x i)≤∑ j, x j := by
  rw [total_detected]
  apply Finset.sum_le_sum; intro j _
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (he j) (hx j)

theorem perfect_efficiency (P : I→J→ℝ) (x : J→ℝ) (h : ∀ j, efficiency P j=1) :
    (∑ i, response P x i)=∑ j, x j := by rw [total_detected]; simp [h]

theorem loss_balance (P : I→J→ℝ) (x : J→ℝ) :
    (∑ i, response P x i)+(∑ j, (1-efficiency P j)*x j)=∑ j, x j := by
  rw [total_detected,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

theorem invisible_source {P : I→J→ℝ} (x v : J→ℝ) (h : ∀ j, v j≠0→∀ i, P i j=0) :
    response P (fun j => x j+v j)=response P x := by
  unfold response
  rw [LinearIdentifiability.forward_add]
  have hz : LinearIdentifiability.forward P v=(fun _ => 0) := by
    funext i; unfold LinearIdentifiability.forward
    apply Finset.sum_eq_zero; intro j _
    by_cases hj : v j=0
    · simp [hj]
    · rw [h j hj i,zero_mul]
  rw [hz]; funext i; simp

theorem response_scaling_ambiguity (P : I→J→ℝ) (x : J→ℝ) (a : ℝ) (ha : a≠0) :
    response (fun i j => P i j/a) (fun j => a*x j)=response P x := by
  funext i; unfold response LinearIdentifiability.forward
  apply Finset.sum_congr rfl; intro j _
  rw [← mul_assoc,div_mul_cancel₀ _ ha]

end AxiomGeo.PhotonResponseMatrix
