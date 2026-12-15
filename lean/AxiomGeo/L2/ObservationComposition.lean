import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.ObservationComposition
open LinearIdentifiability
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- Independent finite model, measurement and output index sets. -/
def compose (B : K → I → ℝ) (A : I → J → ℝ) : K → J → ℝ :=
  fun k j => ∑ i, B k i * A i j

theorem forward_compose (B : K → I → ℝ) (A : I → J → ℝ) (x : J → ℝ) :
    forward (compose B A) x = forward B (forward A x) := by
  funext k
  unfold forward compose
  calc
    (∑ j : J, (∑ i : I, B k i*A i j)*x j) =
        ∑ j : J, ∑ i : I, (B k i*A i j)*x j := by simp only [Finset.sum_mul]
    _ = ∑ i : I, ∑ j : J, (B k i*A i j)*x j := Finset.sum_comm
    _ = ∑ i : I, B k i*(∑ j : J, A i j*x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem composition_preserves_equivalence (B : K → I → ℝ) (A : I → J → ℝ)
    (x y : J → ℝ) (h : forward A x = forward A y) :
    forward (compose B A) x = forward (compose B A) y := by
  rw [forward_compose, forward_compose, h]

def masked (keep : I → Bool) (x : I → ℝ) : I → ℝ :=
  fun i => if keep i then x i else 0

theorem mask_idempotent (keep : I → Bool) (x : I → ℝ) :
    masked keep (masked keep x) = masked keep x := by
  funext i
  unfold masked
  cases h : keep i <;> simp [h]

theorem mask_equivalence_iff (keep : I → Bool) (x y : I → ℝ) :
    masked keep x = masked keep y ↔ ∀ i, keep i = true → x i = y i := by
  constructor
  · intro h i hi
    have he := congrFun h i
    simpa [masked, hi] using he
  · intro h
    funext i
    cases hi : keep i
    · simp [masked, hi]
    · simpa [masked, hi] using h i hi

/-- A common additive instrument background cancels before a linear time-lapse
observation transform. This does not cancel changing calibration or gain. -/
theorem common_background_difference (A : I → J → ℝ) (b : I → ℝ) (x y : J → ℝ) :
    (fun i => shifted A b x i-shifted A b y i) = forward A (fun j => x j-y j) := by
  rw [forward_sub]
  funext i
  unfold shifted
  ring

theorem time_lapse_after_transform (B : K → I → ℝ) (A : I → J → ℝ) (b : I → ℝ)
    (x y : J → ℝ) :
    forward B (fun i => shifted A b x i-shifted A b y i) =
      forward (compose B A) (fun j => x j-y j) := by
  rw [common_background_difference, forward_compose]

end AxiomGeo.ObservationComposition
