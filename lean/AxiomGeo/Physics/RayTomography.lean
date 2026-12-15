import AxiomGeo.L2.ObservationComposition

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.RayTomography
open LinearIdentifiability
variable {R C : Type} [Fintype C]

/-- Fixed ray paths through piecewise homogeneous cells. Entries are path
lengths, not travel times; path geometry is held fixed during inversion. -/
def travel (length : R → C → ℝ) (slowness : C → ℝ) : R → ℝ := forward length slowness

theorem travel_nonnegative (length : R → C → ℝ) (s : C → ℝ)
    (hl : ∀ r c, 0 ≤ length r c) (hs : ∀ c, 0 ≤ s c) (r : R) : 0 ≤ travel length s r := by
  unfold travel forward
  exact Finset.sum_nonneg (fun c _ => mul_nonneg (hl r c) (hs c))

theorem slowness_monotone (length : R → C → ℝ) (s t : C → ℝ)
    (hl : ∀ r c, 0 ≤ length r c) (hst : ∀ c, s c ≤ t c) (r : R) :
    travel length s r ≤ travel length t r := by
  unfold travel forward
  exact Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hst c) (hl r c))

theorem homogeneous_travel (length : R → C → ℝ) (s : ℝ) (r : R) :
    travel length (fun _ => s) r = (∑ c, length r c)*s := by
  unfold travel forward
  rw [Finset.sum_mul]

theorem slowness_difference (length : R → C → ℝ) (s t : C → ℝ) :
    travel length (fun c => s c-t c) = fun r => travel length s r-travel length t r :=
  forward_sub length s t

theorem unilluminated_cell (length : R → C → ℝ) (s t : C → ℝ) (c0 : C)
    (hz : ∀ r, length r c0 = 0) (he : ∀ c, c ≠ c0 → s c = t c) :
    travel length s = travel length t := by
  classical
  funext r
  unfold travel forward
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c = c0
  · subst c
    rw [hz r, zero_mul, zero_mul]
  · rw [he c hc]

theorem null_direction_ambiguity (length : R → C → ℝ) (s d : C → ℝ)
    (hd : travel length d = fun _ => 0) : travel length (fun c => s c+d c) = travel length s := by
  exact LinearIdentifiability.null_direction_ambiguity length s d hd

end AxiomGeo.RayTomography
