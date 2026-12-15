import AxiomGeo.Physics.Layered

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.LayeredFlux

variable {I : Type} [Fintype I]

/-- Series layers of positive thickness and positive scalar conductivity,
with the same cross-sectional area. This is the one-dimensional steady
flux reduction, not a VES/ERT Green function. Conductivity can also denote
thermal conductivity or hydraulic conductivity in the corresponding units. -/
def resistance (h k : I → ℝ) : ℝ := ∑ i, h i/k i

def flux (h k : I → ℝ) (drop : ℝ) : ℝ := drop/resistance h k

def layerDrop (h k : I → ℝ) (j : ℝ) (i : I) : ℝ := j*(h i/k i)

theorem resistance_positive [Nonempty I] (h k : I → ℝ)
    (hh : ∀ i, 0 < h i) (hk : ∀ i, 0 < k i) : 0 < resistance h k := by
  classical
  let i : I := Classical.choice (inferInstance : Nonempty I)
  apply lt_of_lt_of_le (div_pos (hh i) (hk i))
  unfold resistance
  exact Finset.single_le_sum (fun j _ => (div_pos (hh j) (hk j)).le) (Finset.mem_univ i)

theorem drops_sum (h k : I → ℝ) (j : ℝ) :
    (∑ i, layerDrop h k j i) = j*resistance h k := by
  simp only [layerDrop, resistance, Finset.mul_sum]

theorem layer_flux_recovered (h k : I → ℝ) (j : ℝ) (i : I)
    (hh : h i ≠ 0) (hk : k i ≠ 0) : k i*layerDrop h k j i/h i = j := by
  unfold layerDrop
  field_simp [hh,hk] <;> ring

theorem prescribed_drop (h k : I → ℝ) (drop : ℝ) (hr : resistance h k ≠ 0) :
    (∑ i, layerDrop h k (flux h k drop) i) = drop := by
  rw [drops_sum]
  unfold flux
  field_simp [hr] <;> ring

theorem common_flux_unique (h k : I → ℝ) (drop j : ℝ) (hr : resistance h k ≠ 0)
    (hd : (∑ i, layerDrop h k j i) = drop) : j = flux h k drop := by
  rw [drops_sum] at hd
  unfold flux
  exact (eq_div_iff hr).2 hd

/-- A steady series-flux measurement identifies total resistance, not
its individual layer components. -/
theorem equal_resistance_equivalence (h k h' k' : I → ℝ) (drop : ℝ)
    (hr : resistance h k = resistance h' k') : flux h k drop = flux h' k' drop := by
  simp only [flux, hr]

theorem flux_dissipation_nonnegative (h k : I → ℝ) (j : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hk : ∀ i, 0 < k i) :
    0 ≤ (∑ i, j*layerDrop h k j i) := by
  apply Finset.sum_nonneg
  intro i _
  have he : j*layerDrop h k j i = j^2*(h i/k i) := by unfold layerDrop; ring
  rw [he]
  exact mul_nonneg (sq_nonneg _) (div_nonneg (hh i) (hk i).le)

end AxiomGeo.LayeredFlux
