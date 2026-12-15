import AxiomGeo.Physics.SeismicRays

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.MultilayerRays
variable {I : Type} [Fintype I]

/-- Finite family of planar layer legs and common horizontal slowness q.
The legs can represent both descending and ascending parts of a head ray.
This minimizes over the specified broken paths with an interface segment,
not over arbitrary heterogeneous wave fields. -/
def offsets (h s c : I → ℝ) : I → ℝ := fun i => SeismicRays.legOffset (h i) (s i) (c i)

def brokenTime (p h a : I → ℝ) (q offset : ℝ) : ℝ :=
  (∑ i, p i*SeismicRays.legLength (h i) (a i))+q*(offset-(∑ i, a i))

def criticalTime (p h c : I → ℝ) (q offset : ℝ) : ℝ := q*offset+∑ i, p i*h i*c i

theorem lower_bound (p h a s c : I → ℝ) (q offset : ℝ)
    (hp : ∀ i, 0 < p i) (hu : ∀ i, (c i)^2+(s i)^2=1) (hq : ∀ i, q=p i*s i) :
    criticalTime p h c q offset ≤ brokenTime p h a q offset := by
  have hb : (∑ i, p i*h i*c i) ≤ ∑ i, p i*SeismicRays.legLength (h i) (a i)-q*a i := by
    apply Finset.sum_le_sum
    intro i _
    exact SeismicRays.critical_leg_minimum (p i) q (h i) (a i) (s i) (c i) (hp i) (hu i) (hq i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hb
  unfold brokenTime criticalTime
  linarith only [hb]

theorem critical_offsets_nonnegative (h s c : I → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, 0 < c i) (i : I) : 0 ≤ offsets h s c i :=
  SeismicRays.critical_leg_offset_nonnegative _ _ _ (hh i) (hs i) (hc i)

theorem critical_admissible (h s c : I → ℝ) (offset : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, 0 < c i)
    (ho : (∑ i, offsets h s c i) ≤ offset) :
    (∀ i, 0 ≤ offsets h s c i) ∧ 0 ≤ offset-(∑ i, offsets h s c i) :=
  ⟨critical_offsets_nonnegative h s c hh hs hc, sub_nonneg.mpr ho⟩

theorem critical_attains (p h s c : I → ℝ) (q offset : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hc : ∀ i, 0 < c i)
    (hu : ∀ i, (c i)^2+(s i)^2=1) (hq : ∀ i, q=p i*s i) :
    brokenTime p h (offsets h s c) q offset = criticalTime p h c q offset := by
  have he : (∑ i, p i*SeismicRays.legLength (h i) (offsets h s c i)-q*offsets h s c i) =
      ∑ i, p i*h i*c i := by
    apply Finset.sum_congr rfl
    intro i _
    exact SeismicRays.critical_leg_attains (p i) q (h i) (s i) (c i) (hh i) (hc i) (hu i) (hq i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  unfold brokenTime criticalTime
  linarith only [he]

theorem critical_minimum (p h a s c : I → ℝ) (q offset : ℝ)
    (hp : ∀ i, 0 < p i) (hh : ∀ i, 0 ≤ h i) (hc : ∀ i, 0 < c i)
    (hu : ∀ i, (c i)^2+(s i)^2=1) (hq : ∀ i, q=p i*s i) :
    brokenTime p h (offsets h s c) q offset ≤ brokenTime p h a q offset := by
  rw [critical_attains p h s c q offset hh hc hu hq]
  exact lower_bound p h a s c q offset hp hu hq

theorem critical_time_offset_difference (p h c : I → ℝ) (q a b : ℝ) :
    criticalTime p h c q b-criticalTime p h c q a=q*(b-a) := by
  unfold criticalTime; ring

end AxiomGeo.MultilayerRays
