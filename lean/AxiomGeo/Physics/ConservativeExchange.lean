import AxiomGeo.L2.TimeStepping

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ConservativeExchange

/-- Two well-mixed control volumes with positive storage/capacity c1,c2.
The exchanged extensive amount per step is k*(u-v), with nonnegative k.
Applicable to closed two-cell heat or passive scalar transport with a
linear symmetric interface flux. No continuum convergence is assumed. -/
def first (k c1 u v : ℝ) : ℝ := u-k*(u-v)/c1

def second (k c2 u v : ℝ) : ℝ := v+k*(u-v)/c2

theorem total_conserved (k c1 c2 u v : ℝ) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) :
    c1*first k c1 u v+c2*second k c2 u v = c1*u+c2*v := by
  unfold first second
  field_simp [h1,h2] <;> ring

theorem uniform_equilibrium (k c1 c2 u : ℝ) : first k c1 u u = u ∧ second k c2 u u = u := by
  simp [first,second]

theorem first_convex (k c u v : ℝ) : first k c u v = (1-k/c)*u+(k/c)*v := by
  unfold first
  ring

theorem second_convex (k c u v : ℝ) : second k c u v = (k/c)*u+(1-k/c)*v := by
  unfold second
  ring

theorem convex_between (a u v lo hi : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hu : lo ≤ u ∧ u ≤ hi) (hv : lo ≤ v ∧ v ≤ hi) :
    lo ≤ a*u+(1-a)*v ∧ a*u+(1-a)*v ≤ hi := by
  have hc := sub_nonneg.mpr hb
  have h1 := mul_le_mul_of_nonneg_left hu.1 ha
  have h2 := mul_le_mul_of_nonneg_left hv.1 hc
  have h3 := mul_le_mul_of_nonneg_left hu.2 ha
  have h4 := mul_le_mul_of_nonneg_left hv.2 hc
  constructor <;> nlinarith only [h1,h2,h3,h4]

theorem first_maximum_principle (k c u v lo hi : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hkc : k ≤ c)
    (hu : lo ≤ u ∧ u ≤ hi) (hv : lo ≤ v ∧ v ≤ hi) :
    lo ≤ first k c u v ∧ first k c u v ≤ hi := by
  rw [first_convex]
  have ha := div_nonneg hk hc.le
  have hb := (div_le_one hc).2 hkc
  have h := convex_between (k/c) v u lo hi ha hb hv hu
  have he : (k/c)*v+(1-k/c)*u = (1-k/c)*u+(k/c)*v := by ring
  rwa [he] at h

theorem second_maximum_principle (k c u v lo hi : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hkc : k ≤ c)
    (hu : lo ≤ u ∧ u ≤ hi) (hv : lo ≤ v ∧ v ≤ hi) :
    lo ≤ second k c u v ∧ second k c u v ≤ hi := by
  rw [second_convex]
  exact convex_between (k/c) u v lo hi (div_nonneg hk hc.le) ((div_le_one hc).2 hkc) hu hv

theorem difference_contraction (k c1 c2 u v : ℝ)
    (ha : 0 ≤ k/c1+k/c2) (hb : k/c1+k/c2 ≤ 1) :
    |first k c1 u v-second k c2 u v| ≤ |u-v| := by
  have he : first k c1 u v-second k c2 u v = (1-(k/c1+k/c2))*(u-v) := by
    unfold first second
    ring
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hb)]
  calc
    (1-(k/c1+k/c2)) * |u-v| ≤ 1 * |u-v| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = _ := one_mul _

end AxiomGeo.ConservativeExchange
