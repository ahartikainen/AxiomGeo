import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.TimeStepping

/-- Three-point explicit diffusion stencil with Courant ratio r = D dt/dx^2.
The stability statements below are exact real arithmetic and pointwise;
mesh consistency, boundary conditions and convergence to a PDE are separate. -/
def heatStep (r left centre right : ℝ) : ℝ := r*left+(1-2*r)*centre+r*right

theorem heat_constant (r c : ℝ) : heatStep r c c c = c := by unfold heatStep; ring

theorem heat_monotone (r a b c x y z : ℝ) (hr : 0 ≤ r) (hcfl : 2*r ≤ 1)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    heatStep r a b c ≤ heatStep r x y z := by
  unfold heatStep
  have h1 := mul_le_mul_of_nonneg_left ha hr
  have h2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hcfl)
  have h3 := mul_le_mul_of_nonneg_left hc hr
  linarith only [h1,h2,h3]

theorem heat_maximum_principle (r a b c lo hi : ℝ) (hr : 0 ≤ r) (hcfl : 2*r ≤ 1)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi) :
    lo ≤ heatStep r a b c ∧ heatStep r a b c ≤ hi := by
  have h1 := heat_monotone r lo lo lo a b c hr hcfl ha.1 hb.1 hc.1
  have h2 := heat_monotone r a b c hi hi hi hr hcfl ha.2 hb.2 hc.2
  rw [heat_constant] at h1 h2
  exact ⟨h1,h2⟩

theorem heat_difference (r a b c x y z : ℝ) :
    heatStep r a b c-heatStep r x y z = heatStep r (a-x) (b-y) (c-z) := by unfold heatStep; ring

theorem heat_maxnorm_stable (r a b c x y z e : ℝ) (hr : 0 ≤ r) (hcfl : 2*r ≤ 1)
    (ha : |a-x| ≤ e) (hb : |b-y| ≤ e) (hc : |c-z| ≤ e) :
    |heatStep r a b c-heatStep r x y z| ≤ e := by
  rw [heat_difference]
  exact abs_le.mpr (heat_maximum_principle r (a-x) (b-y) (c-z) (-e) e hr hcfl
    (abs_le.mp ha) (abs_le.mp hb) (abs_le.mp hc))

/-- Backward Euler for y' = -rate*y. q = dt*rate. -/
def implicitDecay (q y : ℝ) : ℝ := y/(1+q)

theorem implicit_equation (q y : ℝ) (hq : 0 ≤ q) :
    implicitDecay q y = y-q*implicitDecay q y := by
  unfold implicitDecay
  have hn : 1+q ≠ 0 := by linarith
  field_simp [hn] <;> ring

theorem implicit_unique (q y u : ℝ) (hq : 0 ≤ q) (he : u = y-q*u) :
    u = implicitDecay q y := by
  unfold implicitDecay
  have hn : 1+q ≠ 0 := by linarith
  apply (eq_div_iff hn).2
  nlinarith only [he]

theorem implicit_contraction (q a b : ℝ) (hq : 0 ≤ q) :
    |implicitDecay q a-implicitDecay q b| ≤ |a-b| := by
  unfold implicitDecay
  rw [← sub_div,abs_div,abs_of_pos (by linarith : 0 < 1+q)]
  apply (div_le_iff₀ (by linarith : 0 < 1+q)).2
  have h := mul_nonneg (abs_nonneg (a-b)) hq
  nlinarith only [h]

theorem explicit_decay_positive (q y : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hy : 0 ≤ y) :
    0 ≤ (1-q)*y ∧ (1-q)*y ≤ y := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hq1) hy
  · nlinarith only [mul_nonneg hq hy]

end AxiomGeo.TimeStepping
