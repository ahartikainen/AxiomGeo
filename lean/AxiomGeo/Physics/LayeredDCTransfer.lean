import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.LayeredDCTransfer

/-- Reduced scalar spectral impedance recursion for isotropic planar layers.
For positive wavenumber and thickness the transfer parameter is tanh(k*h).
Here t is supplied in [0,1]. This does not evaluate the Hankel integral or
prove the correspondence with the continuum electrode boundary problem. -/
def response (rho load t : ℝ) : ℝ := rho*(load+rho*t)/(rho+load*t)

theorem denominator_positive (rho load t : ℝ) (hr : 0 < rho) (hl : 0 < load) (ht : 0 ≤ t) :
    0 < rho+load*t := add_pos_of_pos_of_nonneg hr (mul_nonneg hl.le ht)

theorem response_positive (rho load t : ℝ) (hr : 0 < rho) (hl : 0 < load) (ht : 0 ≤ t) :
    0 < response rho load t :=
  div_pos (mul_pos hr (add_pos_of_pos_of_nonneg hl (mul_nonneg hr.le ht)))
    (denominator_positive rho load t hr hl ht)

theorem zero_thickness (rho load : ℝ) (hr : 0 < rho) : response rho load 0 = load := by
  unfold response
  simp only [mul_zero,add_zero]
  apply (div_eq_iff (ne_of_gt hr)).2
  ring

theorem thick_limit_value (rho load : ℝ) (hr : 0 < rho) (hl : 0 < load) : response rho load 1 = rho := by
  unfold response
  simp only [mul_one]
  apply (div_eq_iff (ne_of_gt (add_pos hr hl))).2
  ring

theorem same_material (rho t : ℝ) (hr : 0 < rho) (ht : 0 ≤ t) : response rho rho t = rho := by
  unfold response
  apply (div_eq_iff (ne_of_gt (denominator_positive rho rho t hr hr ht))).2
  rfl

theorem between_increasing (rho load t : ℝ) (hr : 0 < rho) (hl : 0 < load)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : load ≤ rho) : load ≤ response rho load t ∧ response rho load t ≤ rho := by
  have hd := denominator_positive rho load t hr hl ht
  unfold response
  constructor
  · apply (le_div_iff₀ hd).2
    have hs : 0 ≤ (rho-load)*(rho+load)*t := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (add_nonneg hr.le hl.le)) ht
    nlinarith only [hs]
  · apply (div_le_iff₀ hd).2
    have hs : 0 ≤ rho*(rho-load)*(1-t) := mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr h)) (sub_nonneg.mpr ht1)
    nlinarith only [hs]

theorem between_decreasing (rho load t : ℝ) (hr : 0 < rho) (hl : 0 < load)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : rho ≤ load) : rho ≤ response rho load t ∧ response rho load t ≤ load := by
  have hd := denominator_positive rho load t hr hl ht
  unfold response
  constructor
  · apply (le_div_iff₀ hd).2
    have hs : 0 ≤ rho*(load-rho)*(1-t) := mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr h)) (sub_nonneg.mpr ht1)
    nlinarith only [hs]
  · apply (div_le_iff₀ hd).2
    have hs : 0 ≤ (load-rho)*(load+rho)*t := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (add_nonneg hl.le hr.le)) ht
    nlinarith only [hs]

theorem response_between (rho load t : ℝ) (hr : 0 < rho) (hl : 0 < load)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : min rho load ≤ response rho load t ∧ response rho load t ≤ max rho load := by
  rcases le_total load rho with h|h
  · rw [min_eq_right h,max_eq_left h]
    exact between_increasing rho load t hr hl ht ht1 h
  · rw [min_eq_left h,max_eq_right h]
    exact between_decreasing rho load t hr hl ht ht1 h

theorem load_monotone (rho a b t : ℝ) (hr : 0 < rho) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hab : a ≤ b) : response rho a t ≤ response rho b t := by
  unfold response
  apply (div_le_div_iff₀ (denominator_positive rho a t hr ha ht) (denominator_positive rho b t hr hb ht)).2
  have h : 0 ≤ rho^2*(b-a)*((1-t)*(1+t)) :=
    mul_nonneg (mul_nonneg (sq_nonneg rho) (sub_nonneg.mpr hab))
      (mul_nonneg (sub_nonneg.mpr ht1) (by linarith))
  nlinarith only [h]

/-- Layers listed from the surface downward, terminated by a half-space. -/
def stack : List (ℝ × ℝ) → ℝ → ℝ
  | [], bottom => bottom
  | (rho,t)::rest, bottom => response rho (stack rest bottom) t

theorem stack_positive (layers : List (ℝ × ℝ)) (bottom : ℝ) (hb : 0 < bottom)
    (h : ∀ x ∈ layers, 0 < x.1 ∧ 0 ≤ x.2) : 0 < stack layers bottom := by
  induction layers with
  | nil => exact hb
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest : ∀ y ∈ xs, 0 < y.1 ∧ 0 ≤ y.2 := by
      intro y hy; exact h y (by simp [hy])
    rcases x with ⟨r,t⟩
    exact response_positive r (stack xs bottom) t hx.1 (ih hrest) hx.2

theorem stack_homogeneous (layers : List (ℝ × ℝ)) (rho : ℝ) (hr : 0 < rho)
    (h : ∀ x ∈ layers, x.1=rho ∧ 0 ≤ x.2) : stack layers rho = rho := by
  induction layers with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest : ∀ y ∈ xs, y.1=rho ∧ 0 ≤ y.2 := by intro y hy; exact h y (by simp [hy])
    rcases x with ⟨r,t⟩
    change response r (stack xs rho) t = rho
    rw [ih hrest,hx.1]
    exact same_material rho t hr hx.2

end AxiomGeo.LayeredDCTransfer
