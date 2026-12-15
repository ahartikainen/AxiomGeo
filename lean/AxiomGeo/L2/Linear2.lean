import Mathlib

set_option autoImplicit false

namespace AxiomGeo.Linear2

def determinant {K : Type} [Ring K] (a b c d : K) : K := a*d-b*c

def cramerX {K : Type} [Field K] (a b c d r s : K) : K := (d*r-b*s)/determinant a b c d

def cramerY {K : Type} [Field K] (a b c d r s : K) : K := (a*s-c*r)/determinant a b c d

theorem first_equation {K : Type} [Field K] (a b c d r s : K)
    (h : determinant a b c d ≠ 0) :
    a*cramerX a b c d r s+b*cramerY a b c d r s = r := by
  calc
    a*cramerX a b c d r s+b*cramerY a b c d r s =
        (a*(d*r-b*s)+b*(a*s-c*r))/determinant a b c d := by
      simp only [cramerX, cramerY, add_div, mul_div_assoc]
    _ = r := by
      apply (div_eq_iff h).2
      unfold determinant
      ring

theorem second_equation {K : Type} [Field K] (a b c d r s : K)
    (h : determinant a b c d ≠ 0) :
    c*cramerX a b c d r s+d*cramerY a b c d r s = s := by
  calc
    c*cramerX a b c d r s+d*cramerY a b c d r s =
        (c*(d*r-b*s)+d*(a*s-c*r))/determinant a b c d := by
      simp only [cramerX, cramerY, add_div, mul_div_assoc]
    _ = s := by
      apply (div_eq_iff h).2
      unfold determinant
      ring

theorem first_residual_identity {K : Type} [CommRing K] (a b c d x y u v : K) :
    determinant a b c d*(x-u) = d*(a*x+b*y-(a*u+b*v))-b*(c*x+d*y-(c*u+d*v)) := by
  unfold determinant
  ring

theorem second_residual_identity {K : Type} [CommRing K] (a b c d x y u v : K) :
    determinant a b c d*(y-v) = a*(c*x+d*y-(c*u+d*v))-c*(a*x+b*y-(a*u+b*v)) := by
  unfold determinant
  ring

theorem unique_solution {K : Type} [Field K] (a b c d x y u v : K)
    (h : determinant a b c d ≠ 0) (h₁ : a*x+b*y = a*u+b*v) (h₂ : c*x+d*y = c*u+d*v) :
    x = u ∧ y = v := by
  have hx := first_residual_identity a b c d x y u v
  have hy := second_residual_identity a b c d x y u v
  rw [h₁, h₂] at hx hy
  simp only [sub_self, mul_zero] at hx hy
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h)⟩


noncomputable def residual1 (a b x y r : ℝ) : ℝ := a*x+b*y-r

noncomputable def residual2 (c d x y s : ℝ) : ℝ := c*x+d*y-s

/-- A componentwise a posteriori bound for a 2 by 2 real system, relative
to an exact solution. It becomes loose near singularity. -/
theorem first_error_bound (a b c d x y u v r s : ℝ)
    (hd : determinant a b c d ≠ 0) (h₁ : a*u+b*v = r) (h₂ : c*u+d*v = s) :
    |x-u| ≤ (|d| * |residual1 a b x y r| + |b| * |residual2 c d x y s|) / |determinant a b c d| := by
  have hid := first_residual_identity a b c d x y u v
  rw [h₁,h₂] at hid
  change determinant a b c d*(x-u) = d*residual1 a b x y r-b*residual2 c d x y s at hid
  apply (le_div_iff₀ (abs_pos.mpr hd)).2
  calc
    |x-u| * |determinant a b c d| = |determinant a b c d*(x-u)| := by rw [abs_mul, mul_comm]
    _ = |d*residual1 a b x y r-b*residual2 c d x y s| := by rw [hid]
    _ ≤ |d| * |residual1 a b x y r| + |b| * |residual2 c d x y s| := by
      have h := abs_add_le (d*residual1 a b x y r) (-(b*residual2 c d x y s))
      simpa only [sub_eq_add_neg, abs_neg, abs_mul] using h

theorem second_error_bound (a b c d x y u v r s : ℝ)
    (hd : determinant a b c d ≠ 0) (h₁ : a*u+b*v = r) (h₂ : c*u+d*v = s) :
    |y-v| ≤ (|c| * |residual1 a b x y r| + |a| * |residual2 c d x y s|) / |determinant a b c d| := by
  have hid := second_residual_identity a b c d x y u v
  rw [h₁,h₂] at hid
  change determinant a b c d*(y-v) = a*residual2 c d x y s-c*residual1 a b x y r at hid
  apply (le_div_iff₀ (abs_pos.mpr hd)).2
  calc
    |y-v| * |determinant a b c d| = |determinant a b c d*(y-v)| := by rw [abs_mul, mul_comm]
    _ = |a*residual2 c d x y s-c*residual1 a b x y r| := by rw [hid]
    _ ≤ |c| * |residual1 a b x y r| + |a| * |residual2 c d x y s| := by
      have h := abs_add_le (a*residual2 c d x y s) (-(c*residual1 a b x y r))
      simpa only [sub_eq_add_neg, abs_neg, abs_mul, add_comm] using h

end AxiomGeo.Linear2
