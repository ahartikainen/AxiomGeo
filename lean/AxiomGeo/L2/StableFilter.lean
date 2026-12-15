import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.StableFilter

/-- Scalar first-order causal recursive filter, with specified initial state.
The error estimates are exact-real bounds, not floating-point estimates. -/
def step (a b previous input : ℝ) : ℝ := a*previous+b*input

def run (a b : ℝ) (u : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n+1 => step a b (run a b u initial n) (u n)

theorem fixed_point (a b x u : ℝ) (h : (1-a)*x=b*u) : step a b x u=x := by
  unfold step; nlinarith only [h]

theorem fixed_point_formula (a b u : ℝ) (ha : a ≠ 1) : step a b (b*u/(1-a)) u=b*u/(1-a) := by
  apply fixed_point
  have h : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have he : (b*u/(1-a))*(1-a)=b*u :=
    ((div_eq_iff h).1 (rfl : b*u/(1-a)=b*u/(1-a))).symm
  rw [mul_comm (1-a), he]

theorem difference_same_input (a b x y u : ℝ) : step a b x u-step a b y u=a*(x-y) := by
  unfold step; ring

theorem initial_error (a b : ℝ) (u : ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    run a b u x n-run a b u y n=a^n*(x-y) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    change step a b (run a b u x n) (u n)-step a b (run a b u y n) (u n)=a^(n+1)*(x-y)
    rw [difference_same_input,ih,pow_succ]
    ring

theorem initial_abs_error (a b : ℝ) (u : ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    |run a b u x n-run a b u y n|=|a|^n*|x-y| := by
  rw [initial_error,abs_mul,abs_pow]

theorem step_error (a b x y u v : ℝ) :
    |step a b x u-step a b y v| ≤ |a| * |x-y|+|b| * |u-v| := by
  have he : step a b x u-step a b y v=a*(x-y)+b*(u-v) := by unfold step; ring
  rw [he]
  simpa only [abs_mul] using abs_add_le (a*(x-y)) (b*(u-v))

theorem invariant_error_envelope (a b x y u v E D : ℝ)
    (hx : |x-y| ≤ E) (hu : |u-v| ≤ D) (hc : |a| * E+|b| * D ≤ E) :
    |step a b x u-step a b y v| ≤ E := by
  exact (step_error a b x y u v).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg a))
      (mul_le_mul_of_nonneg_left hu (abs_nonneg b))).trans hc)

theorem run_error_envelope (a b x y E D : ℝ) (u v : ℕ → ℝ)
    (hx : |x-y| ≤ E) (hu : ∀ n, |u n-v n| ≤ D) (hc : |a| * E+|b| * D ≤ E) (n : ℕ) :
    |run a b u x n-run a b v y n| ≤ E := by
  induction n with
  | zero => exact hx
  | succ n ih => exact invariant_error_envelope a b _ _ _ _ E D ih (hu n) hc

end AxiomGeo.StableFilter
