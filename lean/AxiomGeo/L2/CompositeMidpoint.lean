import AxiomGeo.L2.MidpointBound

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace AxiomGeo.CompositeMidpoint

/-- Finite prefix of a sequence of ordered panel endpoints. Repeated endpoints
are allowed. Each panel can have its own certified Lipschitz bound. -/
def estimate (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, MidpointBound.panel (x i) (x (i+1)) (f (MidpointBound.midpoint (x i) (x (i+1)))

def errorRadius (x L : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, MidpointBound.radius (x i) (x (i+1)) (L i)

theorem estimate_zero (f : ℝ → ℝ) (x : ℕ → ℝ) : estimate f x 0 = 0 := by simp [estimate]

theorem radius_nonnegative (x L : ℕ → ℝ) (n : ℕ) (hL : ∀ i, 0 ≤ L i) :
    0 ≤ errorRadius x L n := by
  unfold errorRadius
  exact Finset.sum_nonneg (fun i _ => MidpointBound.radius_nonnegative _ _ _ (hL i))

theorem prefix_integrable (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ)
    (hi : ∀ i, IntervalIntegrable f volume (x i) (x (i+1))) :
    IntervalIntegrable f volume (x 0) (x n) := by
  induction n with
  | zero => simp
  | succ n ih => exact ih.trans (hi n)

theorem integral_partition (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ)
    (hi : ∀ i, IntervalIntegrable f volume (x i) (x (i+1))) :
    (∫ t in x 0..x n, f t) = ∑ i ∈ Finset.range n, ∫ t in x i..x (i+1), f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals (prefix_integrable f x n hi) (hi n)).symm

/-- A composite real-integral certificate, proved by summing panel errors,
not by a numerical convergence test. Lipschitz data must be supplied. -/
theorem integral_error_bound (f : ℝ → ℝ) (x L : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i, x i ≤ x (i+1)) (hL : ∀ i, 0 ≤ L i)
    (hi : ∀ i, IntervalIntegrable f volume (x i) (x (i+1)))
    (hlip : ∀ i t, t ∈ Icc (x i) (x (i+1)) →
      |f t-f (MidpointBound.midpoint (x i) (x (i+1)))| ≤ L i * |t-MidpointBound.midpoint (x i) (x (i+1))|) :
    |(∫ t in x 0..x n, f t)-estimate f x n| ≤ errorRadius x L n := by
  induction n with
  | zero => simp [estimate, errorRadius]
  | succ n ih =>
    have hp := MidpointBound.midpoint_integral_bound f (x n) (x (n+1)) (L n) (hx n) (hL n) (hi n) (hlip n)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (prefix_integrable f x n hi) (hi n)
    unfold estimate errorRadius at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hsplit]
    let A : ℝ := ∫ t in x 0..x n, f t
    let B : ℝ := ∫ t in x n..x (n+1), f t
    let P : ℝ := ∑ i ∈ Finset.range n, MidpointBound.panel (x i) (x (i+1)) (f (MidpointBound.midpoint (x i) (x (i+1)))
    let Q := MidpointBound.panel (x n) (x (n+1)) (f (MidpointBound.midpoint (x n) (x (n+1)))
    change |A+B-(P+Q)| ≤ _
    rw [show A+B-(P+Q) = (A-P)+(B-Q) by ring]
    exact (abs_add_le _ _).trans (add_le_add ih hp)

end AxiomGeo.CompositeMidpoint
