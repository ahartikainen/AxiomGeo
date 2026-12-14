import AxiomGeo.L2.Noise

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.LinearInverse

/-- A finite collection of independent weighted observations of a scalar
coefficient. The regularizer is centred at prior, with weight penalty. -/
def curvature {I : Type} [Fintype I] (a w : I → ℝ) (penalty : ℝ) : ℝ :=
  (∑ i, w i * (a i)^2) + penalty

def rhs {I : Type} [Fintype I] (a w y : I → ℝ) (penalty prior : ℝ) : ℝ :=
  (∑ i, w i * a i * y i) + penalty * prior

def loss {I : Type} [Fintype I] (a w y : I → ℝ) (penalty prior x : ℝ) : ℝ :=
  (∑ i, w i * (a i*x-y i)^2) + penalty*(x-prior)^2

def solution {I : Type} [Fintype I] (a w y : I → ℝ) (penalty prior : ℝ) : ℝ :=
  rhs a w y penalty prior / curvature a w penalty

variable {I : Type} [Fintype I]

theorem curvature_nonnegative (a w : I → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 ≤ p) : 0 ≤ curvature a w p := by
  unfold curvature
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) hp

theorem curvature_positive (a w : I → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < p) : 0 < curvature a w p := by
  unfold curvature
  have h : 0 ≤ ∑ i, w i * (a i)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  linarith

theorem loss_nonnegative (a w y : I → ℝ) (p m x : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 ≤ p) : 0 ≤ loss a w y p m x := by
  unfold loss
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (mul_nonneg hp (sq_nonneg _))

theorem solution_normal_equation (a w y : I → ℝ) (p m : ℝ)
    (hc : curvature a w p ≠ 0) :
    curvature a w p * solution a w y p m = rhs a w y p m := by
  unfold solution
  field_simp [hc] <;> ring

/-- Expansion of the objective around any candidate. No numerical optimizer
or probability-normalization assumption is needed. -/
theorem loss_expansion (a w y : I → ℝ) (p m x z : ℝ) :
    loss a w y p m x = loss a w y p m z +
      2*(curvature a w p*z-rhs a w y p m)*(x-z) + curvature a w p*(x-z)^2 := by
  have hsum : (∑ i, w i * (a i*x-y i)^2) =
      (∑ i, w i * (a i*z-y i)^2) +
      (∑ i, w i * (a i)^2) * (2*z*(x-z)+(x-z)^2) -
      (∑ i, w i * a i * y i) * (2*(x-z)) := by
    calc
      _ = ∑ i, (w i*(a i*z-y i)^2 +
          w i*(a i)^2*(2*z*(x-z)+(x-z)^2) - w i*a i*y i*(2*(x-z))) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  unfold loss curvature rhs
  rw [hsum]
  ring

theorem solution_gap (a w y : I → ℝ) (p m x : ℝ)
    (hc : curvature a w p ≠ 0) :
    loss a w y p m x = loss a w y p m (solution a w y p m) +
      curvature a w p*(x-solution a w y p m)^2 := by
  rw [loss_expansion a w y p m x (solution a w y p m), solution_normal_equation _ _ _ _ _ hc]
  ring

theorem solution_minimizes (a w y : I → ℝ) (p m x : ℝ)
    (hc : 0 < curvature a w p) : loss a w y p m (solution a w y p m) ≤ loss a w y p m x := by
  rw [solution_gap a w y p m x (ne_of_gt hc)]
  have h := mul_nonneg hc.le (sq_nonneg (x-solution a w y p m))
  linarith

theorem solution_unique (a w y : I → ℝ) (p m x : ℝ) (hc : 0 < curvature a w p)
    (h : loss a w y p m x = loss a w y p m (solution a w y p m)) :
    x = solution a w y p m := by
  rw [solution_gap a w y p m x (ne_of_gt hc)] at h
  have hp : curvature a w p*(x-solution a w y p m)^2 = 0 := by linarith
  have hs := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hc)
  rw [pow_two] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id)

/-- A loss gap is a rigorous real-arithmetic distance certificate when
curvature is positive; not a posterior credible interval. -/
theorem squared_error_certificate (a w y : I → ℝ) (p m x budget : ℝ)
    (hc : 0 < curvature a w p)
    (h : loss a w y p m x - loss a w y p m (solution a w y p m) ≤ budget) :
    (x-solution a w y p m)^2 ≤ budget / curvature a w p := by
  rw [solution_gap a w y p m x (ne_of_gt hc)] at h
  apply (le_div_iff₀ hc).2
  nlinarith only [h]

/-- Matrix-free two-parameter normal equations. These are sufficient for
minimization of a convex quadratic, with explicit determinant conditions
for unique recovery. -/
def quadratic (a b c d e x y : ℝ) : ℝ := a*x^2 + 2*b*x*y + c*y^2 - 2*d*x - 2*e*y

def determinant (a b c : ℝ) : ℝ := a*c-b^2

def solveX (a b c d e : ℝ) : ℝ := (c*d-b*e)/determinant a b c

def solveY (a b c d e : ℝ) : ℝ := (a*e-b*d)/determinant a b c

theorem normal_x (a b c d e : ℝ) (h : determinant a b c ≠ 0) :
    a*solveX a b c d e+b*solveY a b c d e = d := by
  unfold solveX solveY
  field_simp [h] <;> simp only [determinant] <;> ring

theorem normal_y (a b c d e : ℝ) (h : determinant a b c ≠ 0) :
    b*solveX a b c d e+c*solveY a b c d e = e := by
  unfold solveX solveY
  field_simp [h] <;> simp only [determinant] <;> ring

theorem quadratic_gap (a b c d e x y u v : ℝ)
    (hx : a*u+b*v=d) (hy : b*u+c*v=e) :
    quadratic a b c d e x y - quadratic a b c d e u v =
      a*(x-u)^2+2*b*(x-u)*(y-v)+c*(y-v)^2 := by
  rw [← hx, ← hy]
  unfold quadratic
  ring

theorem positive_quadratic (a b c x y : ℝ) (ha : 0 < a) (hd : 0 < determinant a b c) :
    0 ≤ a*x^2+2*b*x*y+c*y^2 := by
  have he : a*x^2+2*b*x*y+c*y^2 = ((a*x+b*y)^2+determinant a b c*y^2)/a := by
    field_simp [ne_of_gt ha] <;> simp only [determinant] <;> ring
  rw [he]
  exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))) ha.le

theorem quadratic_solution_minimum (a b c d e x y : ℝ)
    (ha : 0 < a) (hd : 0 < determinant a b c) :
    quadratic a b c d e (solveX a b c d e) (solveY a b c d e) ≤ quadratic a b c d e x y := by
  have hg := quadratic_gap a b c d e x y _ _
    (normal_x a b c d e (ne_of_gt hd)) (normal_y a b c d e (ne_of_gt hd))
  have hp := positive_quadratic a b c (x-solveX a b c d e) (y-solveY a b c d e) ha hd
  nlinarith only [hg, hp]

/-- Strict positivity except at the origin follows by completing the square. -/
theorem positive_quadratic_zero (a b c x y : ℝ) (ha : 0 < a)
    (hd : 0 < determinant a b c) (h : a*x^2+2*b*x*y+c*y^2 = 0) : x = 0 ∧ y = 0 := by
  have he : a*(a*x^2+2*b*x*y+c*y^2) = (a*x+b*y)^2+determinant a b c*y^2 := by
    unfold determinant
    ring
  rw [h, mul_zero] at he
  have h1 := sq_nonneg (a*x+b*y)
  have h2 := mul_nonneg hd.le (sq_nonneg y)
  have hy0 : determinant a b c*y^2 = 0 := by nlinarith only [he, h1, h2]
  have hy2 := (mul_eq_zero.mp hy0).resolve_left (ne_of_gt hd)
  rw [pow_two] at hy2
  have hy : y = 0 := (mul_eq_zero.mp hy2).elim id id
  have hx2 : (a*x+b*y)^2 = 0 := by nlinarith only [he, hy0]
  rw [pow_two] at hx2
  have hx0 : a*x+b*y = 0 := (mul_eq_zero.mp hx2).elim id id
  rw [hy, mul_zero, add_zero] at hx0
  exact ⟨(mul_eq_zero.mp hx0).resolve_left (ne_of_gt ha), hy⟩

theorem quadratic_solution_unique (a b c d e x y : ℝ)
    (ha : 0 < a) (hd : 0 < determinant a b c)
    (he : quadratic a b c d e x y = quadratic a b c d e (solveX a b c d e) (solveY a b c d e)) :
    x = solveX a b c d e ∧ y = solveY a b c d e := by
  have hg := quadratic_gap a b c d e x y _ _
    (normal_x a b c d e (ne_of_gt hd)) (normal_y a b c d e (ne_of_gt hd))
  rw [he, sub_self] at hg
  have hz := positive_quadratic_zero a b c (x-solveX a b c d e) (y-solveY a b c d e) ha hd hg.symm
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

/-- Relative Gaussian posterior kernel for a scalar linear model with known
positive precision and centred quadratic prior. This is a shape identity;
normalization and the posterior probability law are not asserted here. -/
theorem gaussian_kernel_ratio (a w y : I → ℝ) (p m x : ℝ)
    (hc : 0 < curvature a w p) :
    Real.exp (-loss a w y p m x/2) =
      Real.exp (-loss a w y p m (solution a w y p m)/2) *
      Real.exp (-(curvature a w p)*(x-solution a w y p m)^2/2) := by
  rw [← Real.exp_add]
  congr 1
  rw [solution_gap a w y p m x (ne_of_gt hc)]
  ring

end AxiomGeo.LinearInverse
