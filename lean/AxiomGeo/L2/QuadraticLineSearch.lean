import AxiomGeo.L2.GeneralRegularization

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.QuadraticLineSearch
open LinearIdentifiability GeneralRegularization
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- Exact directional minimization of the finite weighted quadratic objective.
A direction is supplied; this is not a proof of global convergence of
steepest descent, CG, or a nonlinear line search. -/
def step (c e : ℝ) : ℝ := -c/e

theorem forward_scale (A : I→J→ℝ) (d : J→ℝ) (a : ℝ) :
    forward A (fun j => a*d j)=fun i => a*forward A d i := by
  funext i; unfold forward; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

theorem energy_scale (A : I→J→ℝ) (R : K→J→ℝ) (w : I→ℝ) (v : K→ℝ) (d : J→ℝ) (a : ℝ) :
    energy A R w v (fun j => a*d j)=a^2*energy A R w v d := by
  unfold energy; rw [forward_scale,forward_scale,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

theorem cross_scale (A : I→J→ℝ) (R : K→J→ℝ) (w y : I→ℝ) (v z : K→ℝ) (x d : J→ℝ) (a : ℝ) :
    cross A R w y v z x (fun j => a*d j)=a*cross A R w y v z x d := by
  unfold cross; rw [forward_scale,forward_scale,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

theorem line_expansion (A : I→J→ℝ) (R : K→J→ℝ) (w y : I→ℝ) (v z : K→ℝ) (x d : J→ℝ) (a : ℝ) :
    loss A R w y v z (fun j => x j+a*d j)=loss A R w y v z x+
      2*a*cross A R w y v z x d+a^2*energy A R w v d := by
  rw [loss_expansion,cross_scale,energy_scale]; ring

theorem step_normal (c e : ℝ) (he : e≠0) : e*step c e = -c := by
  unfold step; rw [mul_comm e,div_mul_cancel₀ _ he]

theorem line_gap (c e a : ℝ) (he : e≠0) :
    (2*a*c+e*a^2)-(2*step c e*c+e*(step c e)^2)=e*(a-step c e)^2 := by
  have h := step_normal c e he
  have h1 := congrArg (fun x : ℝ => x*(a-step c e)) h
  nlinarith only [h1]

theorem minimum (c e a : ℝ) (he : 0<e) :
    2*step c e*c+e*(step c e)^2≤2*a*c+e*a^2 := by
  linarith only [line_gap c e a (ne_of_gt he),mul_nonneg he.le (sq_nonneg (a-step c e))]

theorem strict_decrease (c e : ℝ) (he : 0<e) (hc : c≠0) : 2*step c e*c+e*(step c e)^2<0 := by
  have hs : step c e≠0 := by
    intro h; have hn := step_normal c e (ne_of_gt he); rw [h,mul_zero] at hn
    exact hc (by linarith only [hn])
  have hp : 0<e*(0-step c e)^2 := mul_pos he (sq_pos_of_ne_zero (by simpa using hs))
  have hg := line_gap c e 0 (ne_of_gt he)
  have heq : 2*(0:ℝ)*c+e*(0:ℝ)^2=0 := by ring
  rw [heq] at hg
  linarith only [hg,hp]

theorem exact_line_minimizer (A : I→J→ℝ) (R : K→J→ℝ) (w y : I→ℝ) (v z : K→ℝ) (x d : J→ℝ)
    (he : 0<energy A R w v d) (a : ℝ) :
    loss A R w y v z (fun j => x j+step (cross A R w y v z x d) (energy A R w v d)*d j)≤
      loss A R w y v z (fun j => x j+a*d j) := by
  rw [line_expansion,line_expansion]
  have h := minimum (cross A R w y v z x d) (energy A R w v d) a he
  linarith only [h]

end AxiomGeo.QuadraticLineSearch
