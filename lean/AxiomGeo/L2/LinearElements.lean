import AxiomGeo.Physics.PolynomialField
import AxiomGeo.L2.ConservativeGraph

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace AxiomGeo.LinearElements

/-- P1 element on a positive-length interval, with affine shape functions.
Stiffness is integrated from the actual shape derivatives; this is not a
mesh convergence or general FEM existence result. -/
def leftShape (a b x : ℝ) : ℝ := (b-x)/(b-a)
def rightShape (a b x : ℝ) : ℝ := (x-a)/(b-a)
def interpolate (a b u v x : ℝ) : ℝ := u*leftShape a b x+v*rightShape a b x

theorem partition_unity (a b x : ℝ) (h : b-a ≠ 0) : leftShape a b x+rightShape a b x=1 := by
  unfold leftShape rightShape
  rw [← add_div,show b-x+(x-a)=b-a by ring,div_self h]

theorem nodal_values (a b u v : ℝ) (h : b-a ≠ 0) :
    interpolate a b u v a=u ∧ interpolate a b u v b=v := by
  simp [interpolate,leftShape,rightShape,h]

theorem linear_reproduction (a b m c x : ℝ) (h : b-a ≠ 0) :
    interpolate a b (m*a+c) (m*b+c) x=m*x+c := by
  unfold interpolate leftShape rightShape
  field_simp [h] <;> ring

theorem element_derivative (a b u v x : ℝ) (h : b-a ≠ 0) :
    HasDerivAt (interpolate a b u v) ((v-u)/(b-a)) x := by
  let m := (v-u)/(b-a)
  have he : interpolate a b u v=fun t => m*t+(u-m*a) := by
    funext t; unfold interpolate leftShape rightShape m
    field_simp [h] <;> ring
  rw [he]
  exact PolynomialField.affine_derivative m (u-m*a) x

def stiffness (a b k u v p q : ℝ) : ℝ :=
  ∫ x in a..b, k*deriv (interpolate a b u v) x*deriv (interpolate a b p q) x

theorem stiffness_exact (a b k u v p q : ℝ) (h : b-a ≠ 0) :
    stiffness a b k u v p q=k*(v-u)*(q-p)/(b-a) := by
  unfold stiffness
  have he : (fun x => k*deriv (interpolate a b u v) x*deriv (interpolate a b p q) x) =
      fun _ => k*((v-u)/(b-a))*((q-p)/(b-a)) := by
    funext x; rw [(element_derivative a b u v x h).deriv,(element_derivative a b p q x h).deriv]
  rw [he,intervalIntegral.integral_const,smul_eq_mul]
  field_simp [h] <;> ring

theorem stiffness_symmetric (a b k u v p q : ℝ) (h : b-a ≠ 0) :
    stiffness a b k u v p q=stiffness a b k p q u v := by
  rw [stiffness_exact _ _ _ _ _ _ _ h,stiffness_exact _ _ _ _ _ _ _ h]; ring

theorem energy_nonnegative (a b k u v : ℝ) (h : a<b) (hk : 0 ≤ k) :
    0 ≤ stiffness a b k u v u v := by
  rw [stiffness_exact _ _ _ _ _ _ _ (ne_of_gt (sub_pos.mpr h))]
  rw [show k*(v-u)*(v-u)=k*(v-u)^2 by ring]
  exact div_nonneg (mul_nonneg hk (sq_nonneg _)) (sub_nonneg.mpr h.le)

theorem energy_zero_iff_constant (a b k u v : ℝ) (h : a<b) (hk : 0<k) :
    stiffness a b k u v u v=0 ↔ u=v := by
  have hn := ne_of_gt (sub_pos.mpr h)
  rw [stiffness_exact _ _ _ _ _ _ _ hn]
  constructor
  · intro he
    have hz : k*(v-u)*(v-u)=0 := by
      have hh := (div_eq_iff hn).1 he; simpa using hh
    have hz' : v-u=0 := by
      rcases mul_eq_zero.mp hz with h1|h2
      · exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hk)
      · exact h2
    exact (sub_eq_zero.mp hz').symm
  · intro he; simp [he]

end AxiomGeo.LinearElements
