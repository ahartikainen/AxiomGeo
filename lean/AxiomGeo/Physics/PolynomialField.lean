import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.PolynomialField

/-- Cartesian quadratic potential with arbitrary diagonal and mixed terms.
The derivatives below are actual real coordinate derivatives. This supplies
manufactured solutions for Poisson/Laplace and mixed-derivative checks. -/
def potential (a b c d e f g h i k x y z : ℝ) : ℝ :=
  a*x^2+b*y^2+c*z^2+d*x*y+e*y*z+f*z*x+g*x+h*y+i*z+k

theorem affine_derivative (a b x : ℝ) : HasDerivAt (fun t : ℝ => a*t+b) a x := by
  have h : HasDerivAt (fun t : ℝ => a*t) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  exact h.add_const b

theorem quadratic_derivative (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a*t^2+b*t+c) (2*a*x+b) x := by
  have hpow : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    convert (hasDerivAt_id' x).pow 2 using 1 <;> simp
  have h1 := hpow.const_mul a
  have h2 := affine_derivative b 0 x
  have h3 := (h1.add h2).add_const c
  -- State the pointwise function equality separately from scalar arithmetic.
  convert h3 using 1 <;> first | (funext t; simp only [Pi.add_apply,add_zero] <;> ring) | ring

theorem dx (a b c d e f g h i k x y z : ℝ) :
    HasDerivAt (fun t => potential a b c d e f g h i k t y z) (2*a*x+d*y+f*z+g) x := by
  have hq := quadratic_derivative a (d*y+f*z+g) (b*y^2+c*z^2+e*y*z+h*y+i*z+k) x
  convert hq using 1 <;> first | (funext t; unfold potential; ring) | ring

theorem dy (a b c d e f g h i k x y z : ℝ) :
    HasDerivAt (fun t => potential a b c d e f g h i k x t z) (2*b*y+d*x+e*z+h) y := by
  have hq := quadratic_derivative b (d*x+e*z+h) (a*x^2+c*z^2+f*z*x+g*x+i*z+k) y
  convert hq using 1 <;> first | (funext t; unfold potential; ring) | ring

theorem dz (a b c d e f g h i k x y z : ℝ) :
    HasDerivAt (fun t => potential a b c d e f g h i k x y t) (2*c*z+e*y+f*x+i) z := by
  have hq := quadratic_derivative c (e*y+f*x+i) (a*x^2+b*y^2+d*x*y+g*x+h*y+k) z
  convert hq using 1 <;> first | (funext t; unfold potential; ring) | ring

def laplacian (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => F t y z) s) x+
  deriv (fun s => deriv (fun t => F x t z) s) y+
  deriv (fun s => deriv (fun t => F x y t) s) z

theorem laplacian_quadratic (a b c d e f g h i k x y z : ℝ) :
    laplacian (potential a b c d e f g h i k) x y z=2*(a+b+c) := by
  unfold laplacian
  have hx : (fun s => deriv (fun t => potential a b c d e f g h i k t y z) s) =
      (fun s => (2*a)*s+(d*y+f*z+g)) := by
    funext s; rw [(dx a b c d e f g h i k s y z).deriv]; ring
  have hy : (fun s => deriv (fun t => potential a b c d e f g h i k x t z) s) =
      (fun s => (2*b)*s+(d*x+e*z+h)) := by
    funext s; rw [(dy a b c d e f g h i k x s z).deriv]; ring
  have hz : (fun s => deriv (fun t => potential a b c d e f g h i k x y t) s) =
      (fun s => (2*c)*s+(e*y+f*x+i)) := by
    funext s; rw [(dz a b c d e f g h i k x y s).deriv]; ring
  rw [hx,hy,hz,(affine_derivative _ _ x).deriv,(affine_derivative _ _ y).deriv,
    (affine_derivative _ _ z).deriv]
  ring

theorem harmonic_iff (a b c d e f g h i k x y z : ℝ) :
    laplacian (potential a b c d e f g h i k) x y z=0 ↔ a+b+c=0 := by
  rw [laplacian_quadratic]; constructor <;> intro H <;> linarith only [H]

theorem mixed_xy (a b c d e f g h i k x y z : ℝ) :
    deriv (fun s => deriv (fun t => potential a b c d e f g h i k t s z) x) y=d ∧
    deriv (fun s => deriv (fun t => potential a b c d e f g h i k s t z) y) x=d := by
  have hx : (fun s => deriv (fun t => potential a b c d e f g h i k t s z) x) =
      (fun s => d*s+(2*a*x+f*z+g)) := by
    funext s; rw [(dx a b c d e f g h i k x s z).deriv]; ring
  have hy : (fun s => deriv (fun t => potential a b c d e f g h i k s t z) y) =
      (fun s => d*s+(2*b*y+e*z+h)) := by
    funext s; rw [(dy a b c d e f g h i k s y z).deriv]; ring
  rw [hx,hy,(affine_derivative _ _ y).deriv,(affine_derivative _ _ x).deriv]
  exact ⟨rfl,rfl⟩

end AxiomGeo.PolynomialField
