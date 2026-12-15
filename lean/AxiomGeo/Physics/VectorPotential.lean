import AxiomGeo.Physics.Potential

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.VectorPotential

/-- The inverse-distance potential and all three coordinate derivatives away
from a point source. k includes the physical sign and prefactor. -/
def radius (x y z : ℝ) : ℝ := Real.sqrt (x^2+y^2+z^2)

def potential (k x y z : ℝ) : ℝ := k*(radius x y z)⁻¹

theorem z_derivative (k x y z : ℝ) (h : 0 < x^2+y^2+z^2) :
    HasDerivAt (fun t => potential k x y t) (-k*z/(radius x y z)^3) z := by
  let r := Real.sqrt (x^2+y^2)
  have hr : r^2=x^2+y^2 := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hq : 0 < r^2+z^2 := by rw [hr]; exact h
  have hd := Potential.offset_potential_derivative k r z hq
  have he : Potential.offsetPotential k r = (fun t => potential k x y t) := by
    funext t
    unfold Potential.offsetPotential potential radius
    rw [hr]
  rw [he,hr] at hd
  exact hd

theorem x_derivative (k x y z : ℝ) (h : 0 < x^2+y^2+z^2) :
    HasDerivAt (fun t => potential k t y z) (-k*x/(radius x y z)^3) x := by
  have hq : 0 < y^2+z^2+x^2 := by linarith only [h]
  have hd := z_derivative k y z x hq
  have he : (fun t => potential k y z t) = (fun t => potential k t y z) := by
    funext t
    unfold potential radius
    rw [show y^2+z^2+t^2 = t^2+y^2+z^2 by ring]
  have hr : radius y z x = radius x y z := by
    unfold radius
    rw [show y^2+z^2+x^2 = x^2+y^2+z^2 by ring]
  rw [he,hr] at hd
  exact hd

theorem y_derivative (k x y z : ℝ) (h : 0 < x^2+y^2+z^2) :
    HasDerivAt (fun t => potential k x t z) (-k*y/(radius x y z)^3) y := by
  have hq : 0 < x^2+z^2+y^2 := by linarith only [h]
  have hd := z_derivative k x z y hq
  have he : (fun t => potential k x z t) = (fun t => potential k x t z) := by
    funext t
    unfold potential radius
    rw [show x^2+z^2+t^2 = x^2+t^2+z^2 by ring]
  have hr : radius x z y = radius x y z := by
    unfold radius
    rw [show x^2+z^2+y^2 = x^2+y^2+z^2 by ring]
  rw [he,hr] at hd
  exact hd

/-- Standard Cartesian vector dipole kernel, with positive radius. This
algebraic kernel is separate from the distributional magnetostatic source. -/
def dipoleComponent (k dotmr mcoord rcoord r : ℝ) : ℝ := k*(3*dotmr*rcoord/r^5-mcoord/r^3)

theorem dipole_axial (k moment z : ℝ) (hz : 0 < z) :
    dipoleComponent k (moment*z) moment z z = 2*k*moment/z^3 := by
  unfold dipoleComponent
  field_simp [ne_of_gt hz] <;> ring

theorem dipole_equatorial (k moment r : ℝ) :
    dipoleComponent k 0 moment 0 r = -k*moment/r^3 := by
  unfold dipoleComponent
  simp only [mul_zero,zero_mul,zero_div,zero_sub]
  ring

theorem dipole_linearity (k d1 d2 m1 m2 x r : ℝ) :
    dipoleComponent k (d1+d2) (m1+m2) x r =
      dipoleComponent k d1 m1 x r+dipoleComponent k d2 m2 x r := by
  unfold dipoleComponent
  ring

end AxiomGeo.VectorPotential
