import AxiomGeo.L2.GaussianDensity

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace AxiomGeo.ComplexLikelihood

/-- Independent equal-precision real and imaginary residuals. The density
is with respect to the product of real Lebesgue measures. The checked
normalization is an iterated integral; complex correlated/noncircular
noise and arbitrary covariance are separate contracts. -/
def energy (x y : ℝ) : ℝ := x^2+y^2
def density (b x y : ℝ) : ℝ := GaussianDensity.density b x*GaussianDensity.density b y

theorem energy_nonnegative (x y : ℝ) : 0≤energy x y := add_nonneg (sq_nonneg x) (sq_nonneg y)

theorem energy_zero_iff (x y : ℝ) : energy x y=0 ↔ x=0 ∧ y=0 := by
  unfold energy
  constructor
  · intro h
    have hx : x^2=0 := by linarith only [h,sq_nonneg x,sq_nonneg y]
    have hy : y^2=0 := by linarith only [h,sq_nonneg x,sq_nonneg y]
    rw [pow_two] at hx hy
    exact ⟨(mul_eq_zero.mp hx).elim id id,(mul_eq_zero.mp hy).elim id id⟩
  · intro h; rw [h.1,h.2]; norm_num

theorem rotation_invariance (x y c s : ℝ) (h : c^2+s^2=1) :
    energy (c*x-s*y) (s*x+c*y)=energy x y := by
  unfold energy
  calc
    (c*x-s*y)^2+(s*x+c*y)^2=(c^2+s^2)*(x^2+y^2) := by ring
    _ = _ := by rw [h,one_mul]

theorem positive_density (b x y : ℝ) (hb : 0<b) : 0<density b x y :=
  mul_pos (GaussianDensity.density_positive b x hb) (GaussianDensity.density_positive b y hb)

theorem density_radial (b x y : ℝ) :
    density b x y=((GaussianDensity.normalizer b)⁻¹)^2*Real.exp (-b*energy x y) := by
  unfold density GaussianDensity.density energy
  rw [show -b*(x^2+y^2)=-b*x^2+(-b*y^2) by ring,Real.exp_add]
  ring

theorem density_rotation (b x y c s : ℝ) (h : c^2+s^2=1) :
    density b (c*x-s*y) (s*x+c*y)=density b x y := by
  rw [density_radial,density_radial,rotation_invariance x y c s h]

theorem normalized_inner (b x : ℝ) (hb : 0<b) : (∫ y : ℝ, density b x y)=GaussianDensity.density b x := by
  unfold density
  rw [integral_const_mul,GaussianDensity.density_normalized b hb,mul_one]

theorem normalized_iterated (b : ℝ) (hb : 0<b) : (∫ x : ℝ, ∫ y : ℝ, density b x y)=1 := by
  have h : (fun x : ℝ => ∫ y : ℝ, density b x y)=GaussianDensity.density b := by
    funext x; exact normalized_inner b x hb
  rw [h,GaussianDensity.density_normalized b hb]

end AxiomGeo.ComplexLikelihood
