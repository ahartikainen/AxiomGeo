import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Petrophysics

/-- Ideal Archie model restricted to cementation and saturation exponents 2.
The material validity of Archie and general real exponents are not asserted. -/
def archie2 (a water porosity saturation : ℝ) : ℝ := a*water/(porosity*saturation)^2

theorem archie_positive (a water porosity saturation : ℝ)
    (ha : 0 < a) (hw : 0 < water) (hp : 0 < porosity) (hs : 0 < saturation) :
    0 < archie2 a water porosity saturation := by
  unfold archie2
  exact div_pos (mul_pos ha hw) (pow_pos (mul_pos hp hs) 2)

theorem equal_product_equivalence (a water p s q t : ℝ) (h : p*s=q*t) :
    archie2 a water p s = archie2 a water q t := by simp only [archie2,h]

theorem product_recovery (a water p s : ℝ) (ha : 0 < a) (hw : 0 < water) (hp : 0 < p) (hs : 0 < s) :
    a*water/archie2 a water p s = (p*s)^2 := by
  unfold archie2
  have hn : (p*s)^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (ne_of_gt hp) (ne_of_gt hs))
  have ha' := mul_ne_zero (ne_of_gt ha) (ne_of_gt hw)
  field_simp [hn,ha'] <;> ring

/-- Two physically admissible pore/saturation pairs give exactly the same
resistivity in this model even when the fluid properties are known. -/
theorem nonidentifiable_witness (a water : ℝ) :
    archie2 a water (1/4) 1 = archie2 a water (1/2) (1/2) := by
  apply equal_product_equivalence
  norm_num

def mix (f x y : ℝ) : ℝ := f*x+(1-f)*y

theorem mix_bounds (f x y : ℝ) (hf : 0 ≤ f) (hf1 : f ≤ 1) (hxy : x ≤ y) :
    x ≤ mix f x y ∧ mix f x y ≤ y := by
  unfold mix
  have h1 := mul_nonneg hf (sub_nonneg.mpr hxy)
  have h2 := mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hxy)
  constructor <;> nlinarith only [h1,h2]

theorem mix_recover_fraction (f x y : ℝ) (hxy : x ≠ y) : (mix f x y-y)/(x-y) = f := by
  unfold mix
  apply (div_eq_iff (sub_ne_zero.mpr hxy)).2
  ring

theorem equal_endmember_ambiguity (f g x : ℝ) : mix f x x = mix g x x := by
  unfold mix
  ring

end AxiomGeo.Petrophysics
