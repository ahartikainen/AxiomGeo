import AxiomGeo.L2.CalibrationBounds

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.CalibrationModels

/-- Increasing quadratic sensor model on the nonnegative input range. -/
def quadratic (gain curvature bias x : ℝ) : ℝ := bias+gain*x+curvature*x^2

theorem quadratic_difference (g c b x y : ℝ) :
    quadratic g c b y-quadratic g c b x = (y-x)*(g+c*(x+y)) := by
  unfold quadratic
  ring

theorem quadratic_strictly_increasing (g c b x y : ℝ) (hg : 0 < g) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hxy : x < y) : quadratic g c b x < quadratic g c b y := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hp : 0 < g+c*(x+y) := add_pos_of_pos_of_nonneg hg (mul_nonneg hc (add_nonneg hx hy))
  have hd := mul_pos (sub_pos.mpr hxy) hp
  rw [← quadratic_difference g c b x y] at hd
  exact sub_pos.mp hd

theorem quadratic_injective_nonnegative (g c b x y : ℝ) (hg : 0 < g) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : quadratic g c b x = quadratic g c b y) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((ne_of_lt (quadratic_strictly_increasing g c b x y hg hc hx h)) he)
  · exact h
  · exact False.elim ((ne_of_lt (quadratic_strictly_increasing g c b y x hg hc hy h)) he.symm)

/-- Upper saturation alone destroys injectivity even if the unsaturated
response was perfectly calibrated. -/
def clipUpper (limit x : ℝ) : ℝ := min limit x

theorem unsaturated_identity (limit x : ℝ) (h : x ≤ limit) : clipUpper limit x = x := min_eq_right h

theorem saturated_identity (limit x : ℝ) (h : limit ≤ x) : clipUpper limit x = limit := min_eq_left h

theorem saturated_noninjective (limit : ℝ) : Not (Function.Injective (clipUpper limit)) := by
  intro h
  have he : clipUpper limit limit = clipUpper limit (limit+1) := by
    rw [saturated_identity limit limit le_rfl,saturated_identity limit (limit+1) (by linarith)]
  have hz := h he
  linarith

def clock (gain offset t : ℝ) : ℝ := gain*t+offset

theorem common_clock_offset_cancels (g b t s : ℝ) : clock g b t-clock g b s = g*(t-s) := by
  unfold clock
  ring

theorem relative_clock_correction (g b t s : ℝ) (hg : g ≠ 0) :
    (clock g b t-clock g b s)/g = t-s := by
  rw [common_clock_offset_cancels]
  apply (div_eq_iff hg).2
  ring

end AxiomGeo.CalibrationModels
