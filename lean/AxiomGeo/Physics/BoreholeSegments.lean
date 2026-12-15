import AxiomGeo.L2.FiniteResidualBounds

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.BoreholeSegments
open FiniteResidualBounds
variable {I : Type} [Fintype I]

/-- Piecewise-affine trajectory segment with normalized parameter t in [0,1].
This is independent of surveyed CRS and handles arbitrary finite Cartesian
coordinates; measured depth must be supplied by a consistent trajectory model. -/
def point (a b : I → ℝ) (t : ℝ) : I → ℝ := fun i => a i+t*(b i-a i)

theorem start (a b : I → ℝ) : point a b 0=a := by funext i; simp [point]
theorem finish (a b : I → ℝ) : point a b 1=b := by funext i; unfold point; ring

theorem reverse (a b : I → ℝ) (t : ℝ) : point b a (1-t)=point a b t := by funext i; unfold point; ring

theorem coordinate_bounds (a b : I → ℝ) (i : I) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    min (a i) (b i)≤point a b t i ∧ point a b t i≤max (a i) (b i) := by
  unfold point
  rcases le_total (a i) (b i) with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor
    · nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]
    · nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]

theorem squared_displacement (a b : I → ℝ) (s t : ℝ) :
    normSq (fun i => point a b s i-point a b t i)=(s-t)^2*normSq (fun i => b i-a i) := by
  unfold normSq dot FiniteOperators.inner point
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem subsegment (a b : I → ℝ) (s t r : ℝ) : point (point a b s) (point a b t) r=point a b (s+r*(t-s)) := by
  funext i; unfold point; ring

theorem injective_parameter (a b : I → ℝ) (h : a≠b) : Function.Injective (point a b) := by
  intro s t he
  have hn : 0<normSq (fun i => b i-a i) := by
    have hz : normSq (fun i => b i-a i)≠0 := by
      intro hzero; apply h
      have hd := (normSq_zero_iff (fun i => b i-a i)).1 hzero
      funext i; exact (sub_eq_zero.mp (congrFun hd i)).symm
    exact lt_of_le_of_ne (normSq_nonnegative _) (Ne.symm hz)
  have hs := squared_displacement a b s t
  rw [he] at hs
  simp only [sub_self] at hs
  have hz : normSq (fun _ : I => 0)=0 := (normSq_zero_iff _).2 rfl
  rw [hz] at hs
  have hsq := (mul_eq_zero.mp hs.symm).resolve_right (ne_of_gt hn)
  rw [pow_two] at hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)

end AxiomGeo.BoreholeSegments
