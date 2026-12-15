import AxiomGeo.L2.FiniteResidualBounds

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.MatchedTemplates
open FiniteResidualBounds
variable {I : Type} [Fintype I]

/-- Unweighted least-squares amplitude of a known template. Template norm
must be nonzero. This models matched-filter detection for a fixed finite
alignment, not blind phase retrieval or a probabilistic detection threshold. -/
def amplitude (y t : I → ℝ) : ℝ := dot y t/normSq t
def prediction (y t : I → ℝ) : I → ℝ := fun i => amplitude y t*t i
def error (y t : I → ℝ) (a : ℝ) : ℝ := normSq (fun i => y i-a*t i)

theorem error_expansion (y t : I → ℝ) (a : ℝ) : error y t a=normSq y-2*a*dot y t+a^2*normSq t := by
  unfold error normSq dot FiniteOperators.inner
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem amplitude_normal (y t : I → ℝ) (h : normSq t≠0) : amplitude y t*normSq t=dot y t := by
  unfold amplitude
  exact div_mul_cancel₀ _ h

theorem error_gap (y t : I → ℝ) (a : ℝ) (h : normSq t≠0) :
    error y t a-error y t (amplitude y t)=normSq t*(a-amplitude y t)^2 := by
  rw [error_expansion,error_expansion]
  have he := amplitude_normal y t h
  calc
    normSq y-2*a*dot y t+a^2*normSq t-(normSq y-2*amplitude y t*dot y t+(amplitude y t)^2*normSq t)=
      normSq t*(a-amplitude y t)^2+2*(a-amplitude y t)*(amplitude y t*normSq t-dot y t) := by ring
    _ = _ := by rw [he]; ring

theorem optimal_amplitude (y t : I → ℝ) (a : ℝ) (h : 0<normSq t) :
    error y t (amplitude y t)≤error y t a := by
  have hg := error_gap y t a (ne_of_gt h)
  linarith only [hg,mul_nonneg h.le (sq_nonneg (a-amplitude y t))]

theorem orthogonal_residual (y t : I → ℝ) (h : normSq t≠0) :
    dot (fun i => y i-prediction y t i) t=0 := by
  have hn := amplitude_normal y t h
  unfold prediction
  have he : dot (fun i => y i-amplitude y t*t i) t=dot y t-amplitude y t*normSq t := by
    unfold normSq dot FiniteOperators.inner
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [he,hn,sub_self]

theorem exact_amplitude (t : I → ℝ) (a : ℝ) (h : normSq t≠0) : amplitude (fun i => a*t i) t=a := by
  have he : dot (fun i => a*t i) t=a*normSq t := by
    unfold normSq dot FiniteOperators.inner; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  unfold amplitude; rw [he]; field_simp [h]

theorem score_bounded (y t : I → ℝ) : (dot y t)^2≤normSq y*normSq t := cauchy_schwarz_squared y t

end AxiomGeo.MatchedTemplates
