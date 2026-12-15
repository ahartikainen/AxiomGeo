import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.SpatialPrediction
variable {I J : Type} [Fintype I] [Fintype J]

/-- Finite feature covariance and a linear predictor of a target represented
in the same feature space. The finite covariance is valid for nonnegative
feature variances, regardless of spatial sample layout. -/
def kernel (phi : I → J → ℝ) (variance : J → ℝ) (i k : I) : ℝ := ∑ j, variance j*phi i j*phi k j

def prediction (w y : I → ℝ) : ℝ := ∑ i, w i*y i

def residualFeature (phi : I → J → ℝ) (target : J → ℝ) (w : I → ℝ) (j : J) : ℝ :=
  (∑ i, w i*phi i j)-target j

def predictionVariance (phi : I → J → ℝ) (target variance : J → ℝ) (noise w : I → ℝ) : ℝ :=
  (∑ j, variance j*(residualFeature phi target w j)^2)+(∑ i, noise i*(w i)^2)

theorem kernel_symmetric (phi : I → J → ℝ) (v : J → ℝ) (i k : I) : kernel phi v i k=kernel phi v k i := by
  unfold kernel; apply Finset.sum_congr rfl; intro j _; ring

theorem unbiased_constant (w : I → ℝ) (a : ℝ) (hw : (∑ i, w i)=1) : prediction w (fun _ => a)=a := by
  unfold prediction
  rw [← Finset.sum_mul,hw,one_mul]

theorem constant_offset_equivariance (w y : I → ℝ) (a : ℝ) (hw : (∑ i, w i)=1) :
    prediction w (fun i => y i+a)=prediction w y+a := by
  unfold prediction
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul]

theorem prediction_variance_nonnegative (phi : I → J → ℝ) (target v : J → ℝ) (noise w : I → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hn : ∀ i, 0 ≤ noise i) : 0 ≤ predictionVariance phi target v noise w := by
  unfold predictionVariance
  exact add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (sq_nonneg _)))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hn i) (sq_nonneg _)))

theorem exact_feature_prediction (phi : I → J → ℝ) (target v : J → ℝ) (w : I → ℝ)
    (h : ∀ j, residualFeature phi target w j=0) : predictionVariance phi target v (fun _ => 0) w=0 := by
  simp [predictionVariance,h]

theorem noise_floor (phi : I → J → ℝ) (target v : J → ℝ) (noise w : I → ℝ)
    (hv : ∀ j, 0 ≤ v j) : (∑ i, noise i*(w i)^2) ≤ predictionVariance phi target v noise w := by
  unfold predictionVariance
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (sq_nonneg _)))

/-- Scalar noisy observation conditioning: explicit Schur-complement
variance, conditional on a positive observation variance. No GP inference
or AxiomGP implementation is asserted here. -/
def conditionalVariance (prior cov obs : ℝ) : ℝ := prior-cov^2/obs

theorem conditional_variance_nonnegative (prior cov obs : ℝ) (ho : 0 < obs) (h : cov^2 ≤ prior*obs) :
    0 ≤ conditionalVariance prior cov obs := by
  unfold conditionalVariance
  exact sub_nonneg.mpr ((div_le_iff₀ ho).2 h)

theorem conditional_variance_at_most_prior (prior cov obs : ℝ) (ho : 0 < obs) :
    conditionalVariance prior cov obs ≤ prior := by
  unfold conditionalVariance
  exact sub_le_self _ (div_nonneg (sq_nonneg _) ho.le)

theorem prediction_error_square_completion (prior cov obs w : ℝ) (ho : obs ≠ 0) :
    prior-2*w*cov+w^2*obs=conditionalVariance prior cov obs+obs*(w-cov/obs)^2 := by
  unfold conditionalVariance
  field_simp [ho] <;> ring

theorem scalar_optimal_prediction (prior cov obs w : ℝ) (ho : 0 < obs) :
    conditionalVariance prior cov obs ≤ prior-2*w*cov+w^2*obs := by
  rw [prediction_error_square_completion prior cov obs w (ne_of_gt ho)]
  exact le_add_of_nonneg_right (mul_nonneg ho.le (sq_nonneg _))

end AxiomGeo.SpatialPrediction
