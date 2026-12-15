import AxiomGeo.Physics.DebyeResponse

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.SpectralIPMixture
variable {I : Type} [Fintype I]

/-- Finite nonnegative Debye relaxation mixture, using exp(+i omega t).
The weights are assumed physical; this is not a universal Cole-Cole law. -/
def realPart (w tau : I → ℝ) (omega : ℝ) : ℝ := ∑ i, w i*DebyeResponse.inPhase (omega*tau i)

def imagPart (w tau : I → ℝ) (omega : ℝ) : ℝ := ∑ i, w i*DebyeResponse.quadrature (omega*tau i)

def totalWeight (w : I → ℝ) : ℝ := ∑ i, w i

theorem dc_real (w tau : I → ℝ) : realPart w tau 0 = totalWeight w := by
  simp [realPart,totalWeight,DebyeResponse.inPhase]

theorem dc_imag (w tau : I → ℝ) : imagPart w tau 0 = 0 := by
  simp [imagPart,DebyeResponse.quadrature]

theorem real_nonnegative (w tau : I → ℝ) (omega : ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ realPart w tau omega := by
  unfold realPart
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (DebyeResponse.positive_real _).le)

theorem real_at_most_dc (w tau : I → ℝ) (omega : ℝ) (hw : ∀ i, 0 ≤ w i) : realPart w tau omega ≤ totalWeight w := by
  unfold realPart totalWeight
  apply Finset.sum_le_sum
  intro i _
  have h : DebyeResponse.inPhase (omega*tau i) ≤ 1 := by
    unfold DebyeResponse.inPhase
    apply (div_le_iff₀ (DebyeResponse.den_positive _)).2
    nlinarith only [sq_nonneg (omega*tau i)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hw i)

theorem imaginary_nonpositive (w tau : I → ℝ) (omega : ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ tau i) (ho : 0 ≤ omega) : imagPart w tau omega ≤ 0 := by
  unfold imagPart
  exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
    (DebyeResponse.quadrature_sign _ (mul_nonneg ho (ht i))))

theorem frequency_scale_ambiguity (w tau : I → ℝ) (omega scale : ℝ) (hs : scale ≠ 0) :
    realPart w (fun i => tau i/scale) (scale*omega) = realPart w tau omega ∧
    imagPart w (fun i => tau i/scale) (scale*omega) = imagPart w tau omega := by
  constructor
  · unfold realPart; apply Finset.sum_congr rfl; intro i _
    rw [(DebyeResponse.frequency_time_tradeoff omega (tau i) scale hs).1]
  · unfold imagPart; apply Finset.sum_congr rfl; intro i _
    rw [(DebyeResponse.frequency_time_tradeoff omega (tau i) scale hs).2]

theorem weight_superposition (w v tau : I → ℝ) (omega : ℝ) :
    realPart (fun i => w i+v i) tau omega = realPart w tau omega+realPart v tau omega ∧
    imagPart (fun i => w i+v i) tau omega = imagPart w tau omega+imagPart v tau omega := by
  constructor <;> simp only [realPart,imagPart,add_mul,Finset.sum_add_distrib]

end AxiomGeo.SpectralIPMixture
