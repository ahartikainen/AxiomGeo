import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.SpectralCounts
open LinearIdentifiability
variable {I J : Type} [Fintype I] [Fintype J]

/-- Finite spectral response: expected counts from nonnegative emission
rates, response efficiencies, exposure and channel backgrounds. Independent
Poisson observations would be a separate distributional assumption. -/
def expected (R : I → J → ℝ) (activity : J → ℝ) (background : I → ℝ) (exposure : ℝ) : I → ℝ :=
  fun i => exposure*(forward R activity i+background i)

def efficiency (R : I → J → ℝ) (j : J) : ℝ := ∑ i, R i j

theorem expected_nonnegative (R : I → J → ℝ) (a : J → ℝ) (b : I → ℝ) (t : ℝ)
    (hR : ∀ i j, 0 ≤ R i j) (ha : ∀ j, 0 ≤ a j) (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t) (i : I) :
    0 ≤ expected R a b t i := by
  unfold expected forward
  exact mul_nonneg ht (add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hR i j) (ha j))) (hb i))

theorem zero_exposure (R : I → J → ℝ) (a : J → ℝ) (b : I → ℝ) : expected R a b 0 = fun _ => 0 := by
  funext i; simp [expected]

theorem total_signal (R : I → J → ℝ) (a : J → ℝ) : (∑ i, forward R a i) = ∑ j, efficiency R j*a j := by
  unfold forward efficiency
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]

theorem total_expected (R : I → J → ℝ) (a : J → ℝ) (b : I → ℝ) (t : ℝ) :
    (∑ i, expected R a b t i) = t*((∑ j, efficiency R j*a j)+(∑ i, b i)) := by
  unfold expected
  rw [← Finset.mul_sum, Finset.sum_add_distrib, total_signal]

theorem full_efficiency (R : I → J → ℝ) (a : J → ℝ) (h : ∀ j, efficiency R j=1) :
    (∑ i, forward R a i) = ∑ j, a j := by
  rw [total_signal]
  simp only [h,one_mul]

theorem null_ambiguity (R : I → J → ℝ) (a d : J → ℝ) (b : I → ℝ) (t : ℝ)
    (h : forward R d=fun _ => 0) : expected R (fun j => a j+d j) b t = expected R a b t := by
  unfold expected
  rw [forward_add,h]
  funext i; simp

theorem corrected_spectrum (R : I → J → ℝ) (a : J → ℝ) (b : I → ℝ) (t : ℝ)
    (ht : t ≠ 0) (i : I) : expected R a b t i/t-b i=forward R a i := by
  unfold expected
  have h : t*(forward R a i+b i)/t=forward R a i+b i := by
    apply (div_eq_iff ht).2; ring
  rw [h]; ring

theorem unmixing_unique (R : I → J → ℝ) (a a' : J → ℝ) (b : I → ℝ) (t : ℝ)
    (ht : t ≠ 0) (hR : Function.Injective (forward R)) (h : expected R a b t=expected R a' b t) : a=a' := by
  apply hR
  funext i
  have he := congrFun h i
  have ha := corrected_spectrum R a b t ht i
  have hb := corrected_spectrum R a' b t ht i
  rw [he] at ha
  exact ha.symm.trans hb

theorem efficiency_activity_tradeoff (R : I → J → ℝ) (a : J → ℝ) (b : I → ℝ) (t s : ℝ) (hs : s ≠ 0) :
    expected (fun i j => s*R i j) (fun j => a j/s) b t = expected R a b t := by
  have he : forward (fun i j => s*R i j) (fun j => a j/s) = forward R a := by
    funext i
    unfold forward
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hs] <;> ring
  unfold expected
  rw [he]

end AxiomGeo.SpectralCounts
