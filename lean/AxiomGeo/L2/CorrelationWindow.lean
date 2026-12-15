import AxiomGeo.L2.Convolution
import AxiomGeo.L2.MatchedTemplates

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.CorrelationWindow

/-- Finite real input window and a template indexed by integer sample
position, with an explicit signed lag. Template values outside its own
support must be supplied as zero by the caller. No periodic wrapping. -/
def correlation {n : ℕ} (x : Fin n→ℝ) (template : ℤ→ℝ) (lag : ℤ) : ℝ :=
  ∑ j : Fin n, x j*template ((j.val:ℤ)-lag)

theorem convolution_correspondence {n m : ℕ} (x : Fin n→ℝ) (template : ℤ→ℝ) (i : Fin m) :
    correlation x template (i.val:ℤ)=Convolution.window (Convolution.reflectedKernel template) x i := by
  unfold correlation Convolution.window Convolution.reflectedKernel Convolution.lag
  apply Finset.sum_congr rfl; intro j _
  rw [show -((i.val:ℤ)-(j.val:ℤ))=(j.val:ℤ)-(i.val:ℤ) by ring]
  ring

theorem linear_input {n : ℕ} (x y : Fin n→ℝ) (template : ℤ→ℝ) (lag : ℤ) :
    correlation (fun j => x j+y j) template lag=correlation x template lag+correlation y template lag := by
  simp only [correlation,add_mul,Finset.sum_add_distrib]

theorem linear_template {n : ℕ} (x : Fin n→ℝ) (a b : ℤ→ℝ) (lag : ℤ) :
    correlation x (fun j => a j+b j) lag=correlation x a lag+correlation x b lag := by
  simp only [correlation,mul_add,Finset.sum_add_distrib]

theorem shifted_template {n : ℕ} (x : Fin n→ℝ) (template : ℤ→ℝ) (lag shift : ℤ) :
    correlation x (fun j => template (j-shift)) lag=correlation x template (lag+shift) := by
  unfold correlation; apply Finset.sum_congr rfl; intro j _
  rw [show (j.val:ℤ)-lag-shift=(j.val:ℤ)-(lag+shift) by ring]

theorem matched_zero_lag {n : ℕ} (x : Fin n→ℝ) (template : ℤ→ℝ) (h : ∀ j : Fin n, template (j.val:ℤ)=x j) :
    correlation x template 0=∑ j, (x j)^2 := by
  unfold correlation; apply Finset.sum_congr rfl; intro j _
  rw [sub_zero,h j,pow_two]

theorem zero_lag_nonnegative {n : ℕ} (x : Fin n→ℝ) (template : ℤ→ℝ) (h : ∀ j : Fin n, template (j.val:ℤ)=x j) :
    0≤correlation x template 0 := by
  rw [matched_zero_lag x template h]; exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

theorem constant_background_effect {n : ℕ} (x : Fin n→ℝ) (template : ℤ→ℝ) (a : ℝ) (l : ℤ)
    (h : (∑ j : Fin n, template ((j.val:ℤ)-l))=0) :
    correlation (fun j => x j+a) template l=correlation x template l := by
  unfold correlation
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,h,mul_zero,add_zero]

end AxiomGeo.CorrelationWindow
