import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.SpectralInverse
variable {I : Type} [Fintype I]

/-- Diagonal real spectral model (e.g. known singular-vector coordinates).
The inverse filter is the scalar Tikhonov optimum. For complex Fourier
coordinates one must additionally check the complex adjoint and boundary
convention; this contract does not prove a specific FFT implementation. -/
def filter (h lam : ℝ) : ℝ := h/(h^2+lam)
def recover (h y lam : ℝ) : ℝ := filter h lam*y
def loss (h y lam x : ℝ) : ℝ := (h*x-y)^2+lam*x^2

theorem denominator_positive (h lam : ℝ) (hl : 0<lam) : 0<h^2+lam := by linarith only [sq_nonneg h,hl]

theorem normal_equation (h y lam : ℝ) (hn : h^2+lam≠0) :
    (h^2+lam)*recover h y lam=h*y := by
  unfold recover filter
  calc
    (h^2+lam)*(h/(h^2+lam)*y)=(h/(h^2+lam)*(h^2+lam))*y := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn]

theorem loss_gap (h y lam x : ℝ) (hn : h^2+lam≠0) :
    loss h y lam x-loss h y lam (recover h y lam)=(h^2+lam)*(x-recover h y lam)^2 := by
  have he := normal_equation h y lam hn
  unfold loss
  calc
    (h*x-y)^2+lam*x^2-((h*recover h y lam-y)^2+lam*(recover h y lam)^2)=
      (h^2+lam)*(x-recover h y lam)^2+2*(x-recover h y lam)*((h^2+lam)*recover h y lam-h*y) := by ring
    _ = _ := by rw [he]; ring

theorem unique_minimum (h y lam x : ℝ) (hl : 0<lam) :
    loss h y lam (recover h y lam)≤loss h y lam x ∧
    (loss h y lam (recover h y lam)=loss h y lam x ↔ x=recover h y lam) := by
  have hp := denominator_positive h lam hl
  have hg := loss_gap h y lam x (ne_of_gt hp)
  have he : 0≤(h^2+lam)*(x-recover h y lam)^2 := mul_nonneg hp.le (sq_nonneg _)
  refine ⟨by linarith only [hg,he],?_⟩
  constructor
  · intro hh
    rw [← hh,sub_self] at hg
    have hs := (mul_eq_zero.mp hg.symm).resolve_left (ne_of_gt hp)
    rw [pow_two] at hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id)
  · intro hh; rw [hh]

theorem null_mode_recovered_zero (y lam : ℝ) : recover 0 y lam=0 := by simp [recover,filter]

theorem exact_inverse_unregularized (h y : ℝ) (hh : h≠0) : recover h (h*y) 0=y := by
  unfold recover filter
  field_simp [hh] <;> ring

theorem filter_gain_bound (h lam : ℝ) (hl : 0<lam) :
    4*lam*(filter h lam)^2≤1 := by
  have hn := ne_of_gt (denominator_positive h lam hl)
  unfold filter
  rw [div_pow]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos (denominator_positive h lam hl) 2)).2
  rw [one_mul]
  nlinarith only [sq_nonneg (h^2-lam)]

theorem resolution_between_zero_one (h lam : ℝ) (hl : 0<lam) :
    0≤h*filter h lam ∧ h*filter h lam<1 := by
  unfold filter
  rw [← mul_div_assoc,← pow_two]
  have hp := denominator_positive h lam hl
  refine ⟨div_nonneg (sq_nonneg h) hp.le,?_⟩
  apply (div_lt_iff₀ hp).2
  linarith only [hl]

theorem diagonal_global_minimum (h y : I → ℝ) (lam : ℝ) (x : I → ℝ) (hl : 0<lam) :
    (∑ i, loss (h i) (y i) lam (recover (h i) (y i) lam))≤∑ i, loss (h i) (y i) lam (x i) := by
  exact Finset.sum_le_sum (fun i _ => (unique_minimum (h i) (y i) lam (x i) hl).1)

end AxiomGeo.SpectralInverse
