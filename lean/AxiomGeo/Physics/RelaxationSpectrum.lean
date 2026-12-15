import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.RelaxationSpectrum
variable {I : Type} [Fintype I]

/-- Finite mixture of independent exponential relaxation channels. The
rates are known in the two-component amplitude inverse below. Unknown
rates, coil kernels and distributions of relaxation times are separate. -/
def spectrum (a r : I→ℝ) (t : ℝ) : ℝ := ∑ i, a i*Real.exp (-(r i*t))

theorem at_zero (a r : I→ℝ) : spectrum a r 0=∑ i, a i := by simp [spectrum]

theorem nonnegative (a r : I→ℝ) (t : ℝ) (ha : ∀ i, 0≤a i) : 0≤spectrum a r t :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (Real.exp_pos _).le)

theorem monotone_decay (a r : I→ℝ) (s t : ℝ) (ha : ∀ i, 0≤a i) (hr : ∀ i, 0≤r i) (hst : s≤t) :
    spectrum a r t≤spectrum a r s := by
  unfold spectrum; apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (ha i)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hst (hr i)
  linarith only [h]

theorem equal_rate (a : I→ℝ) (r t : ℝ) : spectrum a (fun _ => r) t=(∑ i, a i)*Real.exp (-(r*t)) := by
  unfold spectrum; rw [Finset.sum_mul]

def two (a b r s t : ℝ) : ℝ := a*Real.exp (-(r*t))+b*Real.exp (-(s*t))

theorem two_zero (a b r s : ℝ) : two a b r s 0=a+b := by simp [two]

theorem two_distinct_rates (r s t : ℝ) (h : r<s) (ht : 0<t) : Real.exp (-(s*t))<Real.exp (-(r*t)) := by
  apply Real.exp_lt_exp.mpr
  have h1 := mul_lt_mul_of_pos_right h ht
  linarith only [h1]

theorem two_amplitude_identifiable (a b c d r s t : ℝ) (h : r<s) (ht : 0<t)
    (h0 : two a b r s 0=two c d r s 0) (h1 : two a b r s t=two c d r s t) : a=c ∧ b=d := by
  rw [two_zero,two_zero] at h0
  unfold two at h1
  have hh : (a-c)*(Real.exp (-(r*t))-Real.exp (-(s*t)))=0 := by
    have he := congrArg (fun z : ℝ => z*Real.exp (-(s*t))) h0
    nlinarith only [he,h1]
  have hp := sub_pos.mpr (two_distinct_rates r s t h ht)
  have hz := (mul_eq_zero.mp hh).resolve_right (ne_of_gt hp)
  exact ⟨sub_eq_zero.mp hz,by linarith only [hz,h0]⟩

theorem equal_rate_ambiguity (a b delta r t : ℝ) : two (a+delta) (b-delta) r r t=two a b r r t := by unfold two; ring

end AxiomGeo.RelaxationSpectrum
