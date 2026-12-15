import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.PathAttenuation
variable {I : Type} [Fintype I]

/-- Effective narrow-beam attenuation in finitely many path cells. Column
mass is the length-weighted density; k is an assumed constant mass
attenuation coefficient. Not a general muon energy-loss or scattering law. -/
def columnMass (length density : I → ℝ) : ℝ := ∑ i, length i*density i

def transmission (k : ℝ) (length density : I → ℝ) : ℝ := Real.exp (-k*columnMass length density)

theorem column_nonnegative (l rho : I → ℝ) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ rho i) :
    0 ≤ columnMass l rho := Finset.sum_nonneg (fun i _ => mul_nonneg (hl i) (hr i))

theorem transmission_positive (k : ℝ) (l rho : I → ℝ) : 0 < transmission k l rho := Real.exp_pos _

theorem transmission_passive (k : ℝ) (l rho : I → ℝ) (hk : 0 ≤ k)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ rho i) : transmission k l rho ≤ 1 := by
  unfold transmission
  have h : -k*columnMass l rho ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (column_nonnegative l rho hl hr)
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr h

theorem column_additive (l rho r : I → ℝ) : columnMass l (fun i => rho i+r i)=columnMass l rho+columnMass l r := by
  simp only [columnMass,mul_add,Finset.sum_add_distrib]

theorem additive_attenuation (k : ℝ) (l rho r : I → ℝ) :
    transmission k l (fun i => rho i+r i)=transmission k l rho*transmission k l r := by
  unfold transmission
  rw [column_additive, mul_add, Real.exp_add]

theorem density_monotone (k : ℝ) (l rho r : I → ℝ) (hk : 0 ≤ k) (hl : ∀ i, 0 ≤ l i)
    (hr : ∀ i, rho i≤r i) : transmission k l r ≤ transmission k l rho := by
  have h : columnMass l rho ≤ columnMass l r := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (hl i))
  unfold transmission
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hk))

theorem mass_recovered (k : ℝ) (l rho : I → ℝ) (hk : k ≠ 0) :
    -Real.log (transmission k l rho)/k=columnMass l rho := by
  unfold transmission
  rw [Real.log_exp]
  apply (div_eq_iff hk).2
  ring

theorem equivalent_mass_iff (k : ℝ) (l rho r : I → ℝ) (hk : k ≠ 0) :
    transmission k l rho=transmission k l r ↔ columnMass l rho=columnMass l r := by
  constructor
  · intro h
    have he := congrArg (fun y : ℝ => -Real.log y/k) h
    change -Real.log (transmission k l rho)/k = -Real.log (transmission k l r)/k at he
    rw [mass_recovered k l rho hk,mass_recovered k l r hk] at he
    exact he
  · intro h; unfold transmission; rw [h]

end AxiomGeo.PathAttenuation
