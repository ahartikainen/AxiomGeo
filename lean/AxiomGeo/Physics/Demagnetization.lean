import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Demagnetization

/-- One principal axis of a uniformly magnetized ellipsoid, with linear
nonnegative susceptibility and nonnegative demagnetizing factor. H is the
external field, not magnetic flux density. -/
def magnetization (chi N H : ℝ) : ℝ := chi*H/(1+chi*N)

def internalField (N H M : ℝ) : ℝ := H-N*M

theorem denominator_positive (chi N : ℝ) (hc : 0 ≤ chi) (hn : 0 ≤ N) : 0 < 1+chi*N := by
  linarith only [mul_nonneg hc hn]

theorem constitutive_solution (chi N H : ℝ) (hc : 0 ≤ chi) (hn : 0 ≤ N) :
    magnetization chi N H = chi*internalField N H (magnetization chi N H) := by
  have h : magnetization chi N H*(1+chi*N)=chi*H := by
    unfold magnetization
    exact ((div_eq_iff (ne_of_gt (denominator_positive chi N hc hn))).1
      (rfl : chi*H/(1+chi*N)=chi*H/(1+chi*N))).symm
  unfold internalField
  nlinarith only [h]

theorem constitutive_unique (chi N H M : ℝ) (hc : 0 ≤ chi) (hn : 0 ≤ N)
    (hm : M=chi*internalField N H M) : M=magnetization chi N H := by
  unfold magnetization
  apply (eq_div_iff (ne_of_gt (denominator_positive chi N hc hn))).2
  unfold internalField at hm
  nlinarith only [hm]

theorem magnetization_nonnegative (chi N H : ℝ) (hc : 0 ≤ chi) (hn : 0 ≤ N) (hh : 0 ≤ H) :
    0 ≤ magnetization chi N H := div_nonneg (mul_nonneg hc hh) (denominator_positive chi N hc hn).le

theorem demagnetization_reduces (chi N H : ℝ) (hc : 0 ≤ chi) (hn : 0 ≤ N) (hh : 0 ≤ H) :
    magnetization chi N H ≤ chi*H := by
  unfold magnetization
  apply (div_le_iff₀ (denominator_positive chi N hc hn)).2
  have hp := mul_nonneg (mul_nonneg hc hh) (mul_nonneg hc hn)
  nlinarith only [hp]

theorem zero_factor (chi H : ℝ) : magnetization chi 0 H = chi*H := by
  simp [magnetization]

theorem susceptibility_recovered (chi N H M : ℝ) (hm : M=chi*internalField N H M)
    (hh : internalField N H M ≠ 0) : M/internalField N H M=chi := (div_eq_iff hh).2 hm

theorem remanence_ambiguity (chi H R delta : ℝ) : (chi+delta)*H+(R-delta*H)=chi*H+R := by ring

end AxiomGeo.Demagnetization
