import AxiomGeo.L2.Convolution

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.SignalStability

variable {I : Type} [Fintype I]

/-- Convex finite stencil. Normalization is explicit; a truncated convolution
near a boundary is not silently normalized. -/
def average (w x : I → ℝ) : ℝ := ∑ i, w i*x i

theorem constant_preserved (w : I → ℝ) (c : ℝ) (hw : (∑ i, w i) = 1) :
    average w (fun _ => c) = c := by
  unfold average
  rw [← Finset.sum_mul,hw,one_mul]

theorem monotone (w x y : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, x i ≤ y i) :
    average w x ≤ average w y := by
  unfold average
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

theorem average_difference (w x y : I → ℝ) :
    average w x-average w y = average w (fun i => x i-y i) := by
  simp only [average,mul_sub,Finset.sum_sub_distrib]

theorem maxnorm_stability (w x y : I → ℝ) (e : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1) (he : ∀ i, |x i-y i| ≤ e) :
    |average w x-average w y| ≤ e := by
  rw [average_difference]
  apply abs_le.mpr
  have hl := monotone w (fun _ => -e) (fun i => x i-y i) hw (fun i => (abs_le.mp (he i)).1)
  have hu := monotone w (fun i => x i-y i) (fun _ => e) hw (fun i => (abs_le.mp (he i)).2)
  rw [constant_preserved w (-e) hn] at hl
  rw [constant_preserved w e hn] at hu
  exact ⟨hl,hu⟩

def interpolate (fraction a b : ℝ) : ℝ := (1-fraction)*a+fraction*b

theorem affine_interpolation (s a b g offset : ℝ) :
    interpolate s (g*a+offset) (g*b+offset) = g*interpolate s a b+offset := by
  unfold interpolate
  ring

theorem interpolation_in_range (s a b : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hab : a ≤ b) :
    a ≤ interpolate s a b ∧ interpolate s a b ≤ b := by
  unfold interpolate
  have h1 := mul_nonneg hs (sub_nonneg.mpr hab)
  have h2 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hab)
  constructor <;> nlinarith only [h1,h2]

/-- Weighted background subtraction is an exact projection that removes
constant offsets. It is not a guarantee of geological signal preservation. -/
def demean (w x : I → ℝ) : I → ℝ := fun i => x i-average w x

theorem demean_zero_average (w x : I → ℝ) (hw : (∑ i, w i) = 1) : average w (demean w x) = 0 := by
  have h := (average_difference w x (fun _ => average w x)).symm
  change average w (demean w x) = average w x-average w (fun _ => average w x) at h
  rw [constant_preserved w (average w x) hw,sub_self] at h
  exact h

theorem demean_idempotent (w x : I → ℝ) (hw : (∑ i, w i) = 1) : demean w (demean w x) = demean w x := by
  funext i
  change demean w x i-average w (demean w x) = demean w x i
  rw [demean_zero_average w x hw,sub_zero]

end AxiomGeo.SignalStability
