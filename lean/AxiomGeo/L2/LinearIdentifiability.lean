import AxiomGeo.L2.Inverse
import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.LinearIdentifiability

variable {I J : Type} [Fintype J]

/-- Arbitrary finite linear observation model with an affine background.
Observation and model indices are independent, including missing channels. -/
def forward (a : I → J → ℝ) (x : J → ℝ) : I → ℝ := fun i => ∑ j, a i j*x j

def shifted (a : I → J → ℝ) (background : I → ℝ) (x : J → ℝ) : I → ℝ :=
  fun i => forward a x i + background i

theorem forward_add (a : I → J → ℝ) (x v : J → ℝ) :
    forward a (fun j => x j+v j) = fun i => forward a x i+forward a v i := by
  funext i
  simp only [forward, mul_add, Finset.sum_add_distrib]

theorem forward_sub (a : I → J → ℝ) (x v : J → ℝ) :
    forward a (fun j => x j-v j) = fun i => forward a x i-forward a v i := by
  funext i
  simp only [forward, mul_sub, Finset.sum_sub_distrib]

theorem forward_zero (a : I → J → ℝ) : forward a (fun _ => 0) = fun _ => 0 := by
  funext i
  simp [forward]

theorem equivalent_iff_kernel (a : I → J → ℝ) (x v : J → ℝ) :
    Inverse.Equivalent (forward a) x v ↔ forward a (fun j => x j-v j) = fun _ => 0 := by
  change (forward a x = forward a v) ↔ _
  rw [forward_sub]
  constructor
  · intro h
    rw [h]
    funext i
    simp
  · intro h
    funext i
    have he := congrFun h i
    exact sub_eq_zero.mp he

theorem background_equivalence (a : I → J → ℝ) (b : I → ℝ) (x v : J → ℝ) :
    Inverse.Equivalent (shifted a b) x v ↔ Inverse.Equivalent (forward a) x v := by
  change (shifted a b x = shifted a b v) ↔ (forward a x = forward a v)
  constructor
  · intro h
    funext i
    have he := congrFun h i
    change forward a x i + b i = forward a v i + b i at he
    linarith only [he]
  · intro h
    funext i
    change forward a x i + b i = forward a v i + b i
    rw [congrFun h i]

theorem null_direction_ambiguity (a : I → J → ℝ) (x v : J → ℝ)
    (hv : forward a v = fun _ => 0) :
    Inverse.Equivalent (forward a) (fun j => x j+v j) x := by
  change forward a (fun j => x j+v j) = forward a x
  rw [forward_add, hv]
  funext i
  simp

theorem nonzero_null_precludes_injectivity (a : I → J → ℝ) (v : J → ℝ)
    (hv : forward a v = fun _ => 0) (hn : v ≠ fun _ => 0) : ¬ Function.Injective (forward a) := by
  intro hi
  apply hn
  apply hi
  rw [hv, forward_zero]

theorem injective_of_trivial_kernel (a : I → J → ℝ)
    (hk : ∀ v, forward a v = (fun _ => 0) → v = fun _ => 0) : Function.Injective (forward a) := by
  intro x y he
  have hz := hk (fun j => x j-y j) ((equivalent_iff_kernel a x y).1 he)
  funext j
  exact sub_eq_zero.mp (congrFun hz j)

/-- A feature expressible as an exact linear combination of measurements is
identifiable, even if the full model is not. -/
theorem measured_feature_identifiable (a : I → J → ℝ) [Fintype I] (w : I → ℝ) :
    Inverse.Identifiable (forward a) (fun x => ∑ i, w i*forward a x i) := by
  apply Inverse.identifiable_of_recovery (forward a) _ (fun y => ∑ i, w i*y i)
  intro x
  rfl

end AxiomGeo.LinearIdentifiability
