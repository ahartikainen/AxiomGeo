import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.DirectionalCalculus
variable {I J : Type} [Fintype I] [Fintype J]

/-- Directional scalar parameter paths. The actual derivative of every
channel is supplied as HasDerivAt, then the measurement objective and
composition derivatives are proved. This is the mathematical interface
needed for a future AxiomAD JVP/VJP, not a proof about its implementation. -/
theorem weighted_residual_derivative (f : ℝ → ℝ) (w y t d : ℝ) (h : HasDerivAt f d t) :
    HasDerivAt (fun s => w*(f s-y)^2) (2*w*(f t-y)*d) t := by
  have h1 := (h.sub_const y).pow 2
  have h2 := h1.const_mul w
  convert h2 using 1 <;> first | rfl | (norm_num <;> ring)

theorem finite_sum_derivative {T : Type} (S : Finset T) (f : T → ℝ → ℝ) (d : T → ℝ) (t : ℝ)
    (h : ∀ i∈S, HasDerivAt (f i) (d i) t) :
    HasDerivAt (fun s => ∑ i∈S, f i s) (∑ i∈S, d i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasDerivAt_const t (0:ℝ)
  | @insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have he : (fun s => ∑ i∈insert a S, f i s) = (f a)+(fun s => ∑ i∈S, f i s) := by
      funext s; simp [Finset.sum_insert,ha,Pi.add_apply]
    rw [he,Finset.sum_insert ha]
    exact h1.add h2

def objective (f : I → ℝ → ℝ) (w y : I → ℝ) (t : ℝ) : ℝ := ∑ i, w i*(f i t-y i)^2

theorem objective_derivative (f : I → ℝ → ℝ) (w y d : I → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (f i) (d i) t) :
    HasDerivAt (objective f w y) (∑ i, 2*w i*(f i t-y i)*d i) t := by
  exact finite_sum_derivative Finset.univ (fun i s => w i*(f i s-y i)^2)
    (fun i => 2*w i*(f i t-y i)*d i) t (fun i _ => weighted_residual_derivative (f i) (w i) (y i) t (d i) (h i))

theorem linear_channel_derivative (A : I → J → ℝ) (f : J → ℝ → ℝ) (d : J → ℝ) (t : ℝ) (i : I)
    (h : ∀ j, HasDerivAt (f j) (d j) t) :
    HasDerivAt (fun s => LinearIdentifiability.forward A (fun j => f j s) i)
      (LinearIdentifiability.forward A d i) t := by
  exact finite_sum_derivative Finset.univ (fun j s => A i j*f j s) (fun j => A i j*d j) t
    (fun j _ => (h j).const_mul (A i j))

theorem scalar_composition (f g : ℝ → ℝ) (t d e : ℝ) (hf : HasDerivAt f d t) (hg : HasDerivAt g e (f t)) :
    HasDerivAt (fun s => g (f s)) (e*d) t := by
  change HasDerivAt (g ∘ f) (e*d) t
  exact hg.comp t hf

/-- The derivative of the transformed weighted least-squares objective can
be evaluated as a dot product with the transposed forward matrix. -/
theorem adjoint_objective_derivative (A : I → J → ℝ) (f : J → ℝ → ℝ) (w y : I → ℝ) (d : J → ℝ) (t : ℝ)
    (h : ∀ j, HasDerivAt (f j) (d j) t) :
    HasDerivAt (objective (fun i s => LinearIdentifiability.forward A (fun j => f j s) i) w y)
      (FiniteOperators.inner d (LinearIdentifiability.forward (FiniteOperators.transpose A)
        (fun i => 2*w i*(LinearIdentifiability.forward A (fun j => f j t) i-y i)))) t := by
  let r : I → ℝ := fun i => 2*w i*(LinearIdentifiability.forward A (fun j => f j t) i-y i)
  have h1 := objective_derivative (fun i s => LinearIdentifiability.forward A (fun j => f j s) i) w y
    (LinearIdentifiability.forward A d) t (fun i => linear_channel_derivative A f d t i h)
  change HasDerivAt _ (FiniteOperators.inner d (LinearIdentifiability.forward (FiniteOperators.transpose A) r)) t
  rw [← FiniteOperators.transpose_adjoint]
  have hcoef : FiniteOperators.inner (LinearIdentifiability.forward A d) r =
      ∑ i, 2*w i*(LinearIdentifiability.forward A (fun j => f j t) i-y i)*LinearIdentifiability.forward A d i := by
    change (∑ i, LinearIdentifiability.forward A d i*(2*w i*(LinearIdentifiability.forward A (fun j => f j t) i-y i))) = _
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hcoef]
  exact h1

end AxiomGeo.DirectionalCalculus
