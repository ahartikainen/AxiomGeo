import AxiomGeo.L2.OrthogonalFrames

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.AnisotropicFlux
open LinearIdentifiability
variable {I : Type} [Fintype I]

/-- Symmetric constitutive tensor from principal conductivities in an
orthogonal frame A. flux here is the positive gradient response; physical
outward diffusive flux has the opposite sign. -/
def response (A : I → I → ℝ) (k u : I → ℝ) : I → ℝ :=
  forward (FiniteOperators.transpose A) (fun j => k j*forward A u j)

theorem energy (A : I → I → ℝ) (k u : I → ℝ) :
    FiniteOperators.inner u (response A k u)=∑ j, k j*(forward A u j)^2 := by
  unfold response
  rw [← FiniteOperators.transpose_adjoint]
  unfold FiniteOperators.inner
  apply Finset.sum_congr rfl
  intro j _; ring

theorem energy_nonnegative (A : I → I → ℝ) (k u : I → ℝ) (hk : ∀ j, 0 ≤ k j) :
    0 ≤ FiniteOperators.inner u (response A k u) := by
  rw [energy]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hk j) (sq_nonneg _))

theorem reciprocal (A : I → I → ℝ) (k u v : I → ℝ) :
    FiniteOperators.inner u (response A k v)=FiniteOperators.inner v (response A k u) := by
  unfold response
  rw [← FiniteOperators.transpose_adjoint,← FiniteOperators.transpose_adjoint]
  unfold FiniteOperators.inner
  apply Finset.sum_congr rfl
  intro j _; ring

theorem zero_energy_zero_gradient (A : I → I → ℝ) (k u : I → ℝ)
    (hA : OrthogonalFrames.Orthogonal A) (hk : ∀ j, 0 < k j)
    (hz : FiniteOperators.inner u (response A k u)=0) : u=fun _ => 0 := by
  classical
  rw [energy] at hz
  have hu : forward A u=fun _ => 0 := by
    funext i
    have hb : k i*(forward A u i)^2 ≤ ∑ j, k j*(forward A u j)^2 :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hk j).le (sq_nonneg _)) (Finset.mem_univ i)
    rw [hz] at hb
    have hzero := le_antisymm hb (mul_nonneg (hk i).le (sq_nonneg (forward A u i)))
    have hs := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (hk i))
    rw [pow_two] at hs
    exact (mul_eq_zero.mp hs).elim id id
  have h := hA.1 u
  rw [hu,forward_zero] at h
  exact h.symm

theorem isotropic (A : I → I → ℝ) (u : I → ℝ) (k : ℝ) (hA : OrthogonalFrames.Orthogonal A) :
    response A (fun _ => k) u=fun i => k*u i := by
  have hscale : forward (FiniteOperators.transpose A) (fun j => k*forward A u j)=
      fun i => k*forward (FiniteOperators.transpose A) (forward A u) i := by
    funext i
    unfold forward
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  unfold response
  rw [hscale,hA.1 u]

end AxiomGeo.AnisotropicFlux
