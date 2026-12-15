import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.FiniteQuadratic

variable {I J : Type} [Fintype I] [Fintype J]

/-- Finite weighted least squares plus isotropic centred ridge. Zero observation
weights mask channels. This is a real objective, not a floating-point solver. -/
def loss (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x : J → ℝ) : ℝ :=
  (∑ i, w i*(LinearIdentifiability.forward A x i-y i)^2) + lam*(∑ j, (x j-prior j)^2)

def curvature (A : I → J → ℝ) (w : I → ℝ) (lam : ℝ) (d : J → ℝ) : ℝ :=
  (∑ i, w i*(LinearIdentifiability.forward A d i)^2) + lam*(∑ j, (d j)^2)

def cross (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x d : J → ℝ) : ℝ :=
  (∑ i, w i*(LinearIdentifiability.forward A x i-y i)*LinearIdentifiability.forward A d i) +
    lam*(∑ j, (x j-prior j)*d j)

theorem loss_expansion (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x d : J → ℝ) :
    loss A w y lam prior (fun j => x j+d j) =
      loss A w y lam prior x + 2*cross A w y lam prior x d + curvature A w lam d := by
  unfold loss cross curvature
  rw [LinearIdentifiability.forward_add]
  have hrow : (∑ i : I, w i*(LinearIdentifiability.forward A x i+LinearIdentifiability.forward A d i-y i)^2) =
      (∑ i : I, w i*(LinearIdentifiability.forward A x i-y i)^2) +
      2*(∑ i : I, w i*(LinearIdentifiability.forward A x i-y i)*LinearIdentifiability.forward A d i) +
      (∑ i : I, w i*(LinearIdentifiability.forward A d i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hprior : (∑ j : J, (x j+d j-prior j)^2) =
      (∑ j : J, (x j-prior j)^2) + 2*(∑ j : J, (x j-prior j)*d j) + (∑ j : J, (d j)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hrow, hprior]
  ring

theorem curvature_nonnegative (A : I → J → ℝ) (w : I → ℝ) (lam : ℝ) (d : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 ≤ lam) : 0 ≤ curvature A w lam d := by
  unfold curvature
  exact add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)))
    (mul_nonneg hl (Finset.sum_nonneg (fun j _ => sq_nonneg (d j))))

theorem ridge_curvature_bound (A : I → J → ℝ) (w : I → ℝ) (lam : ℝ) (d : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) : lam*(∑ j, (d j)^2) ≤ curvature A w lam d := by
  unfold curvature
  have hn : 0 ≤ (∑ i : I, w i*(LinearIdentifiability.forward A d i)^2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  exact le_add_of_nonneg_left hn

theorem cross_normal_form (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x d : J → ℝ) :
    cross A w y lam prior x d = FiniteOperators.inner d
      (fun j => LinearIdentifiability.forward (FiniteOperators.transpose A)
        (fun i => w i*(LinearIdentifiability.forward A x i-y i)) j + lam*(x j-prior j)) := by
  let r : I → ℝ := fun i => w i*(LinearIdentifiability.forward A x i-y i)
  have h : (∑ i : I, r i*LinearIdentifiability.forward A d i) =
      FiniteOperators.inner d (LinearIdentifiability.forward (FiniteOperators.transpose A) r) := by
    rw [← FiniteOperators.transpose_adjoint]
    exact FiniteOperators.inner_comm _ _
  change (∑ i : I, r i*LinearIdentifiability.forward A d i) + _ = _
  rw [h]
  unfold FiniteOperators.inner
  simp only [mul_add, Finset.sum_add_distrib]
  have hprior : lam*(∑ j : J, (x j-prior j)*d j) =
      ∑ j : J, d j*(lam*(x j-prior j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hprior]

/-- A solution of the weighted normal equations is a global minimizer. -/
theorem normal_minimizes (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x u : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 ≤ lam)
    (hn : ∀ d, cross A w y lam prior x d = 0) :
    loss A w y lam prior x ≤ loss A w y lam prior u := by
  let d : J → ℝ := fun j => u j-x j
  have hu : (fun j => x j+d j) = u := by funext j; dsimp [d]; ring
  have he := loss_expansion A w y lam prior x d
  rw [hu, hn d] at he
  have hc := curvature_nonnegative A w lam d hw hl
  linarith

theorem positive_ridge_unique (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x u : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < lam)
    (hn : ∀ d, cross A w y lam prior x d = 0)
    (heq : loss A w y lam prior u = loss A w y lam prior x) : u = x := by
  let d : J → ℝ := fun j => u j-x j
  have hu : (fun j => x j+d j) = u := by funext j; dsimp [d]; ring
  have he := loss_expansion A w y lam prior x d
  rw [hu, hn d, heq] at he
  have hz : curvature A w lam d = 0 := by linarith
  have hb := ridge_curvature_bound A w lam d hw
  rw [hz] at hb
  have hs : 0 ≤ (∑ j : J, (d j)^2) := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hs0 : (∑ j : J, (d j)^2) = 0 := by
    have hnp : (∑ j : J, (d j)^2) ≤ 0 := by
      by_contra hneg
      have hp := mul_pos hl (lt_of_not_ge hneg)
      linarith only [hp, hb]
    exact le_antisymm hnp hs
  have hi : FiniteOperators.inner d d = 0 := by
    simpa only [FiniteOperators.inner, pow_two] using hs0
  have hd := FiniteOperators.inner_self_zero d hi
  funext j
  have hj : u j-x j = 0 := congrFun hd j
  linarith

end AxiomGeo.FiniteQuadratic
