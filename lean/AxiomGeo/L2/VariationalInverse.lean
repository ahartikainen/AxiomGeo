import AxiomGeo.L2.FiniteQuadratic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.VariationalInverse
open FiniteQuadratic
variable {I J : Type} [Fintype I] [Fintype J]

/-- Variational inequality over a specified feasible set. This covers
coupled linear constraints, not only coordinate-wise box constraints.
The theorem does not assume existence of a feasible minimizer. -/
def StationaryOn (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x : J → ℝ)
    (feasible : Set (J → ℝ)) : Prop :=
  x ∈ feasible ∧ ∀ u ∈ feasible, 0 ≤ cross A w y lam prior x (fun j => u j-x j)

theorem feasible_gap (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x u : J → ℝ)
    (S : Set (J → ℝ)) (hs : StationaryOn A w y lam prior x S) (hu : u ∈ S) :
    curvature A w lam (fun j => u j-x j) ≤ loss A w y lam prior u-loss A w y lam prior x := by
  let d : J → ℝ := fun j => u j-x j
  have he := loss_expansion A w y lam prior x d
  have hfun : (fun j => x j+d j) = u := by funext j; dsimp [d]; ring
  rw [hfun] at he
  have hc : 0 ≤ cross A w y lam prior x d := hs.2 u hu
  change curvature A w lam d ≤ _
  linarith only [he,hc]

theorem stationary_global_minimum (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x u : J → ℝ)
    (S : Set (J → ℝ)) (hs : StationaryOn A w y lam prior x S) (hu : u ∈ S)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 ≤ lam) : loss A w y lam prior x ≤ loss A w y lam prior u := by
  have hg := feasible_gap A w y lam prior x u S hs hu
  have hc := curvature_nonnegative A w lam (fun j => u j-x j) hw hl
  linarith only [hg,hc]

theorem ridge_gap_bound (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x u : J → ℝ)
    (S : Set (J → ℝ)) (hs : StationaryOn A w y lam prior x S) (hu : u ∈ S)
    (hw : ∀ i, 0 ≤ w i) :
    lam*(∑ j, (u j-x j)^2) ≤ loss A w y lam prior u-loss A w y lam prior x :=
  (ridge_curvature_bound A w lam (fun j => u j-x j) hw).trans (feasible_gap A w y lam prior x u S hs hu)

theorem ridge_stationary_unique (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x u : J → ℝ)
    (S : Set (J → ℝ)) (hs : StationaryOn A w y lam prior x S) (hu : u ∈ S)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < lam)
    (he : loss A w y lam prior u = loss A w y lam prior x) : u=x := by
  have hb := ridge_gap_bound A w y lam prior x u S hs hu hw
  rw [he, sub_self] at hb
  have hn : (∑ j, (u j-x j)^2) ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hb) (mul_pos hl h)
  have hz : (∑ j, (u j-x j)^2) = 0 := le_antisymm hn (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hi : FiniteOperators.inner (fun j => u j-x j) (fun j => u j-x j) = 0 := by
    simpa only [FiniteOperators.inner, pow_two] using hz
  have hd := FiniteOperators.inner_self_zero _ hi
  funext j
  exact sub_eq_zero.mp (congrFun hd j)

theorem forward_scale (A : I → J → ℝ) (t : ℝ) (d : J → ℝ) :
    LinearIdentifiability.forward A (fun j => t*d j) = fun i => t*LinearIdentifiability.forward A d i := by
  funext i
  unfold LinearIdentifiability.forward
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _; ring

theorem cross_scale (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x d : J → ℝ) (t : ℝ) :
    cross A w y lam prior x (fun j => t*d j) = t*cross A w y lam prior x d := by
  unfold cross
  rw [forward_scale, mul_add]
  have hr : (∑ i : I, w i*(LinearIdentifiability.forward A x i-y i)*(t*LinearIdentifiability.forward A d i)) =
      t*(∑ i : I, w i*(LinearIdentifiability.forward A x i-y i)*LinearIdentifiability.forward A d i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hp : (∑ j : J, (x j-prior j)*(t*d j)) = t*(∑ j : J, (x j-prior j)*d j) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hr,hp]; ring

theorem curvature_scale (A : I → J → ℝ) (w : I → ℝ) (lam : ℝ) (d : J → ℝ) (t : ℝ) :
    curvature A w lam (fun j => t*d j) = t^2*curvature A w lam d := by
  unfold curvature
  rw [forward_scale, mul_add]
  have hr : (∑ i : I, w i*(t*LinearIdentifiability.forward A d i)^2) =
      t^2*(∑ i : I, w i*(LinearIdentifiability.forward A d i)^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hp : (∑ j : J, (t*d j)^2) = t^2*(∑ j : J, (d j)^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hr,hp]; ring

theorem line_loss (A : I → J → ℝ) (w y : I → ℝ) (lam : ℝ) (prior x d : J → ℝ) (t : ℝ) :
    loss A w y lam prior (fun j => x j+t*d j) =
      loss A w y lam prior x + 2*t*cross A w y lam prior x d+t^2*curvature A w lam d := by
  rw [loss_expansion A w y lam prior x (fun j => t*d j), cross_scale, curvature_scale]
  ring

/-- Exact line minimizer when the directional curvature is positive. -/
def lineMinimum (crossTerm curvatureTerm : ℝ) : ℝ := -crossTerm/curvatureTerm

theorem line_gap (c k t : ℝ) (hk : k ≠ 0) :
    (2*t*c+k*t^2)-(2*lineMinimum c k*c+k*(lineMinimum c k)^2) = k*(t-lineMinimum c k)^2 := by
  have h : lineMinimum c k*k = -c := by
    unfold lineMinimum
    exact ((div_eq_iff hk).1 (rfl : -c/k = -c/k)).symm
  calc
    (2*t*c+k*t^2)-(2*lineMinimum c k*c+k*(lineMinimum c k)^2) =
        k*(t-lineMinimum c k)^2+2*(t-lineMinimum c k)*(c+lineMinimum c k*k) := by ring
    _ = _ := by rw [h]; ring

theorem line_minimizes (c k t : ℝ) (hk : 0 < k) :
    2*lineMinimum c k*c+k*(lineMinimum c k)^2 ≤ 2*t*c+k*t^2 := by
  have h := line_gap c k t (ne_of_gt hk)
  have hn := mul_nonneg hk.le (sq_nonneg (t-lineMinimum c k))
  linarith only [h,hn]

end AxiomGeo.VariationalInverse
