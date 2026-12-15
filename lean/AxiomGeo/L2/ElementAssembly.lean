import AxiomGeo.L2.LinearElements
import AxiomGeo.L2.GraphDirichlet

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.ElementAssembly
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Assembly of integrated one-dimensional P1 stiffness forms on an
arbitrary finite graph of positive-length elements. Different local
coordinates and material coefficients are allowed for each edge. -/
def weight (a b k : E→ℝ) (e : E) : ℝ := k e/(b e-a e)

def form (tail head : E→V) (a b k : E→ℝ) (u v : V→ℝ) : ℝ :=
  ∑ e, LinearElements.stiffness (a e) (b e) (k e) (u (tail e)) (u (head e)) (v (tail e)) (v (head e))

theorem assembled_form (tail head : E→V) (a b k : E→ℝ) (u v : V→ℝ) (h : ∀ e, a e<b e) :
    form tail head a b k u v=FiniteOperators.inner (ConservativeGraph.gradient tail head u)
      (fun e => weight a b k e*ConservativeGraph.gradient tail head v e) := by
  unfold form FiniteOperators.inner
  apply Finset.sum_congr rfl; intro e _
  rw [LinearElements.stiffness_exact _ _ _ _ _ _ _ (ne_of_gt (sub_pos.mpr (h e))),
    ConservativeGraph.gradient_edge,ConservativeGraph.gradient_edge]
  unfold weight; ring

theorem weak_action (tail head : E→V) (a b k : E→ℝ) (u v : V→ℝ) (h : ∀ e, a e<b e) :
    form tail head a b k u v=FiniteOperators.inner u (ConservativeGraph.laplacian tail head (weight a b k) v) := by
  rw [assembled_form tail head a b k u v h]
  exact ConservativeGraph.discrete_adjoint tail head u (fun e => weight a b k e*ConservativeGraph.gradient tail head v e)

theorem symmetry (tail head : E→V) (a b k : E→ℝ) (u v : V→ℝ) (h : ∀ e, a e<b e) :
    form tail head a b k u v=form tail head a b k v u := by
  unfold form; apply Finset.sum_congr rfl; intro e _
  exact LinearElements.stiffness_symmetric _ _ _ _ _ _ _ (ne_of_gt (sub_pos.mpr (h e)))

theorem nonnegative (tail head : E→V) (a b k : E→ℝ) (u : V→ℝ) (h : ∀ e, a e<b e) (hk : ∀ e, 0≤k e) :
    0≤form tail head a b k u u := by
  unfold form; apply Finset.sum_nonneg; intro e _
  exact LinearElements.energy_nonnegative _ _ _ _ _ (h e) (hk e)

theorem zero_energy_edge_constant (tail head : E→V) (a b k : E→ℝ) (u : V→ℝ) (h : ∀ e, a e<b e)
    (hk : ∀ e, 0<k e) (hz : form tail head a b k u u=0) (e : E) : u (head e)=u (tail e) := by
  rw [weak_action tail head a b k u u h] at hz
  exact ConservativeGraph.positive_weight_zero_energy tail head (weight a b k) u
    (fun j => div_pos (hk j) (sub_pos.mpr (h j))) hz e

theorem boundary_solution_unique (tail head : E→V) (a b k : E→ℝ) (B : Set V) (u v : V→ℝ)
    (h : ∀ e, a e<b e) (hk : ∀ e, 0<k e)
    (ha : ∀ i, ∃ j∈B, GraphDirichlet.Connected tail head i j)
    (hb : ∀ i∈B, u i=v i)
    (hi : ∀ i, i∉B → ConservativeGraph.laplacian tail head (weight a b k) u i=
      ConservativeGraph.laplacian tail head (weight a b k) v i) : u=v :=
  GraphDirichlet.dirichlet_unique tail head (weight a b k) B u v
    (fun e => div_pos (hk e) (sub_pos.mpr (h e))) ha hb hi

end AxiomGeo.ElementAssembly
