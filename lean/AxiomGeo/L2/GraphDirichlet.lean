import AxiomGeo.L2.ConservativeGraph

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.GraphDirichlet
open ConservativeGraph
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Connectivity in the undirected graph induced by the oriented edges. -/
inductive Connected (tail head : E → V) : V → V → Prop
  | refl (v : V) : Connected tail head v v
  | edge (e : E) : Connected tail head (tail e) (head e)
  | symm {u v : V} : Connected tail head u v → Connected tail head v u
  | trans {u v w : V} : Connected tail head u v → Connected tail head v w → Connected tail head u w

theorem constant_on_component (tail head : E → V) (x : V → ℝ)
    (he : ∀ e, x (head e)=x (tail e)) {u v : V} (h : Connected tail head u v) : x u=x v := by
  induction h with
  | refl _ => rfl
  | edge e => exact (he e).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem gradient_subtract (tail head : E → V) (u v : V → ℝ) :
    gradient tail head (fun i => u i-v i) = fun e => gradient tail head u e-gradient tail head v e :=
  LinearIdentifiability.forward_sub (incidence tail head) u v

theorem laplacian_subtract (tail head : E → V) (weight : E → ℝ) (u v : V → ℝ) :
    laplacian tail head weight (fun i => u i-v i) = fun i => laplacian tail head weight u i-laplacian tail head weight v i := by
  unfold laplacian
  rw [gradient_subtract]
  have he : (fun e => weight e*(gradient tail head u e-gradient tail head v e)) =
      (fun e => weight e*gradient tail head u e-weight e*gradient tail head v e) := by
    funext e; ring
  rw [he]
  unfold divergence
  exact LinearIdentifiability.forward_sub (FiniteOperators.transpose (incidence tail head)) _ _

/-- Discrete boundary-value uniqueness: every graph component must meet the
Dirichlet boundary, edge weights must be positive, and the prescribed
interior sources and boundary values must agree. No mesh-to-PDE limit is
claimed. -/
theorem dirichlet_unique (tail head : E → V) (weight : E → ℝ) (B : Set V) (u v : V → ℝ)
    (hw : ∀ e, 0 < weight e) (ha : ∀ i, ∃ b ∈ B, Connected tail head i b)
    (hb : ∀ i ∈ B, u i=v i)
    (hi : ∀ i, i ∉ B → laplacian tail head weight u i=laplacian tail head weight v i) : u=v := by
  classical
  let d : V → ℝ := fun i => u i-v i
  have hz : FiniteOperators.inner d (laplacian tail head weight d)=0 := by
    unfold FiniteOperators.inner
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i ∈ B
    · have hd : d i=0 := sub_eq_zero.mpr (hb i h)
      rw [hd,zero_mul]
    · have hL : laplacian tail head weight d i=0 := by
        change laplacian tail head weight (fun i => u i-v i) i=0
        rw [laplacian_subtract]
        exact sub_eq_zero.mpr (hi i h)
      rw [hL,mul_zero]
  have hEdge : ∀ e, d (head e)=d (tail e) := fun e => positive_weight_zero_energy tail head weight d hw hz e
  funext i
  obtain ⟨b,hbB,hc⟩ := ha i
  have he := constant_on_component tail head d hEdge hc
  change u i-v i=u b-v b at he
  rw [hb b hbB,sub_self] at he
  exact sub_eq_zero.mp he

theorem component_constant_of_zero_laplacian (tail head : E → V) (weight : E → ℝ) (u : V → ℝ)
    (hw : ∀ e, 0 < weight e) (h : laplacian tail head weight u=fun _ => 0)
    {a b : V} (hc : Connected tail head a b) : u a=u b := by
  have hz : FiniteOperators.inner u (laplacian tail head weight u)=0 := by
    rw [h]; simp [FiniteOperators.inner]
  exact constant_on_component tail head u (fun e => positive_weight_zero_energy tail head weight u hw hz e) hc

end AxiomGeo.GraphDirichlet
