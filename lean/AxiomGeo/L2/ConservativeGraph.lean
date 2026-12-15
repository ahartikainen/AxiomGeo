import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.ConservativeGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Oriented graph, with head minus tail gradient. Parallel edges, self-loops
and disconnected components are allowed. The adjoint uses the actual incidence
matrix, not a separately assumed divergence operator. Our divergence is
head-positive (the adjoint, i.e. negative conventional outward divergence). -/
def incidence (tail head : E → V) (e : E) (v : V) : ℝ :=
  (if v = head e then 1 else 0)-(if v = tail e then 1 else 0)

def gradient (tail head : E → V) (u : V → ℝ) : E → ℝ :=
  LinearIdentifiability.forward (incidence tail head) u

def divergence (tail head : E → V) (f : E → ℝ) : V → ℝ :=
  LinearIdentifiability.forward (FiniteOperators.transpose (incidence tail head)) f

theorem gradient_edge (tail head : E → V) (u : V → ℝ) (e : E) :
    gradient tail head u e = u (head e)-u (tail e) := by
  unfold gradient LinearIdentifiability.forward incidence
  simp only [sub_mul, Finset.sum_sub_distrib]
  have hsingle (a : V) : (∑ v : V, (if v = a then (1 : ℝ) else 0)*u v) = u a := by
    calc
      (∑ v : V, (if v = a then (1 : ℝ) else 0)*u v) =
          (if a = a then (1 : ℝ) else 0)*u a := by
        apply Finset.sum_eq_single a
        · intro v _ hv
          simp [hv]
        · simp
      _ = u a := by simp
  rw [hsingle (head e), hsingle (tail e)]

theorem constant_gradient_zero (tail head : E → V) (c : ℝ) :
    gradient tail head (fun _ => c) = fun _ => 0 := by
  funext e
  rw [gradient_edge]
  exact sub_self _

theorem discrete_adjoint (tail head : E → V) (u : V → ℝ) (f : E → ℝ) :
    FiniteOperators.inner (gradient tail head u) f = FiniteOperators.inner u (divergence tail head f) :=
  FiniteOperators.transpose_adjoint (incidence tail head) u f

theorem total_divergence_zero (tail head : E → V) (f : E → ℝ) :
    (∑ v, divergence tail head f v) = 0 := by
  have h := discrete_adjoint tail head (fun _ => 1) f
  rw [constant_gradient_zero] at h
  simpa [FiniteOperators.inner] using h.symm

def laplacian (tail head : E → V) (weight : E → ℝ) (u : V → ℝ) : V → ℝ :=
  divergence tail head (fun e => weight e*gradient tail head u e)

theorem laplacian_conservative (tail head : E → V) (weight : E → ℝ) (u : V → ℝ) :
    (∑ v, laplacian tail head weight u v) = 0 := total_divergence_zero _ _ _

theorem laplacian_energy (tail head : E → V) (weight : E → ℝ) (u : V → ℝ) :
    FiniteOperators.inner u (laplacian tail head weight u) =
      ∑ e, weight e*(u (head e)-u (tail e))^2 := by
  unfold laplacian
  rw [← discrete_adjoint]
  unfold FiniteOperators.inner
  apply Finset.sum_congr rfl
  intro e _
  simp only [gradient_edge]
  ring

theorem laplacian_nonnegative (tail head : E → V) (weight : E → ℝ) (u : V → ℝ)
    (hw : ∀ e, 0 ≤ weight e) : 0 ≤ FiniteOperators.inner u (laplacian tail head weight u) := by
  rw [laplacian_energy]
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (sq_nonneg _))

theorem positive_weight_zero_energy (tail head : E → V) (weight : E → ℝ) (u : V → ℝ)
    (hw : ∀ e, 0 < weight e) (hz : FiniteOperators.inner u (laplacian tail head weight u) = 0)
    (e : E) : u (head e) = u (tail e) := by
  rw [laplacian_energy] at hz
  have he : weight e*(u (head e)-u (tail e))^2 ≤
      ∑ j, weight j*(u (head j)-u (tail j))^2 :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ e)
  rw [hz] at he
  have hh : weight e*(u (head e)-u (tail e))^2 = 0 :=
    le_antisymm he (mul_nonneg (hw e).le (sq_nonneg _))
  have hs := (mul_eq_zero.mp hh).resolve_left (ne_of_gt (hw e))
  rw [pow_two] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id)

end AxiomGeo.ConservativeGraph
