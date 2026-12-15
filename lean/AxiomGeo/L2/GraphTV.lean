import AxiomGeo.L2.ConservativeGraph

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.GraphTV
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Weighted anisotropic graph total variation. A mesh may be encoded by
its incidence graph; this is not isotropic continuum TV or a convergence
result for mesh refinement. -/
def variation (tail head : E→V) (w : E→ℝ) (u : V→ℝ) : ℝ :=
  ∑ e, w e * |u (head e)-u (tail e)|

theorem nonnegative (tail head : E→V) (w : E→ℝ) (u : V→ℝ) (hw : ∀ e, 0≤w e) :
    0≤variation tail head w u := Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (abs_nonneg _))

theorem constant_zero (tail head : E→V) (w : E→ℝ) (a : ℝ) :
    variation tail head w (fun _ => a)=0 := by simp [variation]

theorem translation_invariant (tail head : E→V) (w : E→ℝ) (u : V→ℝ) (a : ℝ) :
    variation tail head w (fun v => u v+a)=variation tail head w u := by
  unfold variation; apply Finset.sum_congr rfl; intro e _
  rw [show u (head e)+a-(u (tail e)+a)=u (head e)-u (tail e) by ring]

theorem orientation_invariant (tail head : E→V) (w : E→ℝ) (u : V→ℝ) :
    variation head tail w u=variation tail head w u := by
  unfold variation; apply Finset.sum_congr rfl; intro e _
  rw [abs_sub_comm]

theorem homogeneous (tail head : E→V) (w : E→ℝ) (u : V→ℝ) (a : ℝ) :
    variation tail head w (fun v => a*u v)=|a|*variation tail head w u := by
  unfold variation; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
  rw [← mul_sub,abs_mul]; ring

theorem triangle (tail head : E→V) (w : E→ℝ) (u v : V→ℝ) (hw : ∀ e, 0≤w e) :
    variation tail head w (fun i => u i+v i)≤variation tail head w u+variation tail head w v := by
  unfold variation; rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro e _
  rw [show u (head e)+v (head e)-(u (tail e)+v (tail e))=(u (head e)-u (tail e))+(v (head e)-v (tail e)) by ring,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw e)

theorem convex (tail head : E→V) (w : E→ℝ) (u v : V→ℝ) (a : ℝ)
    (hw : ∀ e, 0≤w e) (ha : 0≤a) (hb : a≤1) :
    variation tail head w (fun i => a*u i+(1-a)*v i)≤a*variation tail head w u+(1-a)*variation tail head w v := by
  have h := triangle tail head w (fun i => a*u i) (fun i => (1-a)*v i) hw
  rw [homogeneous,homogeneous,abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr hb)] at h
  exact h

theorem zero_iff_edge_constant (tail head : E→V) (w : E→ℝ) (u : V→ℝ) (hw : ∀ e, 0<w e) :
    variation tail head w u=0 ↔ ∀ e, u (head e)=u (tail e) := by
  classical
  constructor
  · intro h e
    have hl : w e*|u (head e)-u (tail e)|≤variation tail head w u := by
      unfold variation
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (abs_nonneg _)) (Finset.mem_univ e)
    rw [h] at hl
    have hz := le_antisymm hl (mul_nonneg (hw e).le (abs_nonneg _))
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (hw e))))
  · intro h; simp [variation,h]

end AxiomGeo.GraphTV
