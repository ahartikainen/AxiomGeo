import AxiomGeo.L2.LinearIdentifiability

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.FiniteOperators

variable {I J : Type} [Fintype I] [Fintype J]

def inner {T : Type} [Fintype T] (x y : T → ℝ) : ℝ := ∑ i, x i*y i

def transpose (A : I → J → ℝ) : J → I → ℝ := fun j i => A i j

theorem inner_comm {T : Type} [Fintype T] (x y : T → ℝ) : inner x y = inner y x := by
  unfold inner
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem inner_self_nonnegative {T : Type} [Fintype T] (x : T → ℝ) : 0 ≤ inner x x := by
  unfold inner
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem inner_self_zero {T : Type} [Fintype T] (x : T → ℝ) (h : inner x x = 0) :
    x = fun _ => 0 := by
  classical
  funext i
  have hle : x i*x i ≤ inner x x := by
    unfold inner
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  rw [h] at hle
  have hz : x i*x i = 0 := le_antisymm hle (mul_self_nonneg _)
  exact (mul_eq_zero.mp hz).elim id id

theorem transpose_adjoint (A : I → J → ℝ) (x : J → ℝ) (y : I → ℝ) :
    inner (LinearIdentifiability.forward A x) y =
      inner x (LinearIdentifiability.forward (transpose A) y) := by
  unfold inner LinearIdentifiability.forward transpose
  calc
    (∑ i : I, (∑ j : J, A i j*x j)*y i) =
        ∑ i : I, ∑ j : J, (A i j*x j)*y i := by simp only [Finset.sum_mul]
    _ = ∑ j : J, ∑ i : I, (A i j*x j)*y i := Finset.sum_comm
    _ = ∑ j : J, x j*(∑ i : I, A i j*y i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

def normal (A : I → J → ℝ) (x : J → ℝ) : J → ℝ :=
  LinearIdentifiability.forward (transpose A) (LinearIdentifiability.forward A x)

theorem normal_energy (A : I → J → ℝ) (x : J → ℝ) :
    inner x (normal A x) = inner (LinearIdentifiability.forward A x) (LinearIdentifiability.forward A x) :=
  (transpose_adjoint A x (LinearIdentifiability.forward A x)).symm

theorem normal_positive_semidefinite (A : I → J → ℝ) (x : J → ℝ) :
    0 ≤ inner x (normal A x) := by
  rw [normal_energy]
  exact inner_self_nonnegative _

theorem normal_null_implies_forward_null (A : I → J → ℝ) (x : J → ℝ)
    (h : normal A x = fun _ => 0) : LinearIdentifiability.forward A x = fun _ => 0 := by
  apply inner_self_zero
  rw [← normal_energy, h]
  simp [inner]

theorem forward_null_implies_normal_null (A : I → J → ℝ) (x : J → ℝ)
    (h : LinearIdentifiability.forward A x = fun _ => 0) : normal A x = fun _ => 0 := by
  unfold normal
  rw [h]
  exact LinearIdentifiability.forward_zero _

end AxiomGeo.FiniteOperators
