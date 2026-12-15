import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.OrthogonalFrames
open LinearIdentifiability
variable {I : Type} [Fintype I]

/-- A square real coordinate transformation with certified transpose inverse
in both directions. Covers reflections as well as proper rotations. -/
def Orthogonal (A : I → I → ℝ) : Prop :=
  (∀ x, forward (FiniteOperators.transpose A) (forward A x) = x) ∧
  (∀ x, forward A (forward (FiniteOperators.transpose A) x) = x)

def squaredDistance (x y : I → ℝ) : ℝ :=
  FiniteOperators.inner (fun i => x i-y i) (fun i => x i-y i)

def transform (A : I → I → ℝ) (offset x : I → ℝ) : I → ℝ :=
  fun i => forward A x i+offset i

def restore (A : I → I → ℝ) (offset y : I → ℝ) : I → ℝ :=
  forward (FiniteOperators.transpose A) (fun i => y i-offset i)

theorem inner_preserved (A : I → I → ℝ) (x y : I → ℝ) (h : Orthogonal A) :
    FiniteOperators.inner (forward A x) (forward A y) = FiniteOperators.inner x y := by
  rw [FiniteOperators.transpose_adjoint, h.1 y]

theorem inverse_roundtrip (A : I → I → ℝ) (b x : I → ℝ) (h : Orthogonal A) :
    restore A b (transform A b x) = x := by
  unfold restore transform
  have he : (fun i => forward A x i + b i - b i) = forward A x := by
    funext i; ring
  rw [he, h.1 x]

theorem forward_roundtrip (A : I → I → ℝ) (b y : I → ℝ) (h : Orthogonal A) :
    transform A b (restore A b y) = y := by
  unfold transform restore
  rw [h.2 (fun i => y i-b i)]
  funext i; ring

theorem transform_injective (A : I → I → ℝ) (b : I → ℝ) (h : Orthogonal A) :
    Function.Injective (transform A b) := by
  intro x y he
  have hr := congrArg (restore A b) he
  rw [inverse_roundtrip A b x h, inverse_roundtrip A b y h] at hr
  exact hr

theorem difference_transform (A : I → I → ℝ) (b x y : I → ℝ) :
    (fun i => transform A b x i-transform A b y i) = forward A (fun i => x i-y i) := by
  rw [forward_sub]
  funext i; unfold transform; ring

theorem distance_preserved (A : I → I → ℝ) (b x y : I → ℝ) (h : Orthogonal A) :
    squaredDistance (transform A b x) (transform A b y) = squaredDistance x y := by
  unfold squaredDistance
  rw [difference_transform, inner_preserved A _ _ h]

theorem squared_distance_zero (x y : I → ℝ) (h : squaredDistance x y = 0) : x = y := by
  have hd := FiniteOperators.inner_self_zero (fun i => x i-y i) h
  funext i
  exact sub_eq_zero.mp (congrFun hd i)

end AxiomGeo.OrthogonalFrames
