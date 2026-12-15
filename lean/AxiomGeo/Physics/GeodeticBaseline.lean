import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.GeodeticBaseline
variable {I : Type} [Fintype I]

/-- Cartesian displacement differences and prescribed line-of-sight
projection. All observations are in a common frame; orbit, atmosphere,
phase wrapping and ellipsoidal coordinates are outside this model. -/
def baseline (a b : I→ℝ) : I→ℝ := fun i => b i-a i

def los (direction displacement : I→ℝ) : ℝ := FiniteOperators.inner direction displacement

theorem common_translation (a b shift : I→ℝ) :
    baseline (fun i => a i+shift i) (fun i => b i+shift i)=baseline a b := by
  funext i; unfold baseline; ring

theorem reverse_baseline (a b : I→ℝ) : baseline b a=fun i => -baseline a b i := by
  funext i; unfold baseline; ring

theorem baseline_chain (a b c : I→ℝ) : baseline a c=fun i => baseline a b i+baseline b c i := by
  funext i; unfold baseline; ring

theorem los_linearity (direction x y : I→ℝ) : los direction (fun i => x i+y i)=los direction x+los direction y := by
  simp only [los,FiniteOperators.inner,mul_add,Finset.sum_add_distrib]

theorem null_displacement (direction x v : I→ℝ) (h : los direction v=0) :
    los direction (fun i => x i+v i)=los direction x := by rw [los_linearity,h,add_zero]

theorem affine_baseline {J : Type} [Fintype J] (A : J→I→ℝ) (offset : J→ℝ) (a b : I→ℝ) :
    baseline (LinearIdentifiability.shifted A offset a) (LinearIdentifiability.shifted A offset b)=
      LinearIdentifiability.forward A (baseline a b) := by
  change (fun j => LinearIdentifiability.forward A b j+offset j-(LinearIdentifiability.forward A a j+offset j))=
      LinearIdentifiability.forward A (fun i => b i-a i)
  rw [LinearIdentifiability.forward_sub]
  funext j; ring

end AxiomGeo.GeodeticBaseline
