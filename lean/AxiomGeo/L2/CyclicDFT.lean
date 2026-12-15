import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.CyclicDFT

variable {N : ℕ} [NeZero N]

/-- Unnormalized forward DFT on the cyclic index group. The inverse carries
1/N. The exact character convention and inversion theorem are supplied by
Mathlib; this is neither an FFT complexity nor a floating-point claim. -/
def forward (x : ZMod N → ℂ) : ZMod N → ℂ := ZMod.dft x

def inverse (x : ZMod N → ℂ) : ZMod N → ℂ := ZMod.dft.symm x

theorem inverse_forward (x : ZMod N → ℂ) : inverse (forward x) = x :=
  (ZMod.dft (N := N) (E := ℂ)).symm_apply_apply x

theorem forward_inverse (x : ZMod N → ℂ) : forward (inverse x) = x :=
  (ZMod.dft (N := N) (E := ℂ)).apply_symm_apply x

theorem dc_component (x : ZMod N → ℂ) : forward x 0 = ∑ j, x j :=
  ZMod.dft_apply_zero x

theorem forward_injective : Function.Injective (forward (N:=N)) := by
  intro x y h
  have he := congrArg (inverse (N:=N)) h
  rw [inverse_forward,inverse_forward] at he
  exact he

theorem forward_linearity (x y : ZMod N → ℂ) : forward (x+y) = forward x+forward y := by
  unfold forward
  exact map_add ZMod.dft x y

theorem double_forward (x : ZMod N → ℂ) : forward (forward x) = fun j => (N:ℂ)*x (-j) := by
  unfold forward
  simpa only [smul_eq_mul] using ZMod.dft_dft x

end AxiomGeo.CyclicDFT
