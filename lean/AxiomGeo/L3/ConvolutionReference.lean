import AxiomGeo.L2.Convolution

set_option autoImplicit false
open scoped BigOperators

namespace AxiomGeo.ConvolutionReference

/-- Executable exact-rational rectangular convolution. The same generic
finite sum defines the real mathematical observation operator. -/
def applyWindow {n m : ℕ} (k : ℤ → ℚ) (x : Fin n → ℚ) (i : Fin m) : ℚ :=
  Convolution.window k x i

theorem real_correspondence {n m : ℕ} (k : ℤ → ℚ) (x : Fin n → ℚ) (i : Fin m) :
    (applyWindow k x i : ℝ) = Convolution.window (fun l => (k l : ℝ)) (fun j => (x j : ℝ)) i := by
  unfold applyWindow Convolution.window
  change (Rat.castHom ℝ) (∑ j : Fin n, k (Convolution.lag i j)*x j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact map_mul (Rat.castHom ℝ) _ _

theorem rational_delta {n : ℕ} (x : Fin n → ℚ) :
    (applyWindow Convolution.deltaKernel x : Fin n → ℚ) = x :=
  Convolution.delta_identity x

/-- Empty input windows are well-defined even with a nonempty output window. -/
theorem empty_input {m : ℕ} (k : ℤ → ℚ) (x : Fin 0 → ℚ) (i : Fin m) :
    applyWindow k x i = 0 := by
  simp [applyWindow, Convolution.window]

def twoTap (l : ℤ) : ℚ := if l = 0 then 2 else if l = 1 then 3 else 0

def samples (i : Fin 2) : ℚ := if i.val = 0 then 1 else 4

theorem two_tap_first_fixture : applyWindow twoTap samples (0 : Fin 2) = 2 := by
  norm_num [applyWindow, Convolution.window, Convolution.lag, Fin.sum_univ_two, twoTap, samples]

theorem two_tap_second_fixture : applyWindow twoTap samples (1 : Fin 2) = 11 := by
  norm_num [applyWindow, Convolution.window, Convolution.lag, Fin.sum_univ_two, twoTap, samples]

end AxiomGeo.ConvolutionReference
