import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.RationalDimensions

/-- Rational exponent vectors. Base dimensions may be any fixed index type.
This tracks the algebra of dimensions, not existence of real-valued powers
of negative quantities. -/
abbrev Dim (I : Type) := I → ℚ

def power {I : Type} (q : ℚ) (d : Dim I) : Dim I := fun i => q * d i

def derivativeDim {I : Type} (output input : Dim I) : Dim I := fun i => output i - input i

def integralDim {I : Type} (output input : Dim I) : Dim I := fun i => output i + input i

variable {I : Type}

theorem power_one (d : Dim I) : power 1 d = d := by
  funext i; simp [power]

theorem power_zero (d : Dim I) : power 0 d = fun _ => 0 := by
  funext i; simp [power]

theorem power_comp (p q : ℚ) (d : Dim I) : power p (power q d) = power (p*q) d := by
  funext i; unfold power; ring

theorem power_add_exponents (p q : ℚ) (d : Dim I) :
    power (p+q) d = fun i => power p d i + power q d i := by
  funext i; unfold power; ring

theorem product_power (p : ℚ) (d e : Dim I) :
    power p (fun i => d i + e i) = fun i => power p d i + power p e i := by
  funext i; unfold power; ring

theorem square_root_dimension (d : Dim I) : power 2 (power (1/2) d) = d := by
  funext i; unfold power; ring

theorem derivative_chain (d e f : Dim I) :
    (fun i => derivativeDim d e i + derivativeDim e f i) = derivativeDim d f := by
  funext i; unfold derivativeDim; ring

theorem integral_derivative (d e : Dim I) : integralDim (derivativeDim d e) e = d := by
  funext i; unfold integralDim derivativeDim; ring

theorem product_rule_dimensions (d e input : Dim I) :
    derivativeDim (fun i => d i+e i) input = fun i => d i+derivativeDim e input i := by
  funext i; unfold derivativeDim; ring

end AxiomGeo.RationalDimensions
