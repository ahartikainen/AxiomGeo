import Mathlib

set_option autoImplicit false

namespace AxiomGeo.Inverse

universe u v
variable {Model : Type u} {Observation : Type v}

/-- Equality of noiseless predictions, not necessarily equality of physical models. -/
def Equivalent (forward : Model → Observation) (a b : Model) : Prop :=
  forward a = forward b

def Compatible (forward : Model → Observation) (y : Observation) : Set Model :=
  {m | forward m = y}

theorem equivalent_refl (forward : Model → Observation) (a : Model) :
    Equivalent forward a a := rfl

theorem equivalent_symm (forward : Model → Observation) {a b : Model}
    (h : Equivalent forward a b) : Equivalent forward b a := Eq.symm h

theorem equivalent_trans (forward : Model → Observation) {a b c : Model}
    (hab : Equivalent forward a b) (hbc : Equivalent forward b c) :
    Equivalent forward a c := Eq.trans hab hbc

theorem same_compatible (forward : Model → Observation) {a b : Model}
    (h : Equivalent forward a b) : b ∈ Compatible forward (forward a) := Eq.symm h

theorem not_injective_of_equivalent (forward : Model → Observation) {a b : Model}
    (hne : a ≠ b) (heq : Equivalent forward a b) : ¬ Function.Injective forward := by
  intro hinj
  exact hne (hinj heq)

theorem no_exact_recovery (forward : Model → Observation) (recover : Observation → Model)
    {a b : Model} (hne : a ≠ b) (heq : Equivalent forward a b) :
    ¬ Function.LeftInverse recover forward := by
  intro h
  apply hne
  calc
    a = recover (forward a) := (h a).symm
    _ = recover (forward b) := congrArg recover heq
    _ = b := h b

end AxiomGeo.Inverse
