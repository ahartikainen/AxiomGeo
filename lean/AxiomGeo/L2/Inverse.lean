import AxiomGeo.Inverse.Identifiability

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Inverse

universe u v w
variable {Model : Type u} {Observation : Type v} {Target : Type w}

/-- A feature is identifiable when every observational equivalence class has
one feature value, even if the full model is ambiguous. -/
def Identifiable (forward : Model → Observation) (feature : Model → Target) : Prop :=
  ∀ a b, Equivalent forward a b → feature a = feature b

theorem identifiable_of_recovery (forward : Model → Observation) (feature : Model → Target)
    (recover : Observation → Target) (h : ∀ a, recover (forward a) = feature a) :
    Identifiable forward feature := by
  intro a b he
  calc
    feature a = recover (forward a) := (h a).symm
    _ = recover (forward b) := congrArg recover he
    _ = feature b := h b

theorem not_identifiable_of_witness (forward : Model → Observation) (feature : Model → Target)
    {a b : Model} (h : Equivalent forward a b) (hne : feature a ≠ feature b) :
    ¬ Identifiable forward feature := by
  intro hi
  exact hne (hi a b h)

theorem identifiable_identity_iff (forward : Model → Observation) :
    Identifiable forward (fun a => a) ↔ Function.Injective forward := by
  constructor
  · intro h a b he
    exact h a b he
  · intro h a b he
    exact h he

theorem compatible_eq_of_prediction_eq (forward : Model → Observation) {a b : Model}
    (h : Equivalent forward a b) :
    Compatible forward (forward a) = Compatible forward (forward b) := by
  change forward a = forward b at h
  rw [h]

theorem exact_recovery_unique (forward : Model → Observation) (recover : Observation → Model)
    (h : Function.LeftInverse recover forward) {a b : Model}
    (he : Equivalent forward a b) : a = b := h.injective he

theorem equivalent_joint_iff (f : Model → Observation) (g : Model → Target) (a b : Model) :
    Equivalent (fun m => (f m, g m)) a b ↔ Equivalent f a b ∧ Equivalent g a b := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hf, hg⟩
    change (f a, g a) = (f b, g b)
    change f a = f b at hf
    change g a = g b at hg
    rw [hf, hg]

/-- Every exact compatible model remains compatible under a nonnegative
absolute observation error allowance. -/
def CompatibleWithin (forward : Model → ℝ) (y tolerance : ℝ) : Set Model :=
  {m | |forward m - y| ≤ tolerance}

theorem exact_is_compatible_within (forward : Model → ℝ) (y tolerance : ℝ)
    (ht : 0 ≤ tolerance) (m : Model) (hm : m ∈ Compatible forward y) :
    m ∈ CompatibleWithin forward y tolerance := by
  change forward m = y at hm
  change |forward m - y| ≤ tolerance
  simpa [hm] using ht

theorem compatible_within_zero (forward : Model → ℝ) (y : ℝ) :
    CompatibleWithin forward y 0 = Compatible forward y := by
  ext m
  change (|forward m - y| ≤ 0) ↔ forward m = y
  constructor
  · intro h
    have hz : |forward m - y| = 0 := le_antisymm h (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · intro h
    simp [h]

theorem compatible_within_mono (forward : Model → ℝ) (y a b : ℝ) (h : a ≤ b) :
    CompatibleWithin forward y a ⊆ CompatibleWithin forward y b := by
  intro m hm
  change |forward m - y| ≤ a at hm
  change |forward m - y| ≤ b
  exact le_trans hm h

end AxiomGeo.Inverse
