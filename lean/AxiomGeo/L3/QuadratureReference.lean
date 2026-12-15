import AxiomGeo.L2.MidpointBound

set_option autoImplicit false
open MeasureTheory Set

namespace AxiomGeo.QuadratureReference

structure Estimate where
  value : ℚ
  error : ℚ
  deriving Repr

def midpoint (a b : ℚ) : ℚ := (a+b)/2

/-- The caller supplies the value at the exact rational midpoint and a
nonnegative certified Lipschitz bound. Reversed intervals are rejected. -/
def estimate (a b L sample : ℚ) : Option Estimate :=
  if a ≤ b ∧ 0 ≤ L then some ⟨(b-a)*sample, L*(b-a)^2/2⟩ else none

theorem reject_reversed (a b L s : ℚ) (h : b < a) : estimate a b L s = none := by
  simp [estimate, not_le.mpr h]

theorem reject_negative_bound (a b L s : ℚ) (h : L < 0) : estimate a b L s = none := by
  simp [estimate, not_le.mpr h]

theorem valid_estimate (a b L s : ℚ) (hab : a ≤ b) (hL : 0 ≤ L) :
    estimate a b L s = some ⟨(b-a)*s, L*(b-a)^2/2⟩ := by
  simp [estimate, hab, hL]

theorem accepted_inputs (a b L s : ℚ) (q : Estimate) (h : estimate a b L s = some q) :
    a ≤ b ∧ 0 ≤ L := by
  by_contra hn
  simp [estimate, hn] at h

theorem accepted_values (a b L s : ℚ) (q : Estimate) (h : estimate a b L s = some q) :
    q = ⟨(b-a)*s, L*(b-a)^2/2⟩ := by
  have hv := accepted_inputs a b L s q h
  rw [valid_estimate a b L s hv.1 hv.2] at h
  exact (Option.some.inj h).symm

theorem nonnegative_error (a b L s : ℚ) (q : Estimate) (h : estimate a b L s = some q) :
    0 ≤ q.error := by
  have hv := accepted_inputs a b L s q h
  have hL := hv.2
  rw [accepted_values a b L s q h]
  change 0 ≤ L*(b-a)^2/2
  positivity

theorem midpoint_correspondence (a b : ℚ) :
    (midpoint a b : ℝ) = MidpointBound.midpoint (a : ℝ) (b : ℝ) := by
  unfold midpoint MidpointBound.midpoint
  push_cast <;> rfl

/-- Reference-to-real integral certificate. The exact sample contract and
pointwise Lipschitz certificate are hypotheses, not manufactured by this
routine. The radius is a discretization bound, not a floating-point bound. -/
theorem integral_certificate (a b L s : ℚ) (q : Estimate) (f : ℝ → ℝ)
    (h : estimate a b L s = some q)
    (hint : IntervalIntegrable f volume (a : ℝ) (b : ℝ))
    (hs : (s : ℝ) = f (midpoint a b : ℝ))
    (hLip : ∀ x ∈ Icc (a : ℝ) (b : ℝ),
      |f x-f (MidpointBound.midpoint (a : ℝ) (b : ℝ))| ≤
        (L : ℝ) * |x-MidpointBound.midpoint (a : ℝ) (b : ℝ)|) :
    |(∫ x in (a : ℝ)..(b : ℝ), f x)-(q.value : ℝ)| ≤ (q.error : ℝ) := by
  have hv := accepted_inputs a b L s q h
  have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hv.1
  have hL : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hv.2
  have hbound := MidpointBound.midpoint_integral_bound f (a : ℝ) (b : ℝ) (L : ℝ) hab hL hint hLip
  rw [midpoint_correspondence] at hs
  rw [accepted_values a b L s q h]
  change |(∫ x in (a : ℝ)..(b : ℝ), f x)-(↑((b-a)*s : ℚ) : ℝ)| ≤ (↑(L*(b-a)^2/2 : ℚ) : ℝ)
  push_cast
  rw [hs]
  exact hbound

theorem zero_width_fixture (a L s : ℚ) (hL : 0 ≤ L) :
    estimate a a L s = some ⟨0,0⟩ := by
  simp [estimate, hL]

end AxiomGeo.QuadratureReference
