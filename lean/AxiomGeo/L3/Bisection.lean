import Mathlib

set_option autoImplicit false

namespace AxiomGeo.Bisection

/-- An exact rational interval. Invalid intervals can exist as raw data, but
solve rejects them. No continuity or existence of a rational root is inferred
from a sign bracket alone. -/
structure Bracket where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def midpoint (b : Bracket) : ℚ := (b.lo+b.hi)/2
def width (b : Bracket) : ℚ := b.hi-b.lo

def Valid (f : ℚ → ℚ) (b : Bracket) : Prop := b.lo ≤ b.hi ∧ f b.lo ≤ 0 ∧ 0 ≤ f b.hi

def Contains (b : Bracket) (r : ℚ) : Prop := b.lo ≤ r ∧ r ≤ b.hi

def step (f : ℚ → ℚ) (b : Bracket) : Bracket :=
  if f (midpoint b) ≤ 0 then ⟨midpoint b,b.hi⟩ else ⟨b.lo,midpoint b⟩

def iterate (f : ℚ → ℚ) : ℕ → Bracket → Bracket
  | 0, b => b
  | n+1, b => step f (iterate f n b)

def solve (f : ℚ → ℚ) (n : ℕ) (b : Bracket) : Option Bracket :=
  if b.lo ≤ b.hi ∧ f b.lo ≤ 0 ∧ 0 ≤ f b.hi then some (iterate f n b) else none

theorem midpoint_bounds (b : Bracket) (h : b.lo ≤ b.hi) : Contains b (midpoint b) := by
  unfold Contains midpoint
  constructor <;> linarith

theorem step_valid (f : ℚ → ℚ) (b : Bracket) (h : Valid f b) : Valid f (step f b) := by
  rcases h with ⟨ho, hl, hh⟩
  have hm := midpoint_bounds b ho
  unfold step
  split_ifs with hf
  · exact ⟨hm.2, hf, hh⟩
  · exact ⟨hm.1, hl, le_of_lt (lt_of_not_ge hf)⟩

theorem step_subset (f : ℚ → ℚ) (b : Bracket) (r : ℚ) (h : b.lo ≤ b.hi)
    (hr : Contains (step f b) r) : Contains b r := by
  have hm := midpoint_bounds b h
  unfold step at hr
  split_ifs at hr
  · exact ⟨le_trans hm.1 hr.1, hr.2⟩
  · exact ⟨hr.1, le_trans hr.2 hm.2⟩

theorem step_width (f : ℚ → ℚ) (b : Bracket) : width (step f b) = width b/2 := by
  unfold step
  split_ifs <;> simp only [width, midpoint] <;> ring

theorem step_contains_root (f : ℚ → ℚ) (hf : StrictMono f) (b : Bracket) (r : ℚ)
    (hr : Contains b r) (hz : f r = 0) : Contains (step f b) r := by
  unfold step
  split_ifs with hm
  · refine ⟨?_, hr.2⟩
    by_contra hn
    have he := hf (lt_of_not_ge hn)
    linarith only [he, hm, hz]
  · refine ⟨hr.1, ?_⟩
    by_contra hn
    have he := hf (lt_of_not_ge hn)
    have hp : 0 < f (midpoint b) := lt_of_not_ge hm
    linarith only [he, hp, hz]

theorem iterate_valid (f : ℚ → ℚ) (n : ℕ) (b : Bracket) (h : Valid f b) :
    Valid f (iterate f n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_valid f (iterate f n b) ih

theorem iterate_width (f : ℚ → ℚ) (n : ℕ) (b : Bracket) :
    width (iterate f n b) = width b/(2:ℚ)^n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate, step_width, ih, pow_succ]
    have hn : (2:ℚ)^n ≠ 0 := by positivity
    field_simp [hn] <;> ring

theorem iterate_contains_root (f : ℚ → ℚ) (hf : StrictMono f) (n : ℕ) (b : Bracket)
    (r : ℚ) (hr : Contains b r) (hz : f r = 0) : Contains (iterate f n b) r := by
  induction n with
  | zero => exact hr
  | succ n ih => exact step_contains_root f hf (iterate f n b) r ih hz

theorem solve_valid (f : ℚ → ℚ) (n : ℕ) (b out : Bracket) (h : solve f n b = some out) :
    Valid f out ∧ out = iterate f n b := by
  by_cases hv : b.lo ≤ b.hi ∧ f b.lo ≤ 0 ∧ 0 ≤ f b.hi
  · have he : iterate f n b = out := by simpa [solve, hv] using h
    subst out
    exact ⟨iterate_valid f n b hv, rfl⟩
  · simp [solve, hv] at h

theorem solve_reject_invalid (f : ℚ → ℚ) (n : ℕ) (b : Bracket) (h : ¬ Valid f b) :
    solve f n b = none := by
  unfold Valid at h
  simp [solve, h]

theorem midpoint_error (b : Bracket) (r : ℚ) (h : Contains b r) :
    |midpoint b-r| ≤ width b/2 := by
  rcases h with ⟨hl, hh⟩
  apply abs_le.mpr
  unfold midpoint width
  constructor <;> linarith

/-- For an existing rational root of a strictly increasing exact oracle, the
returned midpoint is within the stated a priori error bound. This is a
finite-iteration guarantee, not a floating-point or continuum PDE result. -/
theorem solve_error (f : ℚ → ℚ) (hf : StrictMono f) (n : ℕ) (b out : Bracket)
    (r : ℚ) (hr : Contains b r) (hz : f r = 0) (h : solve f n b = some out) :
    |midpoint out-r| ≤ (width b/(2:ℚ)^n)/2 := by
  have he := (solve_valid f n b out h).2
  rw [he, ← iterate_width f n b]
  exact midpoint_error _ r (iterate_contains_root f hf n b r hr hz)

theorem bisection_linear_fixture : solve (fun x : ℚ => 2*x-3) 2 ⟨0,4⟩ = some ⟨1,2⟩ := by
  first
  | decide +kernel
  | norm_num [solve, iterate, step, midpoint]

theorem bisection_reject_fixture : solve (fun x : ℚ => x-3) 2 ⟨0,1⟩ = none := by
  apply solve_reject_invalid
  norm_num [Valid]

end AxiomGeo.Bisection
