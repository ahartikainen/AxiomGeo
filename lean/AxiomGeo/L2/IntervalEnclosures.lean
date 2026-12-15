import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.IntervalEnclosures

/-- Real centre/radius enclosure, independent of any binary floating-point
implementation. Nonnegative radii are carried in the type. -/
structure Ball where
  centre : ℝ
  radius : ℝ
  radius_nonnegative : 0 ≤ radius

def Contains (b : Ball) (x : ℝ) : Prop := |x-b.centre| ≤ b.radius

def add (a b : Ball) : Ball := ⟨a.centre+b.centre,a.radius+b.radius,add_nonneg a.radius_nonnegative b.radius_nonnegative⟩

def neg (a : Ball) : Ball := ⟨-a.centre,a.radius,a.radius_nonnegative⟩

def mul (a b : Ball) : Ball := ⟨a.centre*b.centre,
    |a.centre| * b.radius + |b.centre| * a.radius + a.radius*b.radius, by
      have ha := a.radius_nonnegative
      have hb := b.radius_nonnegative
      positivity⟩

theorem contains_centre (a : Ball) : Contains a a.centre := by
  simpa [Contains] using a.radius_nonnegative

theorem contains_iff_bounds (a : Ball) (x : ℝ) :
    Contains a x ↔ a.centre-a.radius ≤ x ∧ x ≤ a.centre+a.radius := by
  unfold Contains
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem add_sound (a b : Ball) (x y : ℝ) (hx : Contains a x) (hy : Contains b y) :
    Contains (add a b) (x+y) := by
  unfold Contains at hx hy ⊢
  change |x+y-(a.centre+b.centre)| ≤ a.radius+b.radius
  rw [show x+y-(a.centre+b.centre) = (x-a.centre)+(y-b.centre) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem neg_sound (a : Ball) (x : ℝ) (hx : Contains a x) : Contains (neg a) (-x) := by
  change |-x- -a.centre| ≤ a.radius
  rw [show -x- -a.centre = -(x-a.centre) by ring, abs_neg]
  exact hx

theorem mul_sound (a b : Ball) (x y : ℝ) (hx : Contains a x) (hy : Contains b y) :
    Contains (mul a b) (x*y) := by
  change |x-a.centre| ≤ a.radius at hx
  change |y-b.centre| ≤ b.radius at hy
  change |x*y-a.centre*b.centre| ≤
    |a.centre| * b.radius + |b.centre| * a.radius + a.radius*b.radius
  let u := x-a.centre
  let v := y-b.centre
  have he : x*y-a.centre*b.centre = a.centre*v+b.centre*u+u*v := by dsimp [u,v]; ring
  rw [he]
  have h1 : |a.centre*v| ≤ |a.centre| * b.radius := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h2 : |b.centre*u| ≤ |b.centre| * a.radius := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 : |u*v| ≤ a.radius*b.radius := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) a.radius_nonnegative
  calc
    |a.centre*v+b.centre*u+u*v| ≤ |a.centre*v+b.centre*u| + |u*v| := abs_add_le _ _
    _ ≤ (|a.centre*v| + |b.centre*u|) + |u*v| :=
      add_le_add (abs_add_le (a.centre*v) (b.centre*u)) (le_refl _)
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

theorem zero_excluded (a : Ball) (x : ℝ) (hx : Contains a x) (h : a.radius < |a.centre|) : x ≠ 0 := by
  intro hz
  subst x
  change |0-a.centre| ≤ a.radius at hx
  rw [zero_sub, abs_neg] at hx
  exact (not_lt_of_ge hx) h

end AxiomGeo.IntervalEnclosures
