import Mathlib

set_option autoImplicit false

noncomputable section

namespace AxiomGeo

/-- Integer exponents of the seven SI base dimensions, in SI base order. -/
structure Dimension where
  mass : ℤ
  length : ℤ
  time : ℤ
  current : ℤ
  temperature : ℤ
  amount : ℤ
  luminousIntensity : ℤ
  deriving DecidableEq, Repr

namespace Dimension

def one : Dimension := ⟨0, 0, 0, 0, 0, 0, 0⟩
def massDim : Dimension := ⟨1, 0, 0, 0, 0, 0, 0⟩
def lengthDim : Dimension := ⟨0, 1, 0, 0, 0, 0, 0⟩
def timeDim : Dimension := ⟨0, 0, 1, 0, 0, 0, 0⟩
def currentDim : Dimension := ⟨0, 0, 0, 1, 0, 0, 0⟩
def velocityDim : Dimension := ⟨0, 1, -1, 0, 0, 0, 0⟩
def frequencyDim : Dimension := ⟨0, 0, -1, 0, 0, 0, 0⟩
def doseDim : Dimension := ⟨0, 2, -2, 0, 0, 0, 0⟩
def resistivityDim : Dimension := ⟨1, 3, -3, -2, 0, 0, 0⟩
def conductivityDim : Dimension := ⟨-1, -3, 3, 2, 0, 0, 0⟩

def add (a b : Dimension) : Dimension :=
  ⟨a.mass + b.mass, a.length + b.length, a.time + b.time,
    a.current + b.current, a.temperature + b.temperature,
    a.amount + b.amount, a.luminousIntensity + b.luminousIntensity⟩

def sub (a b : Dimension) : Dimension :=
  ⟨a.mass - b.mass, a.length - b.length, a.time - b.time,
    a.current - b.current, a.temperature - b.temperature,
    a.amount - b.amount, a.luminousIntensity - b.luminousIntensity⟩

theorem add_comm (a b : Dimension) : add a b = add b a := by
  cases a
  cases b
  simp [add, Int.add_comm]

theorem add_assoc (a b c : Dimension) : add (add a b) c = add a (add b c) := by
  cases a
  cases b
  cases c
  simp [add, Int.add_assoc]

theorem add_one (a : Dimension) : add a one = a := by
  cases a
  simp [add, one]

theorem sub_self (a : Dimension) : sub a a = one := by
  cases a
  simp [sub, one]

theorem velocity_dimension : sub lengthDim timeDim = velocityDim := by decide

theorem conductivity_resistivity_dimension : add conductivityDim resistivityDim = one := by
  decide

end Dimension

/-- Canonical SI magnitude with a static dimension. No implicit unit erasure. -/
structure Quantity (d : Dimension) where
  si : ℝ

namespace Quantity

def add {d : Dimension} (x y : Quantity d) : Quantity d := ⟨x.si + y.si⟩
def sub {d : Dimension} (x y : Quantity d) : Quantity d := ⟨x.si - y.si⟩
def mul {d e : Dimension} (x : Quantity d) (y : Quantity e) :
    Quantity (Dimension.add d e) := ⟨x.si * y.si⟩
def div {d e : Dimension} (x : Quantity d) (y : Quantity e) (_h : y.si ≠ 0) :
    Quantity (Dimension.sub d e) := ⟨x.si / y.si⟩

theorem mul_value {d e : Dimension} (x : Quantity d) (y : Quantity e) :
    (mul x y).si = x.si * y.si := rfl

end Quantity

/-- A positive multiplicative unit. Offset units require a separate affine model. -/
structure LinearUnit (d : Dimension) where
  scale : ℝ
  scale_pos : 0 < scale

namespace LinearUnit

def toSI {d : Dimension} (u : LinearUnit d) (x : ℝ) : Quantity d := ⟨x * u.scale⟩
def fromSI {d : Dimension} (u : LinearUnit d) (x : Quantity d) : ℝ := x.si / u.scale

def convert {d : Dimension} (source target : LinearUnit d) (x : ℝ) : ℝ :=
  target.fromSI (source.toSI x)

theorem fromSI_toSI {d : Dimension} (u : LinearUnit d) (x : ℝ) :
    u.fromSI (u.toSI x) = x := by
  change (x * u.scale) / u.scale = x
  field_simp [ne_of_gt u.scale_pos] <;> ring

theorem toSI_fromSI_value {d : Dimension} (u : LinearUnit d) (x : Quantity d) :
    (u.toSI (u.fromSI x)).si = x.si := by
  change (x.si / u.scale) * u.scale = x.si
  field_simp [ne_of_gt u.scale_pos] <;> ring

theorem convert_preserves_si {d : Dimension} (source target : LinearUnit d) (x : ℝ) :
    (target.toSI (convert source target x)).si = (source.toSI x).si := by
  exact toSI_fromSI_value target (source.toSI x)

end LinearUnit

/-- Equal dimensions do not imply equal physical meaning. -/
inductive QuantityKind where
  | frequency
  | activity
  | absorbedDose
  | effectiveDose
  | porosity
  | relativePermittivity
  deriving DecidableEq, Repr

def QuantityKind.dimension : QuantityKind → Dimension
  | .frequency | .activity => Dimension.frequencyDim
  | .absorbedDose | .effectiveDose => Dimension.doseDim
  | .porosity | .relativePermittivity => Dimension.one

structure TaggedQuantity (kind : QuantityKind) where
  quantity : Quantity kind.dimension

theorem activity_frequency_same_dimension :
    QuantityKind.activity.dimension = QuantityKind.frequency.dimension := rfl

theorem activity_frequency_distinct : QuantityKind.activity ≠ QuantityKind.frequency := by
  decide

end AxiomGeo
