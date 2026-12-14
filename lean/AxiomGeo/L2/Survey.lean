import AxiomGeo.L2.Geometry
import AxiomGeo.L2.DC

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Survey
open Geometry

/-- No grid assumption: independent indexed sources and receivers. -/
structure Layout (F : Type) (S R : Type) where
  source : S → Point F
  receiver : R → Point F

variable {F G S R : Type}

def transform (t : FrameMap F G) (layout : Layout F S R) : Layout G S R :=
  ⟨fun s => t.forward (layout.source s), fun r => t.forward (layout.receiver r)⟩

def offset (layout : Layout F S R) (s : S) (r : R) : ℝ :=
  distance (layout.source s) (layout.receiver r)

theorem offset_invariant (t : FrameMap F G) (layout : Layout F S R) (s : S) (r : R) :
    offset (transform t layout) s r = offset layout s r :=
  frame_distance t (layout.source s) (layout.receiver r)

/-- Four point-electrode survey in a homogeneous planar half-space. The
separate surface condition is required for the analytical DC law. -/
structure Electrodes (F : Type) where
  a : Point F
  b : Point F
  m : Point F
  n : Point F

def Separated (e : Electrodes F) : Prop :=
  e.a ≠ e.b ∧ e.m ≠ e.n ∧ e.a ≠ e.m ∧ e.a ≠ e.n ∧ e.b ≠ e.m ∧ e.b ≠ e.n

def OnHorizontalPlane (e : Electrodes F) (z : ℝ) : Prop :=
  e.a.z = z ∧ e.b.z = z ∧ e.m.z = z ∧ e.n.z = z

def mapElectrodes (t : FrameMap F G) (e : Electrodes F) : Electrodes G :=
  ⟨t.forward e.a, t.forward e.b, t.forward e.m, t.forward e.n⟩

theorem separated_preserved (t : FrameMap F G) (e : Electrodes F) (h : Separated e) :
    Separated (mapElectrodes t e) := by
  rcases h with ⟨hab, hmn, ham, han, hbm, hbn⟩
  have hi := frame_injective t
  exact ⟨fun h => hab (hi h), fun h => hmn (hi h), fun h => ham (hi h),
    fun h => han (hi h), fun h => hbm (hi h), fun h => hbn (hi h)⟩

theorem electrode_distances_positive (e : Electrodes F) (h : Separated e) :
    0 < distance e.a e.m ∧ 0 < distance e.b e.m ∧
    0 < distance e.a e.n ∧ 0 < distance e.b e.n := by
  rcases h with ⟨_, _, ham, han, hbm, hbn⟩
  exact ⟨distance_positive _ _ ham, distance_positive _ _ hbm,
    distance_positive _ _ han, distance_positive _ _ hbn⟩

def resistance (rho : ℝ) (e : Electrodes F) : ℝ :=
  DC.transferResistance rho (distance e.a e.m) (distance e.b e.m)
    (distance e.a e.n) (distance e.b e.n)

theorem resistance_frame_invariant (rho : ℝ) (t : FrameMap F G) (e : Electrodes F) :
    resistance rho (mapElectrodes t e) = resistance rho e := by
  simp only [resistance, mapElectrodes, frame_distance]

def reciprocal (e : Electrodes F) : Electrodes F := ⟨e.m, e.n, e.a, e.b⟩

theorem reciprocal_twice (e : Electrodes F) : reciprocal (reciprocal e) = e := by
  cases e
  rfl

theorem resistance_reciprocal (rho : ℝ) (e : Electrodes F) :
    resistance rho (reciprocal e) = resistance rho e := by
  simp only [resistance, reciprocal, DC.transferResistance]
  rw [distance_comm e.m e.a, distance_comm e.n e.a,
    distance_comm e.m e.b, distance_comm e.n e.b]
  ring

/-- Repeated and irregular sampling are legal. Difference channels cancel
an exactly shared additive offset, but do not assume noise independence. -/
def difference {I : Type} (readout : I → ℝ) (i j : I) : ℝ := readout i - readout j

theorem difference_common_offset {I : Type} (x : I → ℝ) (b : ℝ) (i j : I) :
    difference (fun k => x k + b) i j = difference x i j := by
  unfold difference
  ring

theorem difference_common_gain {I : Type} (x : I → ℝ) (a b : ℝ) (i j : I) :
    difference (fun k => a * x k + b) i j = a * difference x i j := by
  unfold difference
  ring

end AxiomGeo.Survey
