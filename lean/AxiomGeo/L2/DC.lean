import AxiomGeo.Methods.DC
import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.DC

/-- Ideal geometric coefficient of a four-electrode survey. -/
def geometricFactor (rAM rBM rAN rBN : ℝ) : ℝ :=
  1 / rAM - 1 / rBM - 1 / rAN + 1 / rBN

def pointPotential (rho current distance : ℝ) : ℝ :=
  rho * current / (2 * Real.pi * distance)

def measuredVoltage (rho current rAM rBM rAN rBN : ℝ) : ℝ :=
  (pointPotential rho current rAM - pointPotential rho current rBM) -
  (pointPotential rho current rAN - pointPotential rho current rBN)

/-- Superposition of ideal surface point-source potentials. The point-source
law is the model assumption, not a derivation from the continuum PDE. -/
theorem voltage_superposition (rho current rAM rBM rAN rBN : ℝ)
    (ha : 0 < rAM) (hb : 0 < rBM) (hc : 0 < rAN) (hd : 0 < rBN) :
    measuredVoltage rho current rAM rBM rAN rBN =
      current * transferResistance rho rAM rBM rAN rBN := by
  unfold measuredVoltage pointPotential transferResistance
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc, ne_of_gt hd, ne_of_gt Real.pi_pos] <;> ring

theorem reciprocal (rho rAM rBM rAN rBN : ℝ) :
    transferResistance rho rAM rBM rAN rBN =
      transferResistance rho rAM rAN rBM rBN := by
  unfold transferResistance
  ring

theorem reverse_current (rho rAM rBM rAN rBN : ℝ) :
    transferResistance rho rBM rAM rBN rAN =
      - transferResistance rho rAM rBM rAN rBN := by
  unfold transferResistance
  ring

def rhoFromResistance (factor resistance : ℝ) : ℝ :=
  2 * Real.pi * resistance / factor

theorem transfer_factor (rho rAM rBM rAN rBN : ℝ) :
    transferResistance rho rAM rBM rAN rBN =
      rho / (2 * Real.pi) * geometricFactor rAM rBM rAN rBN := rfl

theorem recover_resistivity (rho rAM rBM rAN rBN : ℝ)
    (h : geometricFactor rAM rBM rAN rBN ≠ 0) :
    rhoFromResistance (geometricFactor rAM rBM rAN rBN)
      (transferResistance rho rAM rBM rAN rBN) = rho := by
  rw [transfer_factor]
  unfold rhoFromResistance
  field_simp [h, ne_of_gt Real.pi_pos] <;> ring

theorem zero_geometry_no_signal (rho rAM rBM rAN rBN : ℝ)
    (h : geometricFactor rAM rBM rAN rBN = 0) :
    transferResistance rho rAM rBM rAN rBN = 0 := by
  rw [transfer_factor, h, mul_zero]

theorem wenner_positive (rho spacing : ℝ) (hr : 0 < rho) (hs : 0 < spacing) :
    0 < wennerResistance rho spacing := by
  unfold wennerResistance
  positivity

theorem wenner_injective (spacing : ℝ) (hs : 0 < spacing) :
    Function.Injective (fun rho => wennerResistance rho spacing) := by
  have h : Function.LeftInverse (wennerApparentResistivity spacing)
      (fun rho => wennerResistance rho spacing) := fun rho => wenner_exact_inverse rho spacing hs
  exact h.injective

/-- Positive distances and a nonzero signed geometric coefficient are required
for exact homogeneous-medium inversion. -/
structure Survey4 where
  rAM : ℝ
  rBM : ℝ
  rAN : ℝ
  rBN : ℝ
  am_pos : 0 < rAM
  bm_pos : 0 < rBM
  an_pos : 0 < rAN
  bn_pos : 0 < rBN
  factor_ne_zero : geometricFactor rAM rBM rAN rBN ≠ 0

def Survey4.predict (s : Survey4) (rho : ℝ) : ℝ :=
  transferResistance rho s.rAM s.rBM s.rAN s.rBN

def Survey4.recover (s : Survey4) (resistance : ℝ) : ℝ :=
  rhoFromResistance (geometricFactor s.rAM s.rBM s.rAN s.rBN) resistance

theorem survey_recover (s : Survey4) : Function.LeftInverse s.recover s.predict := by
  intro rho
  exact recover_resistivity rho s.rAM s.rBM s.rAN s.rBN s.factor_ne_zero

end AxiomGeo.DC
