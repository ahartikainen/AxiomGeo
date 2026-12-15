import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ComplexLayerPort

/-- Complex electric and magnetic field amplitudes in a single homogeneous
layer with nonzero wave impedance z. Forward/backward phasors propagate
with supplied reciprocal factors p and 1/p. The port convention is
E=a+b and H=(a-b)/z. No dispersion or finite-coil model is assumed here. -/
def electric (a b : ℂ) : ℂ := a+b

def magnetic (z a b : ℂ) : ℂ := (a-b)/z

def forwardAmplitude (z E H : ℂ) : ℂ := (E+z*H)/2

def backwardAmplitude (z E H : ℂ) : ℂ := (E-z*H)/2

def cosPart (p : ℂ) : ℂ := (p+p⁻¹)/2

def sinPart (p : ℂ) : ℂ := (p-p⁻¹)/2

def electricOut (z p E H : ℂ) : ℂ := cosPart p*E+z*sinPart p*H

def magneticOut (z p E H : ℂ) : ℂ := sinPart p/z*E+cosPart p*H

theorem electric_reconstruction (z E H : ℂ) :
    electric (forwardAmplitude z E H) (backwardAmplitude z E H)=E := by
  unfold electric forwardAmplitude backwardAmplitude; ring

theorem magnetic_reconstruction (z E H : ℂ) (hz : z≠0) :
    magnetic z (forwardAmplitude z E H) (backwardAmplitude z E H)=H := by
  unfold magnetic forwardAmplitude backwardAmplitude
  apply (div_eq_iff hz).2; ring

theorem forward_reconstruction (z a b : ℂ) (hz : z≠0) :
    forwardAmplitude z (electric a b) (magnetic z a b)=a := by
  unfold forwardAmplitude electric magnetic
  have h : z*((a-b)/z)=a-b := by rw [mul_comm,div_mul_cancel₀ _ hz]
  rw [h]; ring

theorem backward_reconstruction (z a b : ℂ) (hz : z≠0) :
    backwardAmplitude z (electric a b) (magnetic z a b)=b := by
  unfold backwardAmplitude electric magnetic
  have h : z*((a-b)/z)=a-b := by rw [mul_comm,div_mul_cancel₀ _ hz]
  rw [h]; ring

theorem transfer_electric (z p E H : ℂ) :
    electricOut z p E H=electric (p*forwardAmplitude z E H) (p⁻¹*backwardAmplitude z E H) := by
  unfold electricOut electric forwardAmplitude backwardAmplitude cosPart sinPart; ring

theorem transfer_magnetic (z p E H : ℂ) (hz : z≠0) :
    magneticOut z p E H=magnetic z (p*forwardAmplitude z E H) (p⁻¹*backwardAmplitude z E H) := by
  unfold magneticOut magnetic forwardAmplitude backwardAmplitude cosPart sinPart
  apply (eq_div_iff hz).2
  field_simp [hz] <;> ring

theorem determinant_one (p : ℂ) (hp : p≠0) : (cosPart p)^2-(sinPart p)^2=1 := by
  unfold cosPart sinPart
  calc
    ((p+p⁻¹)/2)^2-((p-p⁻¹)/2)^2=p*p⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hp

theorem matched_transfer (z p H : ℂ) (hz : z≠0) :
    electricOut z p (z*H) H=p*(z*H) ∧ magneticOut z p (z*H) H=p*H := by
  have he := transfer_electric z p (z*H) H
  have hm := transfer_magnetic z p (z*H) H hz
  have ha : forwardAmplitude z (z*H) H=z*H := by unfold forwardAmplitude; ring
  have hb : backwardAmplitude z (z*H) H=0 := by unfold backwardAmplitude; ring
  rw [ha,hb] at he hm
  constructor
  · simpa [electric] using he
  · rw [hm]; unfold magnetic; simp only [mul_zero,sub_zero]
    apply (div_eq_iff hz).2; ring

theorem zero_thickness (z E H : ℂ) : electricOut z 1 E H=E ∧ magneticOut z 1 E H=H := by
  constructor <;> norm_num [electricOut,magneticOut,cosPart,sinPart]

def transferImpedance (z p load : ℂ) : ℂ :=
  (cosPart p*load+z*sinPart p)/(sinPart p/z*load+cosPart p)

theorem impedance_correspondence (z p load H : ℂ) (hH : H≠0)
    (hd : sinPart p/z*load+cosPart p≠0) :
    electricOut z p (load*H) H / magneticOut z p (load*H) H=transferImpedance z p load := by
  have he : electricOut z p (load*H) H=(cosPart p*load+z*sinPart p)*H := by unfold electricOut; ring
  have hm : magneticOut z p (load*H) H=(sinPart p/z*load+cosPart p)*H := by unfold magneticOut; ring
  rw [he,hm]; unfold transferImpedance
  exact mul_div_mul_right _ _ hH

end AxiomGeo.ComplexLayerPort
