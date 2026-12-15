import AxiomGeo.Physics.ContinuumFlux

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.RadialDarcy

/-- Steady radial flow in a homogeneous confined aquifer, with constant
transmissivity T and signed pumping/flow Q. Head is given relative to a
reference radius. The reduced radial conservation law is verified away
from the source; wellbore storage and transient/heterogeneous flow are not
part of this model. Positive Q gives outward positive head gradient. -/
def head (T Q r0 h0 r : ℝ) : ℝ := h0+Q/(2*Real.pi*T)*(Real.log r-Real.log r0)

def radialDischarge (T : ℝ) (h : ℝ → ℝ) (r : ℝ) : ℝ := 2*Real.pi*T*r*deriv h r

theorem reference_head (T Q r0 h0 : ℝ) : head T Q r0 h0 r0=h0 := by simp [head]

theorem head_derivative (T Q r0 h0 r : ℝ) (hr : r≠0) :
    HasDerivAt (head T Q r0 h0) (Q/(2*Real.pi*T)*r⁻¹) r := by
  exact (((Real.hasDerivAt_log hr).sub_const (Real.log r0)).const_mul (Q/(2*Real.pi*T))).const_add h0

theorem discharge_conserved (T Q r0 h0 r : ℝ) (hT : T≠0) (hr : r≠0) :
    radialDischarge T (head T Q r0 h0) r=Q := by
  unfold radialDischarge
  rw [(head_derivative T Q r0 h0 r hr).deriv]
  field_simp [Real.pi_ne_zero,hT,hr] <;> ring

theorem head_difference (T Q r0 h0 a b : ℝ) :
    head T Q r0 h0 b-head T Q r0 h0 a=Q/(2*Real.pi*T)*(Real.log b-Real.log a) := by
  unfold head; ring

theorem monotone_head (T Q r0 h0 a b : ℝ) (hT : 0<T) (hQ : 0≤Q) (ha : 0<a) (hab : a≤b) :
    head T Q r0 h0 a≤head T Q r0 h0 b := by
  have hd := head_difference T Q r0 h0 a b
  have hl := Real.strictMonoOn_log.monotoneOn (show a∈Set.Ioi (0:ℝ) from ha)
    (show b∈Set.Ioi (0:ℝ) from ha.trans_le hab) hab
  have hp : 0≤Q/(2*Real.pi*T)*(Real.log b-Real.log a) :=
    mul_nonneg (div_nonneg hQ (by positivity)) (sub_nonneg.mpr hl)
  linarith only [hd,hp]

theorem recover_transmissivity (T Q r0 h0 a b : ℝ) (hT : T≠0) (hQ : Q≠0)
    (hlog : Real.log b-Real.log a≠0) :
    Q*(Real.log b-Real.log a)/(2*Real.pi*(head T Q r0 h0 b-head T Q r0 h0 a))=T := by
  rw [head_difference]
  have hp : 2*Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hn : 2*Real.pi*T ≠ 0 := mul_ne_zero hp hT
  let L := Real.log b-Real.log a
  have hd : 2*Real.pi*(Q/(2*Real.pi*T)*L) ≠ 0 :=
    mul_ne_zero hp (mul_ne_zero (div_ne_zero hQ hn) hlog)
  change Q*L/(2*Real.pi*(Q/(2*Real.pi*T)*L))=T
  apply (div_eq_iff hd).2
  calc
    Q*L=(Q/(2*Real.pi*T)*(2*Real.pi*T))*L := by rw [div_mul_cancel₀ _ hn]
    _=T*(2*Real.pi*(Q/(2*Real.pi*T)*L)) := by ring

theorem ratio_ambiguity (T Q r0 h0 c r : ℝ) (hc : c≠0) :
    head (c*T) (c*Q) r0 h0 r=head T Q r0 h0 r := by
  have he : c*Q/(2*Real.pi*(c*T))=Q/(2*Real.pi*T) := by
    rw [show 2*Real.pi*(c*T)=c*(2*Real.pi*T) by ring]
    by_cases hT : T=0
    · simp [hT]
    · field_simp [Real.pi_ne_zero,hT,hc] <;> ring
  unfold head; rw [he]

end AxiomGeo.RadialDarcy
