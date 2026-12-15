import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ElasticEnergy

/-- Six independent components of a symmetric Cartesian small-strain tensor.
Shear coordinates are tensor shear, not engineering shear. -/
structure SymTensor where
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

def trace (e : SymTensor) : ℝ := e.xx+e.yy+e.zz

def dev (e : SymTensor) : SymTensor :=
  ⟨e.xx-trace e/3,e.yy-trace e/3,e.zz-trace e/3,e.xy,e.xz,e.yz⟩

def contraction (a b : SymTensor) : ℝ :=
  a.xx*b.xx+a.yy*b.yy+a.zz*b.zz+2*(a.xy*b.xy+a.xz*b.xz+a.yz*b.yz)

def stress (K G : ℝ) (e : SymTensor) : SymTensor :=
  ⟨K*trace e+2*G*(dev e).xx,K*trace e+2*G*(dev e).yy,K*trace e+2*G*(dev e).zz,
    2*G*e.xy,2*G*e.xz,2*G*e.yz⟩

def energy (K G : ℝ) (e : SymTensor) : ℝ := K*(trace e)^2/2+G*contraction (dev e) (dev e)

theorem deviatoric_trace_zero (e : SymTensor) : trace (dev e) = 0 := by
  unfold trace dev; dsimp; ring

theorem contraction_self_nonnegative (e : SymTensor) : 0 ≤ contraction e e := by
  unfold contraction
  nlinarith only [sq_nonneg e.xx,sq_nonneg e.yy,sq_nonneg e.zz,sq_nonneg e.xy,sq_nonneg e.xz,sq_nonneg e.yz]

theorem stress_trace (K G : ℝ) (e : SymTensor) : trace (stress K G e) = 3*K*trace e := by
  unfold trace stress dev; dsimp; ring

theorem work_energy (K G : ℝ) (e : SymTensor) : contraction e (stress K G e) = 2*energy K G e := by
  unfold contraction stress energy dev trace; dsimp; ring

theorem energy_nonnegative (K G : ℝ) (e : SymTensor) (hK : 0 ≤ K) (hG : 0 ≤ G) : 0 ≤ energy K G e := by
  unfold energy
  exact add_nonneg (div_nonneg (mul_nonneg hK (sq_nonneg _)) (by norm_num))
    (mul_nonneg hG (contraction_self_nonnegative _))

theorem hydrostatic_energy (K G a : ℝ) : energy K G ⟨a,a,a,0,0,0⟩ = 9*K*a^2/2 := by
  unfold energy contraction dev trace; dsimp; ring

theorem pure_shear_energy (K G a : ℝ) : energy K G ⟨0,0,0,a,0,0⟩ = 2*G*a^2 := by
  unfold energy contraction dev trace; dsimp; ring

theorem lame_form_xx (K G : ℝ) (e : SymTensor) :
    (stress K G e).xx = (K-2*G/3)*trace e+2*G*e.xx := by
  unfold stress dev; dsimp; ring

theorem reciprocity (K G : ℝ) (e f : SymTensor) : contraction e (stress K G f) = contraction f (stress K G e) := by
  unfold contraction stress dev trace; dsimp; ring

end AxiomGeo.ElasticEnergy
